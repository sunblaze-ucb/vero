import { useState } from 'react'
import type { PointerEvent } from 'react'
import { RESULTS, curveOf, type Mode } from '../../data/results'

type Metric = 'solved' | 'specPct'

/**
 * Step chart over wall-clock time, one line per run, direct-labeled at the
 * line ends, with a crosshair + tooltip on hover. metric 'solved' = instances
 * fully solved; 'specPct' = share of all specs closed. Pass `runs` to restrict
 * to a subset.
 */
export default function SolvedOverTime({
  mode,
  metric = 'solved',
  height = 300,
  runs,
}: {
  mode: Mode
  metric?: Metric
  height?: number
  runs?: string[]
}) {
  const W = 720
  const H = height
  const M = { l: 34, r: 210, t: 14, b: 30 }
  const iw = W - M.l - M.r
  const ih = H - M.t - M.b

  const yMax = metric === 'solved' ? RESULTS.meta.repos : 100
  const yTicks = metric === 'solved' ? [0, 20, 40] : [0, 25, 50, 75, 100]
  const yTickFmt = (v: number) => (metric === 'solved' ? String(v) : `${v}%`)
  const refLabel = `all ${RESULTS.meta.repos} instances`
  const grid = RESULTS.grid
  const tMax = grid[grid.length - 1]

  const [hoverIdx, setHoverIdx] = useState<number | null>(null)

  const x = (t: number) => M.l + (t / tMax) * iw
  const y = (v: number) => M.t + ih - (v / yMax) * ih

  const path = (vals: number[]) => {
    let d = `M ${x(grid[0])} ${y(vals[0])}`
    for (let i = 1; i < grid.length; i++) {
      d += ` H ${x(grid[i])}`
      if (vals[i] !== vals[i - 1]) d += ` V ${y(vals[i])}`
    }
    return d
  }

  const series = RESULTS.runs
    .filter((r) => !runs || runs.includes(r.id))
    .map((cfg) => {
      const vals = curveOf(cfg.id, mode)[metric]
      return { cfg, vals, final: vals[vals.length - 1] }
    })
  const labels = series.map((s) => ({ ...s, ly: y(s.final) })).sort((a, b) => a.ly - b.ly)
  for (let i = 1; i < labels.length; i++) {
    if (labels[i].ly - labels[i - 1].ly < 15) labels[i].ly = labels[i - 1].ly + 15
  }

  const xTicks = [0, 1800, 3600, 5400]
  const fmt = (v: number) => (metric === 'solved' ? String(v) : `${Math.round(v)}%`)

  const onMove = (e: PointerEvent<SVGSVGElement>) => {
    const rect = e.currentTarget.getBoundingClientRect()
    const px = ((e.clientX - rect.left) / rect.width) * W
    const t = ((px - M.l) / iw) * tMax
    if (t < -tMax * 0.02 || t > tMax * 1.05) return setHoverIdx(null)
    const step = grid[1] - grid[0]
    setHoverIdx(Math.max(0, Math.min(grid.length - 1, Math.round(t / step))))
  }

  const hover =
    hoverIdx === null
      ? null
      : {
          t: grid[hoverIdx],
          rows: series
            .map((s) => ({ cfg: s.cfg, v: s.vals[hoverIdx] }))
            .sort((a, b) => b.v - a.v),
        }

  return (
    <div className="relative">
      <svg
        viewBox={`0 0 ${W} ${H}`}
        className="w-full touch-none"
        role="img"
        aria-label={`${metric === 'solved' ? 'Instances fully solved' : 'Share of specs closed'} over time, ${mode} mode`}
        onPointerMove={onMove}
        onPointerLeave={() => setHoverIdx(null)}
      >
        {yTicks.map((v) => (
          <g key={v}>
            <line x1={M.l} x2={W - M.r} y1={y(v)} y2={y(v)} stroke="var(--color-line)" strokeWidth="1" />
            <text x={M.l - 7} y={y(v) + 3.5} textAnchor="end" fontSize="10.5" fill="var(--color-faint)" fontFamily="var(--font-mono)">
              {yTickFmt(v)}
            </text>
          </g>
        ))}
        {/* axes */}
        <line x1={M.l} x2={M.l} y1={M.t} y2={M.t + ih} stroke="var(--color-line-strong)" strokeWidth="1" />
        <line x1={M.l} x2={W - M.r} y1={M.t + ih} y2={M.t + ih} stroke="var(--color-line-strong)" strokeWidth="1" />
        {metric === 'solved' && (
          <>
            <line x1={M.l} x2={W - M.r} y1={y(yMax)} y2={y(yMax)} stroke="var(--color-line-strong)" strokeWidth="1" strokeDasharray="4 4" />
            <text x={M.l} y={y(yMax) - 5} fontSize="10.5" fill="var(--color-muted)" fontFamily="var(--font-mono)">
              {refLabel}
            </text>
          </>
        )}
        {xTicks.map((t) => (
          <text key={t} x={x(t)} y={H - 8} textAnchor={t === 0 ? 'start' : 'middle'} fontSize="10.5" fill="var(--color-faint)" fontFamily="var(--font-mono)">
            {t === tMax ? `${t / 60} min` : t / 60}
          </text>
        ))}

        {series.map((s) => (
          <path key={s.cfg.id} d={path(s.vals)} fill="none" stroke={s.cfg.color} strokeWidth="2.2" strokeLinejoin="round" />
        ))}
        {labels.map((s) => (
          <g key={s.cfg.id}>
            <circle cx={x(tMax)} cy={y(s.final)} r="3.2" fill={s.cfg.color} />
            <text x={x(tMax) + 9} y={s.ly + 3.5} fontSize="11.5" fill="var(--color-body)" fontFamily="var(--font-sans)">
              <tspan fontWeight="600">{fmt(s.final)}</tspan>
              <tspan fill="var(--color-muted)"> {s.cfg.label}</tspan>
            </text>
          </g>
        ))}

        {hover && (
          <g aria-hidden="true">
            <line x1={x(hover.t)} x2={x(hover.t)} y1={M.t} y2={M.t + ih} stroke="var(--color-line-strong)" strokeWidth="1" strokeDasharray="3 3" />
            {hover.rows.map((r) => (
              <circle key={r.cfg.id} cx={x(hover.t)} cy={y(r.v)} r="3.4" fill={r.cfg.color} stroke="var(--color-paper)" strokeWidth="1.5" />
            ))}
          </g>
        )}
      </svg>

      {hover && (
        <div
          className="pointer-events-none absolute top-2 z-10 w-max rounded-ctl border border-line bg-paper px-3 py-2.5 shadow-[0_2px_10px_rgb(25_29_35/0.08)]"
          style={
            x(hover.t) / W < 0.55
              ? { left: `${(x(hover.t) / W) * 100}%`, transform: 'translateX(14px)' }
              : { left: `${(x(hover.t) / W) * 100}%`, transform: 'translateX(calc(-100% - 14px))' }
          }
        >
          <p className="font-mono text-[10.5px] text-muted">{Math.round(hover.t / 60)} min</p>
          <div className="mt-1.5 flex flex-col gap-1">
            {hover.rows.map((r) => (
              <p key={r.cfg.id} className="flex items-center gap-2 text-[12px] text-body">
                <span className="h-2 w-2 shrink-0 rounded-[2px]" style={{ backgroundColor: r.cfg.color }} aria-hidden="true" />
                {r.cfg.label}
                <span className="ml-auto pl-3 font-mono font-medium text-ink">{fmt(r.v)}</span>
              </p>
            ))}
          </div>
        </div>
      )}
    </div>
  )
}
