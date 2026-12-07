import { RESULTS } from '../../data/results'

/**
 * Cost per run: two compact, wide figures side by side. Left, each run's cost
 * range across the suite (min to max) with the median (solid) and mean
 * (dashed) marked. Right, median cost vs. instances fully solved. Both use a
 * log cost axis.
 */
export default function CostSection() {
  const runs = RESULTS.runs

  // shared geometry so the two panels line up in height
  const stripW = 520
  const sM = { l: 90, r: 56, t: 6, b: 22 }
  const rowH = 26
  const gap = 9
  const siw = stripW - sM.l - sM.r
  const LO = 0.5
  const HI = 300
  const lg = (v: number) => Math.log10(Math.min(HI, Math.max(LO, v)))
  const sx = (v: number) => sM.l + ((lg(v) - lg(LO)) / (lg(HI) - lg(LO))) * siw
  const H = sM.t + runs.length * (rowH + gap) - gap + sM.b
  const cTicks = [1, 10, 100]

  // scatter: median cost (log x) vs. instances fully solved in code-and-proof (linear y)
  const scW = 520
  const scM = { l: 34, r: 16, t: 12, b: 30 }
  const siw2 = scW - scM.l - scM.r
  const sih = H - scM.t - scM.b
  const XLO = 8
  const XHI = 120
  const xl = (v: number) => Math.log10(Math.min(XHI, Math.max(XLO, v)))
  const cx2 = (v: number) => scM.l + ((xl(v) - xl(XLO)) / (xl(XHI) - xl(XLO))) * siw2
  const total = RESULTS.meta.repos
  const cy2 = (v: number) => scM.t + sih - (v / total) * sih
  const pts = runs.map((run) => ({ run, spend: run.cost.median, solved: run.summary.codeproof.solved }))
  // labels sit right of their dot; nudge apart when two runs land on ~the same point
  const labels = pts
    .map((p) => ({ ...p, lx: cx2(p.spend) + 11, ly: cy2(p.solved) + 3.5 }))
    .sort((a, b) => a.ly - b.ly || a.lx - b.lx)
  for (let i = 1; i < labels.length; i++) {
    const prev = labels[i - 1]
    if (Math.abs(labels[i].ly - prev.ly) < 13 && Math.abs(labels[i].lx - prev.lx) < 96) {
      labels[i].ly = prev.ly + 13
      const right = Math.max(prev.lx, labels[i].lx)
      prev.lx = right
      labels[i].lx = right
    }
  }
  const xTicks = [10, 30, 100]
  const yTicks = [0, 20, 40]

  return (
    <div className="mt-14">
      <h2 className="text-[22px] font-semibold tracking-tight text-ink">Cost per run</h2>
      <p className="mt-2 max-w-[74ch] text-[14px] leading-relaxed text-body">
        Cost of each run across all {RESULTS.meta.repos} instances and both modes. Left, the range from the
        cheapest to the priciest instance, with the median (solid) and mean (dashed). Right, median cost against
        instances fully solved in code-and-proof mode.
      </p>
      <div className="mt-6 grid grid-cols-1 gap-4 lg:grid-cols-2">
        {/* per-run cost range */}
        <div className="rounded-pane border border-line bg-paper-dim px-4 py-4">
          <p className="mb-1 text-[12.5px] font-medium text-ink">Range across the suite</p>
          <svg viewBox={`0 0 ${stripW} ${H}`} className="w-full" role="img" aria-label="Per-run cost range by run: min to max with median and mean, log scale">
            {cTicks.map((t) => (
              <line key={t} x1={sx(t)} x2={sx(t)} y1={sM.t} y2={H - sM.b + 4} stroke="var(--color-line)" strokeWidth="1" />
            ))}
            {runs.map((run, li) => {
              const top = sM.t + li * (rowH + gap)
              const cy = top + rowH / 2
              const { median, mean, min, max } = run.cost
              return (
                <g key={run.id}>
                  <text x={sM.l - 10} y={cy + 3.5} textAnchor="end" fontSize="11" fill="var(--color-body)" fontFamily="var(--font-sans)">
                    {run.short}
                  </text>
                  <rect x={sx(min)} y={cy - 4} width={Math.max(2, sx(max) - sx(min))} height={8} rx={4} fill={run.color} opacity="0.3" />
                  <line x1={sx(mean)} x2={sx(mean)} y1={top + 2} y2={top + rowH - 2} stroke="var(--color-muted)" strokeWidth="1.5" strokeDasharray="2 2" />
                  <line x1={sx(median)} x2={sx(median)} y1={top + 1} y2={top + rowH - 1} stroke="var(--color-ink)" strokeWidth="2" />
                  <text x={stripW - sM.r + 7} y={cy - 1} fontSize="9.5" fill="var(--color-ink)" fontFamily="var(--font-mono)">
                    ${median}
                  </text>
                  <text x={stripW - sM.r + 7} y={cy + 10} fontSize="9" fill="var(--color-muted)" fontFamily="var(--font-mono)">
                    µ ${mean}
                  </text>
                </g>
              )
            })}
            {cTicks.map((t) => (
              <text key={t} x={sx(t)} y={H - 6} textAnchor="middle" fontSize="10" fill="var(--color-faint)" fontFamily="var(--font-mono)">
                ${t}
              </text>
            ))}
            <line x1={sM.l} x2={stripW - sM.r} y1={H - sM.b + 4} y2={H - sM.b + 4} stroke="var(--color-line-strong)" strokeWidth="1" />
          </svg>
          <p className="mt-2 flex flex-wrap items-center gap-x-4 gap-y-1 text-[11px] text-muted">
            <span>bar spans the cheapest to the priciest run</span>
            <span className="flex items-center gap-1.5">
              <span className="inline-block h-3 w-[2px] bg-ink" aria-hidden="true" /> median
            </span>
            <span className="flex items-center gap-1.5">
              <span className="inline-block h-3 w-0 border-l border-dashed border-[var(--color-muted)]" aria-hidden="true" /> mean
            </span>
          </p>
        </div>

        {/* spend vs. success */}
        <div className="rounded-pane border border-line bg-paper-dim px-4 py-4">
          <p className="mb-1 text-[12.5px] font-medium text-ink">Spend vs. instances solved</p>
          <svg viewBox={`0 0 ${scW} ${H}`} className="w-full" role="img" aria-label="Median cost per run versus instances fully solved, by run">
            {yTicks.map((t) => (
              <g key={t}>
                <line x1={scM.l} x2={scW - scM.r} y1={cy2(t)} y2={cy2(t)} stroke="var(--color-line)" strokeWidth="1" />
                <text x={scM.l - 6} y={cy2(t) + 3.5} textAnchor="end" fontSize="9.5" fill="var(--color-faint)" fontFamily="var(--font-mono)">
                  {t}
                </text>
              </g>
            ))}
            {xTicks.map((t) => (
              <text key={t} x={cx2(t)} y={H - 6} textAnchor="middle" fontSize="10" fill="var(--color-faint)" fontFamily="var(--font-mono)">
                ${t}
              </text>
            ))}
            {/* axes */}
            <line x1={scM.l} x2={scM.l} y1={scM.t} y2={scM.t + sih} stroke="var(--color-line-strong)" strokeWidth="1" />
            <line x1={scM.l} x2={scW - scM.r} y1={scM.t + sih} y2={scM.t + sih} stroke="var(--color-line-strong)" strokeWidth="1" />
            {labels.map((p) => (
              <g key={p.run.id}>
                <circle cx={cx2(p.spend)} cy={cy2(p.solved)} r="6" fill={p.run.color} stroke="var(--color-paper)" strokeWidth="1.5" />
                <text x={p.lx} y={p.ly} fontSize="10.5" fill="var(--color-ink)" fontFamily="var(--font-sans)">
                  {p.run.short}
                </text>
              </g>
            ))}
          </svg>
          <p className="mt-2 text-[11px] text-muted">median cost (log) vs. instances fully solved (of {total}), code-and-proof</p>
        </div>
      </div>
    </div>
  )
}
