import { useMemo, useState } from 'react'
import { ArrowLeft } from '@phosphor-icons/react'
import { LANG_COLORS } from '../../data/instances'
import { RESULTS, cellOf, curveOf, rankedRuns, runById, type Mode, type Run } from '../../data/results'
import { CellBlock, LANG_OF, MODE_COL, MetaChip, RunDot, ScoreBar, SortIcon } from './shared'

/** step chart of one run, both modes overlaid: solid = code and proof, dashed = proof only */
function DualModeChart({ run, metric }: { run: Run; metric: 'solved' | 'specPct' }) {
  const cp = curveOf(run.id, 'codeproof')
  const po = curveOf(run.id, 'proof')
  const W = 560
  const H = 240
  const M = { l: 38, r: 118, t: 14, b: 28 }
  const grid = RESULTS.grid
  const tMax = grid[grid.length - 1]
  const yMax = metric === 'solved' ? RESULTS.meta.repos : 100
  const yTicks = metric === 'solved' ? [0, 20, 40] : [0, 25, 50, 75, 100]
  const x = (t: number) => M.l + (t / tMax) * (W - M.l - M.r)
  const y = (v: number) => M.t + (H - M.t - M.b) - (v / yMax) * (H - M.t - M.b)
  const path = (vals: number[]) => {
    let d = `M ${x(grid[0])} ${y(vals[0])}`
    for (let i = 1; i < grid.length; i++) {
      d += ` H ${x(grid[i])}`
      if (vals[i] !== vals[i - 1]) d += ` V ${y(vals[i])}`
    }
    return d
  }
  const fmt = (v: number) => (metric === 'solved' ? String(v) : `${Math.round(v)}%`)
  const series = (['codeproof', 'proof'] as Mode[]).flatMap((m) => {
    const c = m === 'codeproof' ? cp : po
    if (!c) return []
    const vals = c[metric]
    return [{ mode: m, vals, final: vals[vals.length - 1] }]
  })
  const labels = series.map((s) => ({ ...s, ly: y(s.final) })).sort((a, b) => a.ly - b.ly)
  for (let i = 1; i < labels.length; i++) {
    if (labels[i].ly - labels[i - 1].ly < 14) labels[i].ly = labels[i - 1].ly + 14
  }
  const xTicks = [0, 1800, 3600, 5400]
  return (
    <svg
      viewBox={`0 0 ${W} ${H}`}
      className="w-full"
      role="img"
      aria-label={`${run.label}: ${metric === 'solved' ? 'instances fully solved' : 'share of specs closed'} over time, both modes`}
    >
      {yTicks.map((v) => (
        <g key={v}>
          <line x1={M.l} x2={W - M.r} y1={y(v)} y2={y(v)} stroke="var(--color-line)" strokeWidth="1" />
          <text x={M.l - 7} y={y(v) + 3.5} textAnchor="end" fontSize="10.5" fill="var(--color-faint)" fontFamily="var(--font-mono)">
            {metric === 'solved' ? v : `${v}%`}
          </text>
        </g>
      ))}
      {xTicks.map((t) => (
        <text key={t} x={x(t)} y={H - 8} textAnchor={t === 0 ? 'start' : 'middle'} fontSize="10.5" fill="var(--color-faint)" fontFamily="var(--font-mono)">
          {t === tMax ? `${t / 60} min` : t / 60}
        </text>
      ))}
      {/* axes */}
      <line x1={M.l} x2={M.l} y1={M.t} y2={y(0)} stroke="var(--color-line-strong)" strokeWidth="1" />
      <line x1={M.l} x2={W - M.r} y1={y(0)} y2={y(0)} stroke="var(--color-line-strong)" strokeWidth="1" />
      {series.map((s) => (
        <path
          key={s.mode}
          d={path(s.vals)}
          fill="none"
          stroke={run.color}
          strokeWidth={s.mode === 'codeproof' ? 2.2 : 1.8}
          strokeDasharray={s.mode === 'proof' ? '4 4' : undefined}
          opacity={s.mode === 'proof' ? 0.6 : 1}
          strokeLinejoin="round"
        />
      ))}
      {labels.map((s) => (
        <g key={s.mode}>
          <circle cx={x(tMax)} cy={y(s.final)} r="3" fill={run.color} opacity={s.mode === 'proof' ? 0.6 : 1} />
          <text x={x(tMax) + 8} y={s.ly + 3.5} fontSize="11" fill="var(--color-body)" fontFamily="var(--font-sans)">
            <tspan fontWeight="600">{fmt(s.final)}</tspan>
            <tspan fill="var(--color-muted)"> {MODE_COL[s.mode]}</tspan>
          </text>
        </g>
      ))}
    </svg>
  )
}

type SortKey = 'name' | 'specs' | 'cp' | 'po'

function InstanceTable({ run }: { run: Run }) {
  const [sortKey, setSortKey] = useState<SortKey>('cp')
  const [sortDir, setSortDir] = useState<'asc' | 'desc'>('desc')

  const repoIds = useMemo(
    () => [...new Set(RESULTS.finals.filter((f) => f.run === run.id).map((f) => f.repo))],
    [run.id],
  )

  const rows = useMemo(() => {
    const frac = (repo: string, m: Mode) => {
      const c = cellOf(repo, run.id, m)
      return c.total ? c.passed / c.total : 0
    }
    const dir = sortDir === 'asc' ? 1 : -1
    return repoIds
      .map((repo) => ({
        repo,
        cp: cellOf(repo, run.id, 'codeproof'),
        po: cellOf(repo, run.id, 'proof'),
      }))
      .sort((a, b) => {
        if (sortKey === 'name') return dir * a.repo.localeCompare(b.repo)
        if (sortKey === 'specs') return dir * (a.cp.total - b.cp.total) || a.repo.localeCompare(b.repo)
        const m: Mode = sortKey === 'cp' ? 'codeproof' : 'proof'
        return dir * (frac(a.repo, m) - frac(b.repo, m)) || a.repo.localeCompare(b.repo)
      })
  }, [repoIds, run.id, sortKey, sortDir])

  const toggleSort = (key: SortKey) => {
    if (key === sortKey) setSortDir((d) => (d === 'asc' ? 'desc' : 'asc'))
    else {
      setSortKey(key)
      setSortDir(key === 'name' ? 'asc' : 'desc')
    }
  }
  const header = (key: SortKey, label: string, align: 'left' | 'right' = 'left') => (
    <button
      type="button"
      onClick={() => toggleSort(key)}
      className={`inline-flex items-center gap-1 text-muted transition-colors hover:text-ink ${align === 'right' ? 'justify-end' : ''}`}
    >
      {label}
      <SortIcon active={sortKey === key} dir={sortDir} />
    </button>
  )

  const modeCell = (cell: ReturnType<typeof cellOf>) => (
    <div className="flex items-center gap-2.5">
      <div className="w-[64px] shrink-0">
        <CellBlock cell={cell} />
      </div>
      <span className="font-mono text-[12px] text-body">
        {cell.passed}
        <span className="text-muted">/{cell.total}</span>
      </span>
    </div>
  )

  return (
    <div className="mt-4 max-h-[620px] overflow-auto rounded-pane border border-line">
      <table className="w-full min-w-[640px] text-sm">
        <thead className="sticky top-0 z-10 bg-paper-dim">
          <tr className="text-left text-xs">
            <th scope="col" className="px-5 py-3 font-normal">{header('name', 'Instance')}</th>
            <th scope="col" className="px-4 py-3 font-normal">{header('cp', 'Code and proof')}</th>
            <th scope="col" className="px-4 py-3 font-normal">{header('po', 'Proof only')}</th>
            <th scope="col" className="px-5 py-3 text-right font-normal">{header('specs', 'Specs', 'right')}</th>
          </tr>
        </thead>
        <tbody>
          {rows.map(({ repo, cp, po }) => {
            const lang = LANG_OF.get(repo)
            return (
              <tr key={repo} className="border-t border-line transition-colors hover:bg-paper-dim/60">
                <td className="px-5 py-2">
                  <span className="flex items-center gap-2">
                    <span
                      className="h-2 w-2 shrink-0 rounded-[2px]"
                      style={{ backgroundColor: lang ? LANG_COLORS[lang] : 'var(--color-line-strong)' }}
                      aria-hidden="true"
                      title={lang}
                    />
                    <span className="font-mono text-[12.5px] text-ink">{repo}</span>
                  </span>
                </td>
                <td className="px-4 py-2">{modeCell(cp)}</td>
                <td className="px-4 py-2">{modeCell(po)}</td>
                <td className="px-5 py-2 text-right font-mono text-[12px] text-faint">{cp?.total ?? po?.total ?? 0}</td>
              </tr>
            )
          })}
        </tbody>
      </table>
    </div>
  )
}

export default function RunDetail({ id }: { id: string }) {
  const run = runById(id)
  const total = RESULTS.meta.repos

  if (!run) {
    return (
      <div className="pt-14 md:pt-16">
        <a href="#/" className="inline-flex items-center gap-1.5 text-[13.5px] text-muted transition-colors hover:text-ink">
          <ArrowLeft size={14} aria-hidden="true" />
          Leaderboard
        </a>
        <h1 className="mt-6 text-[28px] font-semibold tracking-tight text-ink">Unknown run</h1>
        <p className="mt-3 text-[15px] text-body">No run named "{id}" exists in the current dataset.</p>
      </div>
    )
  }

  const rank = rankedRuns().findIndex((r) => r.id === run.id) + 1

  return (
    <div className="pt-14 md:pt-16">
      <a href="#/" className="inline-flex items-center gap-1.5 text-[13.5px] text-muted transition-colors hover:text-ink">
        <ArrowLeft size={14} aria-hidden="true" />
        Leaderboard
      </a>

      {/* header */}
      <div className="mt-6 flex flex-wrap items-center gap-x-3 gap-y-2">
        <RunDot run={run} size={14} />
        <h1 className="text-[30px] font-semibold tracking-tight text-ink md:text-[36px]">{run.label}</h1>
        <span className="font-mono text-[13px] text-muted">rank {rank} of {RESULTS.runs.length}</span>
      </div>
      <div className="mt-3 flex flex-wrap items-center gap-1.5">
        <MetaChip k="harness">{run.harness}</MetaChip>
        <MetaChip k="time budget">{run.wall}</MetaChip>
        <MetaChip k="median cost">${run.cost.median} / run</MetaChip>
      </div>

      {/* stat tiles */}
      <div className="mt-8 grid grid-cols-2 gap-3 lg:grid-cols-4">
        {(['codeproof', 'proof'] as Mode[]).map((m) => {
          const s = run.summary[m]
          return (
            <div key={`solved-${m}`} className="rounded-pane border border-line bg-paper-dim px-4 py-3.5">
              <p className="font-mono text-[10.5px] uppercase tracking-wide text-faint">solved · {MODE_COL[m]}</p>
              <p className="mt-1.5 font-mono text-[26px] font-medium leading-none text-ink">
                {s.solved} <span className="text-[13px] font-normal text-muted">/ {total}</span>
              </p>
              <div className="mt-2.5">
                <ScoreBar value={s.solved} max={total} color={run.color} />
              </div>
            </div>
          )
        })}
        {(['codeproof', 'proof'] as Mode[]).map((m) => {
          const s = run.summary[m]
          return (
            <div key={`specs-${m}`} className="rounded-pane border border-line bg-paper-dim px-4 py-3.5">
              <p className="font-mono text-[10.5px] uppercase tracking-wide text-faint">specs closed · {MODE_COL[m]}</p>
              <p className="mt-1.5 font-mono text-[26px] font-medium leading-none text-ink">
                {s.specPass}<span className="text-[15px] font-normal text-muted">%</span>
              </p>
              <p className="mt-2.5 text-[11.5px] text-muted">of {s.totalSpecs.toLocaleString('en-US')} specs</p>
            </div>
          )
        })}
      </div>

      {/* progress */}
      <div className="mt-12">
          <h2 className="text-[20px] font-semibold tracking-tight text-ink">Progress over the wall clock</h2>
          <div className="mt-5 grid grid-cols-1 gap-8 lg:grid-cols-2">
            <figure>
              <h3 className="text-[13px] font-medium text-ink">Instances fully solved</h3>
              <DualModeChart run={run} metric="solved" />
            </figure>
            <figure>
              <h3 className="text-[13px] font-medium text-ink">Share of all specs closed</h3>
              <DualModeChart run={run} metric="specPct" />
            </figure>
          </div>
        </div>

      {/* per-instance results */}
      <div className="mt-12">
        <h2 className="text-[20px] font-semibold tracking-tight text-ink">Per-instance results</h2>
        <p className="mt-2 max-w-[74ch] text-[13.5px] leading-relaxed text-body">
          Specs closed per instance in each mode. Click a header to sort.
        </p>
        <InstanceTable run={run} />
      </div>
    </div>
  )
}
