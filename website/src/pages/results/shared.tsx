import { useEffect, useState } from 'react'
import { CaretDown, CaretUp, CaretUpDown, Trophy, X } from '@phosphor-icons/react'
import { INSTANCES } from '../../data/instances'
import { RESULTS, curveOf, type FinalCell, type Mode, type Run } from '../../data/results'

/* ---------- hash routing: #/ (leaderboard) · #/run/<id> · #/compare/<a,b> ---------- */

export type Route =
  | { view: 'index' }
  | { view: 'run'; id: string }
  | { view: 'compare'; ids: string[] }
  | { view: 'extended' }

export function parseRoute(hash: string): Route {
  const run = hash.match(/^#\/run\/([\w.-]+)/)
  if (run) return { view: 'run', id: decodeURIComponent(run[1]) }
  const cmp = hash.match(/^#\/compare\/([\w.,-]+)/)
  if (cmp) return { view: 'compare', ids: [...new Set(cmp[1].split(',').filter(Boolean))] }
  if (hash.startsWith('#/extended')) return { view: 'extended' }
  return { view: 'index' }
}

export function useRoute(): Route {
  const [route, setRoute] = useState<Route>(() => parseRoute(window.location.hash))
  useEffect(() => {
    const onHash = () => {
      setRoute(parseRoute(window.location.hash))
      window.scrollTo(0, 0)
    }
    window.addEventListener('hashchange', onHash)
    return () => window.removeEventListener('hashchange', onHash)
  }, [])
  return route
}

export const runHref = (id: string) => `#/run/${encodeURIComponent(id)}`
export const compareHref = (ids: string[]) => `#/compare/${ids.join(',')}`

/* ---------- shared lookups ---------- */

export const LANG_OF = new Map(INSTANCES.map((i) => [i.id, i.lang]))

/* sequential ramp for the heatmap, one hue light to dark; full solve = darkest */
export function rampColor(pct: number): string {
  if (pct >= 100) return '#0e7355'
  if (pct >= 75) return '#379a75'
  if (pct >= 50) return '#6fb598'
  if (pct >= 25) return '#a3cfbd'
  if (pct > 0) return '#cfe5db'
  return '#eef1f0'
}

/* ---------- small building blocks ---------- */

/** key-value chip for run metadata (harness, effort, wall clock) */
export function MetaChip({ k, children }: { k: string; children: React.ReactNode }) {
  return (
    <span className="inline-flex items-baseline gap-1.5 rounded-ctl border border-line bg-paper px-2 py-[3px] text-[11.5px]">
      <span className="font-mono text-[10px] text-faint">{k}</span>
      <span className="font-medium text-body">{children}</span>
    </span>
  )
}

export function RunDot({ run, size = 10 }: { run: Run; size?: number }) {
  return (
    <span
      className="inline-block shrink-0 rounded-[3px]"
      style={{ width: size, height: size, backgroundColor: run.color }}
      aria-hidden="true"
    />
  )
}

/** one matrix / table cell: solid ramp block with trophy, cross, or % pill */
export function CellBlock({ cell, title }: { cell: FinalCell; title?: string }) {
  const pct = cell.total ? (cell.passed / cell.total) * 100 : 0
  const full = cell.total > 0 && cell.passed >= cell.total
  const zero = cell.passed === 0
  return (
    <div
      className="flex h-[26px] items-center justify-center rounded-[5px] border border-black/[0.05]"
      style={{ backgroundColor: full ? 'var(--color-accent)' : rampColor(pct) }}
      title={title}
    >
      {full ? (
        <Trophy size={13} weight="fill" className="text-white" aria-hidden="true" />
      ) : zero ? (
        <X size={11} weight="bold" className="text-faint" aria-hidden="true" />
      ) : (
        <span className="rounded-[4px] bg-paper/80 px-1.5 py-0.5 font-mono text-[10.5px] font-medium text-ink">
          {Math.round(pct)}%
        </span>
      )}
    </div>
  )
}

/** sortable-column affordance: neutral caret when inactive, directional when active */
export function SortIcon({ active, dir }: { active: boolean; dir: 'asc' | 'desc' }) {
  if (!active) return <CaretUpDown size={10} weight="bold" className="shrink-0 text-faint/60" aria-hidden="true" />
  return dir === 'asc' ? (
    <CaretUp size={10} weight="bold" className="shrink-0 text-ink" aria-hidden="true" />
  ) : (
    <CaretDown size={10} weight="bold" className="shrink-0 text-ink" aria-hidden="true" />
  )
}

/** thin horizontal progress bar, value/max in the run's color (accent default) */
export function ScoreBar({ value, max, color = 'var(--color-accent)' }: { value: number; max: number; color?: string }) {
  return (
    <div className="h-[5px] w-full overflow-hidden rounded-full bg-line/60" aria-hidden="true">
      <div className="h-full rounded-full" style={{ width: `${Math.max(2, (value / max) * 100)}%`, backgroundColor: color }} />
    </div>
  )
}

/** solved-over-time sparkline for one run, both modes */
export function Spark({ run, height = 64 }: { run: Run; height?: number }) {
  const cp = curveOf(run.id, 'codeproof')
  const po = curveOf(run.id, 'proof')
  const W = 240
  const H = height
  const M = { l: 2, r: 34, t: 6, b: 4 }
  const grid = RESULTS.grid
  const tMax = grid[grid.length - 1]
  const yMax = RESULTS.meta.repos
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
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="w-full" role="img" aria-label={`${run.label}: instances solved over the wall clock`}>
      <line x1={M.l} x2={W - M.r} y1={y(0)} y2={y(0)} stroke="var(--color-line)" strokeWidth="1" />
      {po && <path d={path(po.solved)} fill="none" stroke={run.color} strokeWidth="1.6" strokeDasharray="3 3" opacity="0.55" />}
      {cp && <path d={path(cp.solved)} fill="none" stroke={run.color} strokeWidth="2" />}
      {cp && (
        <text x={W - M.r + 5} y={y(cp.solved[cp.solved.length - 1]) + 3.5} fontSize="10" fontWeight="600" fill="var(--color-ink)" fontFamily="var(--font-mono)">
          {cp.solved[cp.solved.length - 1]}
        </text>
      )}
    </svg>
  )
}

/* per-mode column labels used across views */
export const MODE_COL: Record<Mode, string> = { codeproof: 'code and proof', proof: 'proof only' }
