import { useMemo, useState } from 'react'
import { Trophy, X } from '@phosphor-icons/react'
import { MODE_LABEL } from '../../components/ui/ModeToggle'
import { LANG_COLORS } from '../../data/instances'
import { RESULTS, cellOf, type Mode, type Run } from '../../data/results'
import { CellBlock, LANG_OF, SortIcon, rampColor } from './shared'

/**
 * Per-instance heatmap for a set of runs: one column per run, solid ramp cells
 * with the % on an opaque pill, trophy = full solve, cross = none closed.
 * Sortable by any column; `diffOnly` hides rows where all runs agree.
 */
export default function Matrix({ runs, mode, diffOnly = false }: { runs: Run[]; mode: Mode; diffOnly?: boolean }) {
  const [sortKey, setSortKey] = useState<string>('hardest')
  const [sortDir, setSortDir] = useState<'asc' | 'desc'>('desc')

  const repoIds = useMemo(() => [...new Set(RESULTS.finals.map((f) => f.repo))], [])

  const rows = useMemo(() => {
    // difficulty ordering considers every run on the page, hardest first
    const diff = new Map<string, { solved: number; best: number }>()
    for (const f of RESULTS.finals) {
      const e = diff.get(f.repo) ?? { solved: 0, best: 0 }
      if (f.total > 0 && f.passed >= f.total) e.solved++
      e.best = Math.max(e.best, f.total ? f.passed / f.total : 0)
      diff.set(f.repo, e)
    }
    const frac = (repo: string, run: string) => {
      const c = cellOf(repo, run, mode)
      return c.total ? c.passed / c.total : 0
    }
    const dir = sortDir === 'asc' ? 1 : -1
    let arr = repoIds.map((repo) => ({
      repo,
      total: cellOf(repo, runs[0].id, mode).total,
    }))
    if (diffOnly) {
      arr = arr.filter(({ repo }) => {
        const passed = runs.map((r) => cellOf(repo, r.id, mode).passed)
        return new Set(passed).size > 1
      })
    }
    arr.sort((a, b) => {
      if (sortKey === 'hardest') {
        const da = diff.get(a.repo)!
        const db = diff.get(b.repo)!
        return da.solved - db.solved || da.best - db.best || a.repo.localeCompare(b.repo)
      }
      if (sortKey === 'name') return dir * a.repo.localeCompare(b.repo)
      if (sortKey === 'specs') return dir * (a.total - b.total) || a.repo.localeCompare(b.repo)
      return dir * (frac(a.repo, sortKey) - frac(b.repo, sortKey)) || a.repo.localeCompare(b.repo)
    })
    return arr
  }, [mode, sortKey, sortDir, repoIds, runs, diffOnly])

  const toggleSort = (key: string) => {
    if (key === sortKey) setSortDir((d) => (d === 'asc' ? 'desc' : 'asc'))
    else {
      setSortKey(key)
      setSortDir(key === 'name' ? 'asc' : 'desc')
    }
  }

  const colTemplate = { gridTemplateColumns: `minmax(120px,auto) minmax(0,1fr) auto` }
  const runCols = { gridTemplateColumns: `repeat(${runs.length}, minmax(0,1fr))` }
  const minW = Math.min(980, 240 + runs.length * 150)

  return (
    <>
      <div className="mt-5 overflow-x-auto">
        <div className="grid items-center gap-x-3 gap-y-1.5" style={{ ...colTemplate, minWidth: minW }}>
          {/* sortable column headers */}
          <button
            type="button"
            onClick={() => toggleSort('name')}
            className="inline-flex items-center gap-0.5 justify-self-start pb-1 font-mono text-[10.5px] text-muted transition-colors hover:text-ink"
          >
            instance
            <SortIcon active={sortKey === 'name'} dir={sortDir} />
          </button>
          <div className="grid gap-[3px]" style={runCols}>
            {runs.map((run) => (
              <button
                key={run.id}
                type="button"
                onClick={() => toggleSort(run.id)}
                title={run.label}
                className="flex items-start gap-1.5 pb-1 text-left transition-opacity hover:opacity-70"
              >
                <span className="mt-[3px] h-2 w-2 shrink-0 rounded-[2px]" style={{ backgroundColor: run.color }} aria-hidden="true" />
                <span className="text-[11px] leading-tight text-muted">
                  {run.label} <span className="inline-block align-middle"><SortIcon active={sortKey === run.id} dir={sortDir} /></span>
                </span>
              </button>
            ))}
          </div>
          <button
            type="button"
            onClick={() => toggleSort('specs')}
            className="inline-flex items-center justify-end gap-0.5 justify-self-end pb-1 font-mono text-[10.5px] text-faint transition-colors hover:text-ink"
          >
            specs
            <SortIcon active={sortKey === 'specs'} dir={sortDir} />
          </button>

          {rows.map(({ repo, total }) => {
            const lang = LANG_OF.get(repo)
            return (
              <div key={repo} className="contents">
                <div className="flex items-center gap-1.5 overflow-hidden">
                  <span
                    className="h-1.5 w-1.5 shrink-0 rounded-[2px]"
                    style={{ backgroundColor: lang ? LANG_COLORS[lang] : 'var(--color-line-strong)' }}
                    aria-hidden="true"
                    title={lang}
                  />
                  <span className="truncate font-mono text-[11.5px] text-body">{repo}</span>
                </div>
                <div className="grid gap-[3px]" style={runCols}>
                  {runs.map((run) => {
                    const f = cellOf(repo, run.id, mode)
                    const state =
                      f.total > 0 && f.passed >= f.total
                        ? ', fully solved'
                        : f.passed === 0
                          ? ', none closed'
                          : ''
                    return (
                      <CellBlock
                        key={run.id}
                        cell={f}
                        title={
                          f
                            ? `${repo} · ${run.label} (${MODE_LABEL[mode].toLowerCase()}): ${f.passed}/${f.total} specs${state}`
                            : `${repo} · ${run.label}: ${state}`
                        }
                      />
                    )
                  })}
                </div>
                <div className="text-right font-mono text-[10.5px] text-faint">{total}</div>
              </div>
            )
          })}
        </div>
        {rows.length === 0 && (
          <p className="py-6 text-center text-[13px] text-muted">The selected runs agree on every instance in this mode.</p>
        )}
      </div>
      {/* legend */}
      <div className="mt-4 flex flex-wrap items-center gap-x-5 gap-y-2 text-[12px] text-muted">
        <span className="flex items-center gap-1.5">
          <span className="flex gap-[2px]" aria-hidden="true">
            {[10, 30, 60, 85].map((p) => (
              <span key={p} className="h-4 w-6 rounded-[3px] border border-black/[0.05]" style={{ backgroundColor: rampColor(p) }} />
            ))}
          </span>
          % of specs closed (darker is more)
        </span>
        <span className="flex items-center gap-1.5">
          <Trophy size={13} weight="fill" className="text-accent" aria-hidden="true" />
          full solve
        </span>
        <span className="flex items-center gap-1.5">
          <X size={12} weight="bold" className="text-faint" aria-hidden="true" />
          none closed
        </span>
        <span className="flex items-center gap-1.5">row markers use the source-language colors</span>
      </div>
    </>
  )
}
