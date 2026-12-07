import { useMemo, useState } from 'react'
import { ArrowRight, CaretDown, Check, X } from '@phosphor-icons/react'
import { RESULTS, rankedRuns, type Mode, type Run } from '../../data/results'
import { MODE_COL, MetaChip, RunDot, ScoreBar, Spark, compareHref, runHref } from './shared'

const MAX_COMPARE = 4

/** instances only this run fully solves (code and proof), across runs with finals */
function uniqueSolves(run: Run): number {
  const solvedBy = new Map<string, string[]>()
  for (const f of RESULTS.finals) {
    if (f.mode !== 'codeproof' || f.total === 0 || f.passed < f.total) continue
    solvedBy.set(f.repo, [...(solvedBy.get(f.repo) ?? []), f.run])
  }
  return [...solvedBy.values()].filter((runs) => runs.length === 1 && runs[0] === run.id).length
}

function ExpandedPanel({ run, total }: { run: Run; total: number }) {
  const unique = useMemo(() => uniqueSolves(run), [run])
  return (
    <div className="border-t border-line bg-paper-dim/50 px-4 py-4 sm:px-5">
      <div className="grid grid-cols-1 gap-3 sm:grid-cols-2 lg:grid-cols-[1fr_1fr_1.25fr]">
        {(['codeproof', 'proof'] as Mode[]).map((m) => {
          const s = run.summary[m]
          return (
            <div key={m} className="rounded-pane border border-line bg-paper px-4 py-3.5">
              <p className="font-mono text-[10.5px] uppercase tracking-wide text-faint">{MODE_COL[m]}</p>
              <p className="mt-1.5 font-mono text-[24px] font-medium leading-none text-ink">
                {s.solved} <span className="text-[13px] font-normal text-muted">/ {total} solved</span>
              </p>
              <div className="mt-2.5">
                <ScoreBar value={s.solved} max={total} color={run.color} />
              </div>
              <p className="mt-2 text-[12.5px] text-muted">
                <span className="font-mono font-medium text-body">{s.specPass}%</span> of {s.totalSpecs.toLocaleString('en-US')} specs closed
              </p>
            </div>
          )
        })}
        <div className="rounded-pane border border-line bg-paper px-4 py-3.5 sm:col-span-2 lg:col-span-1">
          <p className="font-mono text-[10.5px] uppercase tracking-wide text-faint">progress over the wall clock</p>
          <div className="mt-2">
            <Spark run={run} />
          </div>
          <p className="mt-1 flex items-center gap-4 text-[11px] text-muted">
            <span className="flex items-center gap-1.5">
              <span className="inline-block h-[2px] w-4" style={{ backgroundColor: run.color }} aria-hidden="true" /> code and proof
            </span>
            <span className="flex items-center gap-1.5">
              <span className="inline-block h-0 w-4 border-t-2 border-dashed opacity-60" style={{ borderColor: run.color }} aria-hidden="true" /> proof only
            </span>
          </p>
        </div>
      </div>
      <div className="mt-3 flex flex-wrap items-center gap-x-5 gap-y-1.5 text-[12.5px] text-muted">
        <span>
          median <span className="font-mono text-body">${run.cost.median}</span> per run, from{' '}
          <span className="font-mono">${run.cost.min}</span> to <span className="font-mono">${run.cost.max}</span>
        </span>
        {unique > 0 && (
          <span>
            solves <span className="font-mono font-medium text-accent">{unique}</span>{' '}
            {unique === 1 ? 'instance' : 'instances'} no other run does
          </span>
        )}
        <a href={runHref(run.id)} className="ml-auto inline-flex items-center gap-1 font-medium text-accent transition-colors hover:text-ink">
          Full run details
          <ArrowRight size={13} aria-hidden="true" />
        </a>
      </div>
    </div>
  )
}

function Board() {
  const ranked = rankedRuns()
  const total = RESULTS.meta.repos
  // the top row starts expanded so the overview panel is discoverable
  const [expanded, setExpanded] = useState<string | null>(ranked[0]?.id ?? null)
  const [selected, setSelected] = useState<string[]>([])

  const toggleSelect = (id: string) =>
    setSelected((s) => (s.includes(id) ? s.filter((x) => x !== id) : s.length >= MAX_COMPARE ? s : [...s, id]))

  const cols =
    'md:grid-cols-[32px_minmax(0,1fr)_150px_78px_74px_60px_64px] lg:grid-cols-[32px_minmax(0,1fr)_165px_82px_76px_62px_190px]'

  return (
    <>
      {/* column headers */}
      <div className={`mt-8 hidden gap-x-3 px-4 pb-2 text-[10.5px] text-muted md:grid ${cols} md:items-end sm:px-5`}>
        <span className="font-mono">#</span>
        <span className="font-mono">run</span>
        <span className="font-mono">solved · code and proof</span>
        <span className="text-right font-mono">proof only</span>
        <span className="text-right font-mono">specs closed</span>
        <span className="text-right font-mono">cost / run</span>
        <span aria-hidden="true" />
      </div>

      <ol className="mt-0 flex flex-col divide-y divide-line overflow-hidden rounded-pane border border-line">
        {ranked.map((run, i) => {
          const cp = run.summary.codeproof
          const isOpen = expanded === run.id
          const isSel = selected.includes(run.id)
          return (
            <li key={run.id} className={i === 0 ? 'bg-[rgb(14_115_85/0.03)]' : 'bg-paper'}>
              <div
                role="button"
                tabIndex={0}
                aria-expanded={isOpen}
                onClick={() => setExpanded(isOpen ? null : run.id)}
                onKeyDown={(e) => {
                  if (e.key === 'Enter' || e.key === ' ') {
                    e.preventDefault()
                    setExpanded(isOpen ? null : run.id)
                  }
                }}
                className={`grid cursor-pointer grid-cols-[minmax(0,1fr)_auto] items-center gap-x-3 gap-y-2.5 px-4 py-4 transition-colors hover:bg-paper-dim/60 sm:px-5 ${cols}`}
              >
                {/* rank */}
                <span
                  className={`hidden h-6 w-6 items-center justify-center rounded-full font-mono text-[12px] md:flex ${
                    i === 0 ? 'bg-accent font-medium text-white' : 'text-muted'
                  }`}
                >
                  {i + 1}
                </span>

                {/* identity */}
                <span className="min-w-0">
                  <span className="flex items-center gap-2">
                    <span className="font-mono text-[12px] text-muted md:hidden">{i + 1}.</span>
                    <RunDot run={run} />
                    <span className="truncate text-[15px] font-medium text-ink">{run.label}</span>
                  </span>
                  <span className="mt-1.5 flex flex-wrap items-center gap-1.5">
                    <MetaChip k="harness">{run.harness}</MetaChip>
                    <MetaChip k="time budget">{run.wall}</MetaChip>
                  </span>
                </span>

                {/* primary score (md+) */}
                <span className="col-span-2 md:col-span-1">
                  <span className="font-mono text-[17px] font-medium text-ink">{cp.solved}</span>
                  <span className="font-mono text-[12px] text-muted"> / {total}</span>
                  <span className="mt-1.5 block">
                    <ScoreBar value={cp.solved} max={total} color={run.color} />
                  </span>
                </span>

                {/* secondary metrics */}
                <span className="text-left font-mono text-[13px] text-body md:text-right">
                  <span className="mr-1 text-[10px] text-faint md:hidden">proof only</span>
                  {run.summary.proof.solved} <span className="text-[11px] text-muted">/ {total}</span>
                </span>
                <span className="text-left font-mono text-[13px] text-body md:text-right">
                  <span className="mr-1 text-[10px] text-faint md:hidden">specs</span>
                  {cp.specPass}%
                </span>
                <span className="text-left font-mono text-[13px] text-muted md:text-right">
                  <span className="mr-1 text-[10px] text-faint md:hidden">cost</span>
                  ${run.cost.median}
                </span>

                {/* controls */}
                <span className="col-start-2 row-start-1 flex items-center justify-end gap-1.5 md:col-start-auto md:row-start-auto">
                  <button
                    type="button"
                    aria-pressed={isSel}
                    aria-label={`${isSel ? 'Remove' : 'Add'} ${run.label} ${isSel ? 'from' : 'to'} comparison`}
                    title={isSel ? 'Remove from comparison' : 'Add to comparison'}
                    onClick={(e) => {
                      e.stopPropagation()
                      toggleSelect(run.id)
                    }}
                    className={`flex h-[24px] items-center gap-1.5 rounded-full border px-1.5 transition-colors lg:px-2.5 ${
                      isSel
                        ? 'border-accent bg-accent text-white'
                        : 'border-line-strong text-muted hover:border-ink hover:text-ink'
                    }`}
                  >
                    <Check size={11} weight="bold" aria-hidden="true" className={isSel ? '' : 'opacity-40'} />
                    <span className="hidden text-[11px] font-medium lg:inline">compare</span>
                  </button>
                  <span
                    aria-hidden="true"
                    className="flex h-[24px] items-center gap-1.5 rounded-full border border-line-strong px-1.5 text-muted transition-colors lg:px-2.5"
                  >
                    <span className="hidden text-[11px] font-medium lg:inline">{isOpen ? 'close' : 'details'}</span>
                    <CaretDown
                      size={12}
                      className={`transition-transform duration-200 ${isOpen ? 'rotate-180' : ''}`}
                    />
                  </span>
                </span>
              </div>
              {isOpen && <ExpandedPanel run={run} total={total} />}
            </li>
          )
        })}
      </ol>

      <p className="mt-3 text-[12.5px] leading-relaxed text-muted">
        Ranked by instances fully solved in code-and-proof mode; {RESULTS.meta.unsolved} instances resist every run in
        both modes. Click any row to expand its overview, or tick{' '}
        <span className="font-medium text-body">compare</span> on two or more runs to see them side by side.
      </p>

      {/* compare bar */}
      {selected.length > 0 && (
        <div className="fixed bottom-5 left-1/2 z-50 flex -translate-x-1/2 items-center gap-3 rounded-full border border-white/10 bg-ink py-2 pl-4 pr-2 shadow-[0_6px_24px_rgb(25_29_35/0.25)]">
          <span className="text-[12.5px] text-white/70">
            {selected.length} of {MAX_COMPARE}
          </span>
          <span className="hidden items-center gap-1.5 sm:flex">
            {selected.map((id) => {
              const run = RESULTS.runs.find((r) => r.id === id)!
              return (
                <span key={id} className="flex items-center gap-1.5 rounded-full bg-white/10 px-2.5 py-1 text-[12px] text-white">
                  <span className="h-1.5 w-1.5 rounded-[2px]" style={{ backgroundColor: run.color }} aria-hidden="true" />
                  {run.short}
                </span>
              )
            })}
          </span>
          {selected.length >= 2 ? (
            <a
              href={compareHref(selected)}
              className="inline-flex items-center gap-1.5 rounded-full bg-accent px-3.5 py-1.5 text-[13px] font-medium text-white transition-[filter] hover:brightness-110"
            >
              Compare
              <ArrowRight size={13} aria-hidden="true" />
            </a>
          ) : (
            <span className="rounded-full bg-white/10 px-3.5 py-1.5 text-[13px] text-white/50">pick one more</span>
          )}
          <button
            type="button"
            onClick={() => setSelected([])}
            aria-label="Clear comparison selection"
            className="flex h-7 w-7 items-center justify-center rounded-full text-white/60 transition-colors hover:bg-white/10 hover:text-white"
          >
            <X size={13} weight="bold" aria-hidden="true" />
          </button>
        </div>
      )}
    </>
  )
}

export default function LeaderboardView() {
  const total = RESULTS.meta.repos

  return (
    <>
      {/* header */}
      <div className="pt-14 md:pt-16">
        <div className="flex flex-wrap items-center gap-x-4 gap-y-2">
          <h1 className="text-[32px] font-semibold tracking-tight text-ink md:text-[40px]">Leaderboard</h1>
          <MetaChip k="eval set">{RESULTS.meta.version}</MetaChip>
        </div>
        <p className="mt-3 max-w-[64ch] text-[15.5px] leading-relaxed text-body">
          Every run tackles all {total} instances once per mode, graded from a clean rebuild against the axiom
          allowlist. Numbers are the best state each run reached within its time budget.
        </p>
      </div>

      <Board />

      <div className="mt-10">
        <a
          href="#/extended"
          className="inline-flex items-center gap-1.5 rounded-full border border-line px-4 py-2 text-[13.5px] font-medium text-body transition-colors hover:border-line-strong hover:text-ink"
        >
          Extended results
          <ArrowRight size={13} aria-hidden="true" />
        </a>
        <span className="ml-3 text-[12.5px] text-muted">progress curves, cost, and the per-instance heatmap</span>
      </div>
    </>
  )
}
