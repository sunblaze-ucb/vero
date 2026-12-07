import { useMemo, useState } from 'react'
import { ArrowLeft } from '@phosphor-icons/react'
import SolvedOverTime from '../../components/ui/SolvedOverTime'
import ModeToggle, { MODE_LABEL } from '../../components/ui/ModeToggle'
import { runById, type Mode, type Run } from '../../data/results'
import { RunDot, runHref } from './shared'
import Matrix from './Matrix'

type MetricRow = {
  label: string
  value: (r: Run) => string
  /** numeric key for best-of-row highlighting; omit for descriptive rows */
  num?: (r: Run) => number
  /** lower is better (cost) */
  invert?: boolean
}


const METRICS: MetricRow[] = [
  { label: 'Fully solved · code and proof', value: (r) => String(r.summary.codeproof.solved), num: (r) => r.summary.codeproof.solved },
  { label: 'Fully solved · proof only', value: (r) => String(r.summary.proof.solved), num: (r) => r.summary.proof.solved },
  { label: 'Specs closed · code and proof', value: (r) => `${r.summary.codeproof.specPass}%`, num: (r) => r.summary.codeproof.specPass },
  { label: 'Specs closed · proof only', value: (r) => `${r.summary.proof.specPass}%`, num: (r) => r.summary.proof.specPass },
  { label: 'Median cost / run', value: (r) => `$${r.cost.median}`, num: (r) => r.cost.median, invert: true },
  { label: 'Harness', value: (r) => r.harness },
  { label: 'Time budget', value: (r) => r.wall },
]

export default function CompareView({ ids }: { ids: string[] }) {
  const runs = useMemo(() => ids.map(runById).filter((r): r is Run => Boolean(r)), [ids])
  const [mode, setMode] = useState<Mode>('codeproof')
  const [diffOnly, setDiffOnly] = useState(true)

  if (runs.length < 2) {
    return (
      <div className="pt-14 md:pt-16">
        <a href="#/" className="inline-flex items-center gap-1.5 text-[13.5px] text-muted transition-colors hover:text-ink">
          <ArrowLeft size={14} aria-hidden="true" />
          Leaderboard
        </a>
        <h1 className="mt-6 text-[28px] font-semibold tracking-tight text-ink">Nothing to compare</h1>
        <p className="mt-3 text-[15px] text-body">Pick at least two runs on the leaderboard to compare them.</p>
      </div>
    )
  }

  const runIds = runs.map((r) => r.id)

  return (
    <div className="pt-14 md:pt-16">
      <a href="#/" className="inline-flex items-center gap-1.5 text-[13.5px] text-muted transition-colors hover:text-ink">
        <ArrowLeft size={14} aria-hidden="true" />
        Leaderboard
      </a>
      <h1 className="mt-6 text-[30px] font-semibold tracking-tight text-ink md:text-[36px]">Compare runs</h1>

      {/* metric table, one column per run */}
      <div className="mt-8 overflow-x-auto rounded-pane border border-line">
        <table className="w-full text-sm" style={{ minWidth: 320 + runs.length * 150 }}>
          <thead className="bg-paper-dim">
            <tr>
              <th scope="col" className="px-5 py-3 text-left text-xs font-normal text-muted">
                Metric
              </th>
              {runs.map((r) => (
                <th key={r.id} scope="col" className="px-4 py-3 text-right font-normal">
                  <a href={runHref(r.id)} className="inline-flex items-center gap-2 text-[13px] font-medium text-ink transition-colors hover:text-accent">
                    <RunDot run={r} size={9} />
                    {r.label}
                  </a>
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {METRICS.map((m) => {
              const nums = m.num ? runs.map((r) => m.num!(r)).filter((v): v is number => v != null) : []
              const best = nums.length >= 2 ? (m.invert ? Math.min(...nums) : Math.max(...nums)) : null
              return (
                <tr key={m.label} className="border-t border-line">
                  <td className="px-5 py-2.5 text-[13px] text-body">{m.label}</td>
                  {runs.map((r) => {
                    const isBest = best != null && m.num!(r) === best
                    return (
                      <td
                        key={r.id}
                        className={`px-4 py-2.5 text-right font-mono text-[13px] ${isBest ? 'font-medium text-accent' : 'text-body'}`}
                      >
                        {m.value(r)}
                      </td>
                    )
                  })}
                </tr>
              )
            })}
          </tbody>
        </table>
      </div>
      <p className="mt-2 text-[12px] text-muted">The best value in each comparable row is highlighted.</p>

      {/* overlaid progress */}
      <div className="mt-14">
          <div className="flex flex-wrap items-center justify-between gap-4">
            <h2 className="text-[20px] font-semibold tracking-tight text-ink">Progress over the wall clock</h2>
            <ModeToggle mode={mode} setMode={setMode} />
          </div>
          <div className="mt-5 grid grid-cols-1 gap-8 lg:grid-cols-2">
            <figure>
              <h3 className="text-[13px] font-medium text-ink">Instances fully solved</h3>
              <SolvedOverTime mode={mode} metric="solved" height={280} runs={runIds} />
            </figure>
            <figure>
              <h3 className="text-[13px] font-medium text-ink">Share of all specs closed</h3>
              <SolvedOverTime mode={mode} metric="specPct" height={280} runs={runIds} />
            </figure>
          </div>
        </div>

      {/* per-instance side by side */}
      <div className="mt-14">
          <div className="flex flex-wrap items-center justify-between gap-4">
            <h2 className="text-[20px] font-semibold tracking-tight text-ink">Instance by instance</h2>
            <label className="flex cursor-pointer items-center gap-2 text-[13px] text-body">
              <input
                type="checkbox"
                checked={diffOnly}
                onChange={(e) => setDiffOnly(e.target.checked)}
                className="h-3.5 w-3.5 accent-[var(--color-accent)]"
              />
              differences only
            </label>
          </div>
          <p className="mt-2 max-w-[76ch] text-[13.5px] leading-relaxed text-body">
            Specs closed per instance in {MODE_LABEL[mode].toLowerCase()} mode (the toggle above applies).
          </p>
          <Matrix runs={runs} mode={mode} diffOnly={diffOnly} />
        </div>
    </div>
  )
}
