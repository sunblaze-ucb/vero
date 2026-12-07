import { useState } from 'react'
import { ArrowLeft } from '@phosphor-icons/react'
import SolvedOverTime from '../../components/ui/SolvedOverTime'
import ModeToggle, { MODE_LABEL } from '../../components/ui/ModeToggle'
import { RESULTS, type Mode } from '../../data/results'
import CostSection from './CostSection'
import Matrix from './Matrix'
import { MetaChip } from './shared'

export default function ExtendedView() {
  const [mode, setMode] = useState<Mode>('codeproof')
  const total = RESULTS.meta.repos

  return (
    <div className="pt-14 md:pt-16">
      <a href="#/" className="inline-flex items-center gap-1.5 text-[13.5px] text-muted transition-colors hover:text-ink">
        <ArrowLeft size={14} aria-hidden="true" />
        Leaderboard
      </a>

      <div className="mt-6 flex flex-wrap items-center gap-x-4 gap-y-2">
        <h1 className="text-[32px] font-semibold tracking-tight text-ink md:text-[40px]">Extended results</h1>
        <MetaChip k="eval set">{RESULTS.meta.version}</MetaChip>
      </div>
      <p className="mt-3 max-w-[64ch] text-[15.5px] leading-relaxed text-body">
        Every run tackles all {total} instances once per mode with {RESULTS.meta.wallMinutes} minutes of wall-clock
        time. All numbers are the best state each run had reached by that point.
      </p>

      {/* progress over the wall clock */}
      <div className="mt-12">
        <div className="flex flex-wrap items-center justify-between gap-4">
          <h2 className="text-[22px] font-semibold tracking-tight text-ink">Progress over the wall clock</h2>
          <ModeToggle mode={mode} setMode={setMode} />
        </div>
        <div className="mt-6 grid grid-cols-1 gap-10 lg:grid-cols-2">
          <figure>
            <h3 className="text-[13.5px] font-medium text-ink">Instances fully solved</h3>
            <SolvedOverTime mode={mode} metric="solved" height={280} />
          </figure>
          <figure>
            <h3 className="text-[13.5px] font-medium text-ink">Share of all specs closed</h3>
            <SolvedOverTime mode={mode} metric="specPct" height={280} />
          </figure>
        </div>
        <p className="mt-2 max-w-[80ch] text-[12.5px] leading-relaxed text-muted">
          Curves plateau after an agent stops. Left counts instances
          with every spec proved; right counts the share of specs proved.
        </p>
      </div>

      <CostSection />

      {/* per-instance heatmap */}
      <div className="mt-14">
        <h2 className="text-[22px] font-semibold tracking-tight text-ink">Every instance, every run</h2>
        <p className="mt-2 max-w-[76ch] text-[14px] leading-relaxed text-body">
          Percentage of specs closed per instance in {MODE_LABEL[mode].toLowerCase()} mode. Click any column to sort;
          the mode toggle above applies here too.
        </p>
        <Matrix runs={RESULTS.runs} mode={mode} />
      </div>

      {/* conventions */}
      <div className="mt-14 max-w-[74ch]">
        <h2 className="text-[22px] font-semibold tracking-tight text-ink">How to read these numbers</h2>
        <dl className="mt-4 flex flex-col gap-3.5 text-[14px] leading-relaxed text-body">
          <div>
            <dt className="font-medium text-ink">Fully solved</dt>
            <dd>
              Every spec of the instance closed by an accepted, axiom-clean proof in the same snapshot. One open spec
              means the instance does not count.
            </dd>
          </div>
          <div>
            <dt className="font-medium text-ink">Best state reached</dt>
            <dd>
              Curves and final numbers use the best state each run had reached by that point, so a later broken edit
              does not erase earlier progress.
            </dd>
          </div>
        </dl>
      </div>
    </div>
  )
}
