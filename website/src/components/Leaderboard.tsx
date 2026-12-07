import { useState } from 'react'
import Section from './ui/Section'
import CountUp from './ui/CountUp'
import SolvedOverTime from './ui/SolvedOverTime'
import ModeToggle, { MODE_LABEL } from './ui/ModeToggle'
import { RESULTS, rankedRuns, type Mode } from '../data/results'

export default function Leaderboard() {
  const [mode, setMode] = useState<Mode>('codeproof')
  const total = RESULTS.meta.repos
  const best = rankedRuns()[0]
  const unsolved = RESULTS.meta.unsolved

  return (
    <Section
      id="leaderboard"
      title="How far do agents actually get?"
      intro={
        <p>
          Ranked by instances fully solved: every spec closed, axiom-clean. Each run gets 90 minutes of wall-clock
          time. GPT-5.5 runs under Codex, the Claude models under Claude Code. Results are
          on eval set {RESULTS.meta.version}.
        </p>
      }
    >
      <div className="grid grid-cols-1 gap-10 lg:grid-cols-[minmax(0,2fr)_minmax(0,3fr)] lg:gap-14">
        {/* the takeaway */}
        <div className="flex flex-col">
          <p className="text-[12.5px] font-medium text-muted">Best result so far</p>
          <p className="mt-2 font-mono text-[64px] font-medium leading-[1.1] tracking-tight">
            <span className="text-accent">
              <CountUp value={String(best.summary.codeproof.solved)} />
            </span>
            <span className="text-[32px] text-faint"> / {total}</span>
          </p>
          <p className="mt-3 max-w-[40ch] text-[15px] leading-relaxed text-body">
            {best.label} fully solves {best.summary.codeproof.solved} instances in code-and-proof mode (closing{' '}
            {best.summary.codeproof.specPass}% of all specs) and {best.summary.proof.solved} in proof-only (
            {best.summary.proof.specPass}%);{' '}
            <span className="font-medium text-ink">{unsolved} instances resist every configuration</span> tested.
          </p>
          <p className="mt-4 max-w-[44ch] text-[12.5px] leading-relaxed text-muted">
            Curves show the best state each run had reached over time.
          </p>
          <div className="mt-6">
            <a
              href="/leaderboard/"
              className="inline-flex items-center rounded-full bg-accent px-4 py-2 text-[13px] font-medium text-white transition-[filter] hover:brightness-110"
            >
              Full leaderboard
            </a>
          </div>
        </div>

        {/* instances solved over wall-clock time, mode switchable */}
        <figure>
          <div className="mb-3 flex items-center justify-start">
            <ModeToggle mode={mode} setMode={setMode} />
          </div>
          <SolvedOverTime mode={mode} />
          <figcaption className="mt-2 text-[12.5px] leading-relaxed text-muted">
            Instances fully solved over wall-clock time, {MODE_LABEL[mode].toLowerCase()} mode. Per-run details,
            comparisons, and the per-instance grid are on the full leaderboard.
          </figcaption>
        </figure>
      </div>
    </Section>
  )
}
