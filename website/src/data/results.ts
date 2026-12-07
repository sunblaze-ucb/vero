import data from './results.json'

export type Mode = 'codeproof' | 'proof'

export type ModeSummary = { solved: number; specPass: number; totalSpecs: number }

export type Run = {
  id: string
  harness: string
  wall: string
  label: string
  short: string
  color: string
  cost: { median: number; mean: number; min: number; max: number }
  summary: Record<Mode, ModeSummary>
}

export type Curve = { run: string; mode: Mode; solved: number[]; specPct: number[] }
export type FinalCell = { repo: string; run: string; mode: Mode; total: number; passed: number }

export const RESULTS = data as {
  meta: {
    /** evaluation-set version the results are reported on */
    version: string
    repos: number
    wallMinutes: number
    /** instances fully solved by no run in either mode */
    unsolved: number
  }
  runs: Run[]
  grid: number[]
  curves: Curve[]
  finals: FinalCell[]
}

export const runById = (id: string) => RESULTS.runs.find((r) => r.id === id)

export const summaryOf = (run: string, mode: Mode) => runById(run)!.summary[mode]

export const curveOf = (run: string, mode: Mode) => RESULTS.curves.find((c) => c.run === run && c.mode === mode)!

export const cellOf = (repo: string, run: string, mode: Mode) =>
  RESULTS.finals.find((f) => f.repo === repo && f.run === run && f.mode === mode)!

/** leaderboard order: fully solved in code-and-proof, spec % as tiebreaker */
export const rankedRuns = () =>
  [...RESULTS.runs].sort(
    (a, b) =>
      b.summary.codeproof.solved - a.summary.codeproof.solved ||
      b.summary.codeproof.specPass - a.summary.codeproof.specPass,
  )
