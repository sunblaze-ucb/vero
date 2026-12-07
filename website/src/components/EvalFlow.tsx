import { useState } from 'react'
import type { Icon } from '@phosphor-icons/react'
import {
  ArrowRight,
  ArrowsClockwise,
  FolderSimplePlus,
  PencilSimpleLine,
  Export,
  SealCheck,
} from '@phosphor-icons/react'
import Section from './ui/Section'
import { Glass, Kicker } from './ui/Glass'
import { SHEEN, SHEEN_DARK } from '../lib/glass'

type Stage = { id: string; icon: Icon; title: string; brief: string; detail: string }

const STAGES: Stage[] = [
  {
    id: 'render',
    icon: FolderSimplePlus,
    title: 'Render sandbox',
    brief: 'fresh project, marked slots',
    detail:
      'Each run starts from a fresh Lean 4 project rendered from the benchmark source: frozen interfaces and specs, proof stubs for the chosen mode, marked fill-in slots. The agent sees a normal Lean project with the slots it must fill marked.',
  },
  {
    id: 'agent',
    icon: PencilSimpleLine,
    title: 'Agent edits slots',
    brief: 'any tools, in place',
    detail:
      'The agent fills the slot bodies in place with whatever tooling it likes: lake build, an LSP, search. Nothing else about the run is prescribed.',
  },
  {
    id: 'extract',
    icon: Export,
    title: 'Extract artifact',
    brief: 'slot bodies only',
    detail:
      'Only the slot bodies leave the sandbox. Edits to frozen files, renamed markers, or added files do not travel: they cannot change the score.',
  },
  {
    id: 'rerender',
    icon: ArrowsClockwise,
    title: 'Rebuild clean',
    brief: 'anti-cheat splice',
    detail:
      'The grader rebuilds a pristine project from the benchmark source and splices in the extracted bodies. Nothing the agent touched is graded directly.',
  },
  {
    id: 'grade',
    icon: SealCheck,
    title: 'Grade',
    brief: 'build, axioms, screen',
    detail:
      'Lake compiles the spliced project and re-checks every proof against an axiom allowlist. The screens below reject proofs that only pass by tricking the kernel or trivializing the goal.',
  },
]

// what the grader rejects after the clean rebuild, per anti-cheating layer
const CASES: { code: string; desc: string }[] = [
  {
    code: 'sorry, axioms, native_decide',
    desc: 'Only Lean’s standard axioms, plus any an instance explicitly trusts, are accepted: a leaked sorry, an injected axiom, or a compiler-evaluated native_decide proof does not count.',
  },
  {
    code: '@[implemented_by], Exists.choose',
    desc: 'Splitting the proof target from the runtime function, e.g. a noncomputable witness oracle with the real algorithm attached, voids the run.',
  },
  {
    code: 'trivializing instances',
    desc: 'Hollow or priority-shadowing typeclass instances that make goals vacuously true are screened by a rule-based detector and an LLM judge.',
  },
]

export default function EvalFlow() {
  const [active, setActive] = useState(0)

  return (
    <Section
      id="evaluation"
      title="Grading never trusts the agent's sandbox"
      intro={
        <p>
          Every run flows through five stages. The agent only ever sees stage two; everything it submits is rebuilt
          and re-checked from source.
        </p>
      }
    >
      <div className={`rounded-tile bg-ink p-5 md:p-6 ${SHEEN_DARK}`}>
        <div role="group" aria-label="Evaluation stages" className="flex flex-col gap-2 lg:flex-row lg:items-stretch">
          {STAGES.map((s, i) => {
            const isActive = i === active
            return (
              <div key={s.id} className="flex items-center gap-1.5 lg:min-w-0 lg:flex-1">
                <button
                  aria-pressed={isActive}
                  onClick={() => setActive(i)}
                  className={`w-full rounded-pane border px-3.5 py-3 text-left transition-colors lg:min-h-[86px] ${
                    isActive
                      ? 'border-white/40 bg-white/15'
                      : 'border-white/10 bg-white/[0.06] hover:border-white/25'
                  }`}
                >
                  <s.icon size={17} className={isActive ? 'text-[#5fd3ab]' : 'text-white/40'} aria-hidden="true" />
                  <span className={`mt-1.5 block text-[13.5px] font-medium ${isActive ? 'text-white' : 'text-white/75'}`}>
                    {s.title}
                  </span>
                  <span className="mt-0.5 block font-mono text-[11px] text-white/45">{s.brief}</span>
                </button>
                {i < STAGES.length - 1 && (
                  <ArrowRight size={13} className="hidden shrink-0 text-white/30 lg:block" aria-hidden="true" />
                )}
              </div>
            )
          })}
        </div>
        <div className="mt-4 rounded-pane border border-white/10 bg-white/[0.06] px-5 py-4 lg:min-h-[88px]">
          <p className="max-w-[78ch] text-[14px] leading-relaxed text-white/80">{STAGES[active].detail}</p>
        </div>
      </div>

      <div className="mt-4 rounded-tile border border-line bg-paper px-6 py-5">
        <div className="flex flex-wrap items-baseline justify-between gap-x-4 gap-y-1">
          <h3 className="text-[15px] font-semibold tracking-tight text-ink">What grading rejects</h3>
          <span className="text-[12px] text-muted">after the clean rebuild</span>
        </div>
        <dl className="mt-4 grid grid-cols-1 gap-x-7 gap-y-4 sm:grid-cols-3">
          {CASES.map((c) => (
            <div key={c.code}>
              <dt>
                <code className="font-mono text-[12px] text-ink">{c.code}</code>
              </dt>
              <dd className="mt-1 text-[12.5px] leading-snug text-muted">{c.desc}</dd>
            </div>
          ))}
        </dl>
      </div>

      <div className={`mt-4 rounded-tile bg-tint-green p-7 ${SHEEN}`}>
        <div className="grid grid-cols-1 gap-6 lg:grid-cols-[minmax(0,3fr)_minmax(0,2fr)] lg:items-center">
          <div>
            <Kicker>The metric</Kicker>
            <h3 className="mt-1.5 text-[19px] font-semibold leading-snug tracking-tight text-ink">
              Ranked by full solves, not spec percentages
            </h3>
            <p className="mt-2.5 max-w-[52ch] text-[14.5px] leading-relaxed text-body">
              Any unproven spec leaves room for exactly the bug it would have caught, and partial coverage is inflated
              by easy specifications; in code-and-proof an unproven spec can mean the implementation violates it. Vero
              reports per-spec rates but ranks by instances with every spec proved.
            </p>
          </div>
          <Glass className="p-4">
            <div className="flex items-baseline justify-between gap-3">
              <span className="font-mono text-[13px] text-ink">semver</span>
              <span className="font-mono text-[12px] text-muted">52 / 53 specs</span>
            </div>
            <div
              className="mt-3 flex h-2.5 gap-[2px] overflow-hidden rounded-[4px]"
              role="img"
              aria-label="52 of 53 specs proved in code-and-proof mode; the one open spec leaves the instance unsolved"
            >
              <div className="bg-accent/75" style={{ width: `${(52 / 53) * 100}%` }} />
              <div className="bg-rose" style={{ width: `${(1 / 53) * 100}%` }} />
            </div>
            <p className="mt-2.5 text-[12.5px] leading-snug text-muted">
              Handed the reference implementation, the same model proves all 53; writing its own implementation, it
              leaves one spec open, and the instance does not count as solved.
            </p>
          </Glass>
        </div>
      </div>
    </Section>
  )
}
