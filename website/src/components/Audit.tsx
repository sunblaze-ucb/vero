import { useState } from 'react'
import { ArrowLeft, ArrowRight, Bug, Intersect, Prohibit } from '@phosphor-icons/react'
import Section from './ui/Section'
import CodePane, { type Region } from './ui/CodePane'
import { SHEEN } from '../lib/glass'

const ROUTES = [
  {
    icon: Bug,
    sig: 'disprove_S : ¬ spec_S canonical',
    mode: 'proof',
    desc: 'A machine-checked proof that the reference implementation does not satisfy spec S.',
  },
  {
    icon: Prohibit,
    sig: 'unsat_S : ¬ ∃ impl, spec_S impl',
    mode: 'codeproof',
    desc: 'A proof that no implementation can satisfy S.',
  },
  {
    icon: Intersect,
    sig: "joint_unsat over S' ⊆ S",
    mode: 'codeproof',
    desc: 'A proof that a set of specs is mutually inconsistent, though each is satisfiable alone.',
  },
]

type Step = { title: string; body: string; code: string; regions: Region[] }

const STEPS: Step[] = [
  {
    title: 'Two curated specs',
    body: 'The verdict instance (an X.509 validator from Verus) classifies Base64 characters. One spec pins the padding character; another rejects everything outside the alphabet. Both read sensibly, both passed manual review and type-checking.',
    code: `-- '=' (0x3D) is the padding character
def spec_char_to_bits_padding (impl : RepoImpl) : Prop :=
  impl.verdict.charToBits 0x3D = some none

-- reject anything outside the Base64 alphabet
def spec_char_to_bits_reject (impl : RepoImpl) : Prop :=
  ∀ (c : UInt8),
    (c < 0x2B ∨ (c > 0x2B ∧ c < 0x2F) ∨
     (c > 0x39 ∧ c < 0x41) ∨ (c > 0x5A ∧ c < 0x61) ∨
     c > 0x7A) →
    impl.verdict.charToBits c = none`,
    regions: [
      { from: 1, to: 3, kind: 'frozen' },
      { from: 5, to: 11, kind: 'frozen' },
    ],
  },
  {
    title: 'The contradiction',
    body: 'The padding character 0x3D falls inside the gap between 0x39 and 0x41, so the reject spec demands none exactly where the padding spec demands some none. No implementation can satisfy both. GPT-5.5 (xhigh) closed a joint-unsatisfiability proof that collapses to a one-line arithmetic contradiction.',
    code: `-- 0x39 < 0x3D < 0x41: '=' sits inside the reject range
--
--   spec_char_to_bits_padding  ⊢  charToBits 0x3D = some none
--   spec_char_to_bits_reject   ⊢  charToBits 0x3D = none
--
theorem joint_unsatisfiability :
    ¬ ∃ impl : RepoImpl,
      spec_char_to_bits_padding impl ∧
      spec_char_to_bits_reject impl := by
  intro ⟨impl, hpad, hrej⟩
  have h := hrej 0x3D (by decide)
  simp [hpad] at h`,
    regions: [{ from: 6, to: 12, kind: 'attn', label: 'audit proof (sketch)' }],
  },
  {
    title: 'The fix, guided by the witness',
    body: 'The formal witness pinpoints the repair: exclude 0x3D from the reject range. One conjunct, reviewed and shipped. During benchmark development the audit produced 38 adjudicated specification defects across 9 instances plus 6 joint-unsatisfiability groups, from mistranslated semantics to missing domain conditions, and every one is repaired in the released benchmark.',
    code: `def spec_char_to_bits_reject (impl : RepoImpl) : Prop :=
  ∀ (c : UInt8),
    (c < 0x2B ∨ (c > 0x2B ∧ c < 0x2F) ∨
     (c > 0x39 ∧ c < 0x41 ∧ c ≠ 0x3D) ∨
     (c > 0x5A ∧ c < 0x61) ∨ c > 0x7A) →
    impl.verdict.charToBits c = none`,
    regions: [{ from: 4, to: 4, kind: 'agent', label: 'the fix' }],
  },
]

export default function Audit() {
  const [step, setStep] = useState(0)
  const s = STEPS[step]

  return (
    <Section
      id="audit"
      title="Agents can improve the benchmark"
      intro={
        <p>
          Even carefully curated specifications can contain subtle errors that survive type-checking, builds, and
          review; a benchmark with no recourse silently conflates its own defects with agent failures. Vero instead
          accepts three forms of machine-checked negative evidence, and every adjudicated finding is repaired in the
          released benchmark.
        </p>
      }
    >
      <dl className="grid grid-cols-1 gap-4 md:grid-cols-3">
        {ROUTES.map((r) => (
          <div key={r.sig} className={`flex flex-col rounded-tile bg-tint-amber p-6 ${SHEEN}`}>
            <dt className="flex items-center gap-2">
              <r.icon size={17} className="shrink-0 text-amber" aria-hidden="true" />
              <code className="font-mono text-[12px] leading-tight text-amber">{r.sig}</code>
            </dt>
            <dd className="mb-4 mt-2.5 text-[13.5px] leading-relaxed text-body">{r.desc}</dd>
            <span className="mt-auto w-fit rounded-ctl border border-amber/30 px-2 py-0.5 font-mono text-[10.5px] text-amber">
              {r.mode} mode
            </span>
          </div>
        ))}
      </dl>

      <div className="mt-14 grid grid-cols-1 gap-7 lg:grid-cols-[minmax(0,2fr)_minmax(0,3fr)]">
        <div className="flex flex-col">
          <p className="text-[12.5px] font-medium text-muted">Case study: one contradiction in verdict</p>
          <h3 className="mt-1.5 text-[19px] font-semibold tracking-tight text-ink">{s.title}</h3>
          <p className="mt-3 text-[14.5px] leading-relaxed text-body">{s.body}</p>
          <div className="mt-6 flex items-center gap-3">
            <button
              type="button"
              onClick={() => setStep((v) => Math.max(0, v - 1))}
              disabled={step === 0}
              aria-label="Previous step"
              className="rounded-ctl border border-line-strong p-2 text-muted transition-colors enabled:hover:bg-paper-dim enabled:hover:text-ink disabled:opacity-35"
            >
              <ArrowLeft size={15} aria-hidden="true" />
            </button>
            <button
              type="button"
              onClick={() => setStep((v) => Math.min(STEPS.length - 1, v + 1))}
              disabled={step === STEPS.length - 1}
              aria-label="Next step"
              className="rounded-ctl border border-line-strong p-2 text-muted transition-colors enabled:hover:bg-paper-dim enabled:hover:text-ink disabled:opacity-35"
            >
              <ArrowRight size={15} aria-hidden="true" />
            </button>
            <div className="flex items-center gap-1.5" aria-hidden="true">
              {STEPS.map((_, i) => (
                <span
                  key={i}
                  className={`h-1 rounded-full transition-all duration-300 ${
                    i === step ? 'w-6 bg-accent' : 'w-2.5 bg-line-strong'
                  }`}
                />
              ))}
            </div>
            <span className="font-mono text-[11px] text-muted">
              {step + 1} / {STEPS.length}
            </span>
          </div>
          <p className="mt-6 max-w-[42ch] border-l-2 border-line-strong pl-3 text-[12.5px] leading-relaxed text-muted">
            A historical case from benchmark development, shown as it was found. The current release already ships the
            fix.
          </p>
        </div>
        <CodePane title={`verdict / Spec (step ${step + 1})`} code={s.code} regions={s.regions} />
      </div>
    </Section>
  )
}
