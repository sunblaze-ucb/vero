import { ArrowsClockwise, Export, FolderSimplePlus, PencilSimpleLine, SealCheck } from '@phosphor-icons/react'
import Reveal from './ui/Reveal'
import CountUp from './ui/CountUp'
import { Glass, GlassChip, Kicker } from './ui/Glass'
import { LANG_ORDER, langCounts, INSTANCES } from '../data/instances'
import { SHEEN, SHEEN_DARK } from '../lib/glass'

const LANG_HEX: Record<string, string> = {
  Dafny: 'var(--color-dafny)',
  Verus: 'var(--color-verus)',
  Coq: 'var(--color-coq)',
  Python: 'var(--color-python)',
}

const STAGES = [
  { icon: FolderSimplePlus, label: 'render' },
  { icon: PencilSimpleLine, label: 'edit' },
  { icon: Export, label: 'extract' },
  { icon: ArrowsClockwise, label: 'rebuild' },
  { icon: SealCheck, label: 'grade' },
]

const SAMPLE_IDS = ['flocq', 'verified_ironkv', 'deposit_sc', 'arithmetic', 'sortedcontainers', 'ipaddress']

export default function Bento() {
  const counts = langCounts()
  const totalApis = INSTANCES.reduce((n, i) => n + i.apis, 0)
  const totalSpecs = INSTANCES.reduce((n, i) => n + i.specs, 0)

  return (
    <section className="mx-auto w-full max-w-[1120px] px-5 pb-16 sm:px-8 md:pb-20">
      <Reveal>
        <div className="grid grid-cols-1 gap-4 sm:grid-cols-2 lg:grid-cols-6 lg:grid-rows-[minmax(0,auto)_minmax(0,auto)_minmax(0,auto)]">
          {/* 1 · the corpus: large anchor tile (4 x 2) */}
          <div className={`flex flex-col rounded-tile bg-tint-blue p-6 ${SHEEN} sm:col-span-2 lg:col-span-4 lg:row-span-2`}>
            <Kicker>The corpus</Kicker>
            <h3 className="mt-1.5 text-[24px] font-semibold leading-tight tracking-tight text-ink md:text-[27px]">
              Real codebases, translated to Lean 4 under human review
            </h3>
            <p className="mt-2 max-w-[54ch] text-[14px] leading-relaxed text-body">
              From floating-point arithmetic to a distributed key-value store. Every instance is a novel Lean 4
              formalization, so no Lean 4 ground-truth proof exists online.
            </p>
            <div className="mb-3 mt-3 grid grid-cols-2 gap-2 md:grid-cols-3">
              {SAMPLE_IDS.map((id) => {
                const inst = INSTANCES.find((i) => i.id === id)!
                return (
                  <Glass key={id} className="p-3">
                    <p className="flex min-w-0 items-center gap-1.5">
                      <span
                        className="h-2 w-2 shrink-0 rounded-[2px]"
                        style={{ backgroundColor: LANG_HEX[inst.lang] }}
                        aria-hidden="true"
                      />
                      <span className="truncate font-mono text-[12.5px] font-medium text-ink">{inst.id}</span>
                    </p>
                    <p className="mt-1 truncate text-[11.5px] leading-snug text-muted">{inst.domain}</p>
                    <p className="mt-1.5 font-mono text-[10.5px] text-faint">
                      {inst.apis} APIs · {inst.specs} specs
                    </p>
                  </Glass>
                )
              })}
            </div>
            <Glass className="mt-auto p-4">
              <div className="grid grid-cols-3 gap-2 md:gap-3">
                <div>
                  <p className="font-mono text-[22px] font-medium leading-[1.15] text-accent md:text-[28px]">
                    <CountUp value={String(INSTANCES.length)} />
                  </p>
                  <p className="text-[12.5px] text-muted">instances</p>
                </div>
                <div>
                  <p className="font-mono text-[22px] font-medium leading-[1.15] text-ink md:text-[28px]">{totalApis}</p>
                  <p className="text-[12.5px] text-muted">APIs</p>
                </div>
                <div>
                  <p className="font-mono text-[22px] font-medium leading-[1.15] text-ink md:text-[28px]">
                    {totalSpecs.toLocaleString('en-US')}
                  </p>
                  <p className="text-[12.5px] text-muted">specs</p>
                </div>
              </div>
              <div
                className="mt-3.5 flex h-3 gap-[2px] overflow-hidden rounded-[4px]"
                role="img"
                aria-label="Instances by source language"
              >
                {LANG_ORDER.map((lang) => (
                  <div
                    key={lang}
                    style={{ width: `${(counts[lang] / INSTANCES.length) * 100}%`, backgroundColor: LANG_HEX[lang] }}
                    title={`${lang}: ${counts[lang]}`}
                  />
                ))}
              </div>
              <div className="mt-2.5 flex flex-wrap gap-x-5 gap-y-1">
                {LANG_ORDER.map((lang) => (
                  <span key={lang} className="flex items-center gap-1.5 text-[12.5px] text-muted">
                    <span className="h-2 w-2 rounded-[2px]" style={{ backgroundColor: LANG_HEX[lang] }} aria-hidden="true" />
                    {lang}
                  </span>
                ))}
              </div>
            </Glass>
          </div>

          {/* 2 · two modes: tall tile (2 x 2) */}
          <div className={`flex flex-col rounded-tile bg-tint-green p-6 ${SHEEN} sm:col-span-2 lg:col-span-2 lg:row-span-2`}>
            <Kicker>Two modes</Kicker>
            <h3 className="mt-1.5 text-[19px] font-semibold leading-snug tracking-tight text-ink">
              Write the code, or just the proofs
            </h3>
            <p className="mt-2 text-[13px] leading-snug text-body">Same specs, same grader.</p>
            <div className="mt-4 flex flex-1 flex-col justify-center gap-2.5">
              <Glass className="flex flex-1 flex-col justify-center p-4">
                <p className="flex items-baseline gap-2">
                  <span className="font-mono text-[13.5px] font-semibold text-accent">codeproof</span>
                  <span className="text-[11px] text-muted">primary</span>
                </p>
                <p className="mt-1.5 text-[12.5px] leading-snug text-body">
                  writes every implementation and proves every spec
                </p>
                <p className="mt-2 font-mono text-[11px] text-muted">sorry → impl + proof</p>
              </Glass>
              <Glass className="flex flex-1 flex-col justify-center p-4">
                <p className="font-mono text-[13.5px] font-semibold text-ink">proof</p>
                <p className="mt-1.5 text-[12.5px] leading-snug text-body">
                  proves the specs against a given reference implementation
                </p>
                <p className="mt-2 font-mono text-[11px] text-muted">canonical given → proof</p>
              </Glass>
            </div>
          </div>

          {/* 3 · anti-cheat: dark tile (2 x 1) */}
          <div className={`flex flex-col rounded-tile bg-ink p-6 ${SHEEN_DARK} sm:col-span-2 lg:col-span-2`}>
            <Kicker light>Anti-cheat</Kicker>
            <h3 className="mt-1.5 text-[19px] font-semibold leading-snug tracking-tight text-white">
              Grading never trusts the agent
            </h3>
            <div className="mt-auto">
              <div className="rounded-pane border border-white/15 bg-white/10 px-3 py-3 backdrop-blur-sm">
                <div className="flex items-start justify-between gap-1">
                  {STAGES.map((s) => (
                    <span key={s.label} className="flex min-w-0 flex-col items-center gap-1">
                      <s.icon size={17} className="text-[#5fd3ab]" aria-hidden="true" />
                      <span className="whitespace-nowrap font-mono text-[9px] text-white/55">{s.label}</span>
                    </span>
                  ))}
                </div>
              </div>
              <p className="mt-2.5 text-[12.5px] leading-snug text-white/70">
                submissions are spliced into a fresh rebuild and checked against an axiom allowlist
              </p>
            </div>
          </div>

          {/* 4 · audit: small tile (2 x 1) */}
          <div className={`flex flex-col rounded-tile bg-tint-amber p-6 ${SHEEN} sm:col-span-2 lg:col-span-2`}>
            <Kicker>Audit mechanism</Kicker>
            <h3 className="mt-1.5 text-[19px] font-semibold leading-snug tracking-tight text-ink">
              Agents can improve the benchmark
            </h3>
            <div className="mt-auto">
              <div className="flex flex-wrap gap-1.5">
                <GlassChip>disprove_S</GlassChip>
                <GlassChip>unsat_S</GlassChip>
                <GlassChip>joint_unsat</GlassChip>
              </div>
              <p className="mt-2.5 text-[13px] leading-snug text-body">
                machine-checked findings feed back into the suite
              </p>
            </div>
          </div>

          {/* 5 · the metric: small tile (2 x 1) */}
          <div className={`flex flex-col rounded-tile bg-tint-violet p-6 ${SHEEN} sm:col-span-2 lg:col-span-2`}>
            <Kicker>The metric</Kicker>
            <h3 className="mt-1.5 text-[19px] font-semibold leading-snug tracking-tight text-ink">Full solve or nothing</h3>
            <div className="mt-auto">
              <div
                className="flex gap-1.5"
                role="img"
                aria-label="Nine closed specs and one open spec: the instance still counts as unsolved"
              >
                {Array.from({ length: 10 }, (_, i) => (
                  <span key={i} className={`h-2.5 w-2.5 rounded-[3px] ${i === 7 ? 'bg-rose' : 'bg-accent/75'}`} />
                ))}
              </div>
              <p className="mt-2.5 text-[13px] leading-snug text-body">
                one open spec and the instance is unsolved; partial coverage is inflated by easy specifications
              </p>
            </div>
          </div>
        </div>
      </Reveal>
    </section>
  )
}
