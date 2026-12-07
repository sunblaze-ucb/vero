import type { ReactNode } from 'react'
import { ArrowDown, ArrowRight } from '@phosphor-icons/react'
import Section from './ui/Section'
import { SHEEN, SHEEN_DARK } from '../lib/glass'

/* Chip semantics across the diagram: blue = frozen/given, solid green = the
   agent fills it, rose = sorry placeholder, amber = audit route. Notation
   follows the paper: A = {a_1..a_m} API signatures, S = {S_1..S_n} specs. */

function M({ children }: { children: ReactNode }) {
  return <span className="italic [font-family:Georgia,'Times_New_Roman',serif]">{children}</span>
}

function FrozenChip({ children }: { children: ReactNode }) {
  return (
    <span className="w-fit rounded-ctl border border-[rgb(49_108_165/0.35)] bg-paper px-2.5 py-1 text-[12px] font-medium text-dafny">
      {children}
    </span>
  )
}

function AgentChip({ children }: { children: ReactNode }) {
  return <span className="rounded-ctl bg-accent px-2.5 py-1 text-[12px] font-medium text-white">{children}</span>
}

function SorryChip() {
  return (
    <span className="rounded-ctl border border-[rgb(180_66_94/0.35)] bg-paper px-2.5 py-1 font-mono text-[12px] text-rose">
      sorry
    </span>
  )
}

function RowLabel({ children }: { children: ReactNode }) {
  return <p className="border-t border-line px-5 pt-3 text-[11.5px] font-medium text-muted">{children}</p>
}

function MobileArrow() {
  return (
    <div className="flex justify-center py-1 lg:hidden" aria-hidden="true">
      <ArrowDown size={18} className="text-line-strong" />
    </div>
  )
}

function DesktopArrow({ className = '' }: { className?: string }) {
  return (
    <div className={`hidden lg:flex lg:items-center ${className}`} aria-hidden="true">
      <ArrowRight size={18} className="mx-auto text-line-strong" />
    </div>
  )
}

export default function Modes() {
  return (
    <Section
      id="modes"
      title="One scaffold, two modes"
      intro={
        <p>
          Every spec is a predicate over an arbitrary implementation of the interface, so the same instance drives
          both modes. The only difference: who supplies the{' '}
          <code className="font-mono text-[14px] text-ink">canonical</code> implementation the proofs are about.
        </p>
      }
    >
      <div className="grid grid-cols-1 gap-2 lg:grid-cols-[minmax(0,16fr)_30px_minmax(0,27fr)_30px_minmax(0,16fr)]">
        {/* the frozen instance */}
        <div className={`flex flex-col rounded-tile bg-tint-blue p-6 ${SHEEN}`}>
          <h3 className="text-[15.5px] font-semibold tracking-tight text-ink">Curated instance</h3>
          <p className="mt-1 text-[12.5px] text-muted">frozen, identical in both modes</p>
          <div className="mt-5 flex grow flex-col justify-center gap-2.5">
            <FrozenChip>data types + helpers</FrozenChip>
            <FrozenChip>
              APIs&nbsp;&nbsp;
              <M>
                A = {'{'}a<sub>1</sub>, …, a<sub>m</sub>
                {'}'}
              </M>
            </FrozenChip>
            <FrozenChip>
              interface <span className="font-mono">RepoImpl</span>
            </FrozenChip>
            <FrozenChip>
              specs&nbsp;&nbsp;
              <M>
                S = {'{'}S<sub>1</sub>, …, S<sub>n</sub>
                {'}'}
              </M>
            </FrozenChip>
          </div>
          <p className="mt-4 text-[12px] leading-snug text-muted">
            Each{' '}
            <M>
              S<sub>i</sub>
            </M>{' '}
            is a predicate <span className="font-mono">RepoImpl → Prop</span>. The agent edits only the marked slots.
          </p>
        </div>

        <MobileArrow />
        <DesktopArrow />

        {/* the two modes, side by side */}
        <div className="flex flex-col overflow-hidden rounded-tile border border-line bg-paper">
          <div className="grid grid-cols-2 divide-x divide-line">
            <div className="bg-tint-green px-5 py-3.5">
              <h3 className="font-mono text-[15px] font-semibold leading-none text-ink">codeproof</h3>
              <p className="mt-1.5 text-[11.5px] leading-snug text-accent">primary mode</p>
            </div>
            <div className="px-5 py-3.5">
              <h3 className="font-mono text-[15px] font-semibold leading-none text-ink">proof</h3>
              <p className="mt-1.5 text-[11.5px] leading-snug text-muted">proofs in isolation</p>
            </div>
          </div>

          <RowLabel>implementations</RowLabel>
          <div className="grid grow grid-cols-2 divide-x divide-line">
            <div className="flex flex-wrap content-start items-center gap-2 px-5 pb-4 pt-2">
              <SorryChip />
              <ArrowRight size={12} className="shrink-0 text-faint" aria-hidden="true" />
              <AgentChip>
                agent writes every&nbsp;
                <M>
                  a<sub>i</sub> ∈ A
                </M>
              </AgentChip>
            </div>
            <div className="flex flex-wrap content-start items-center gap-2 px-5 pb-4 pt-2">
              <FrozenChip>
                <span className="font-mono">canonical</span>&nbsp;:= reference, given
              </FrozenChip>
            </div>
          </div>

          <RowLabel>proofs, one per spec · identical in both modes</RowLabel>
          <div className="flex grow flex-wrap content-start items-center gap-2 px-5 pb-4 pt-2">
            <SorryChip />
            <ArrowRight size={12} className="shrink-0 text-faint" aria-hidden="true" />
            <AgentChip>
              agent proves&nbsp;
              <M>
                S<sub>i</sub>
              </M>
              (<span className="font-mono">canonical</span>)&nbsp;for every&nbsp;
              <M>
                S<sub>i</sub> ∈ S
              </M>
            </AgentChip>
          </div>

          <RowLabel>audit routes</RowLabel>
          <div className="grid grow grid-cols-2 divide-x divide-line">
            <div className="px-5 pb-4 pt-2">
              <p className="font-mono text-[11.5px] leading-relaxed text-amber">
                unsat: <M>¬∃ impl, S<sub>i</sub>(impl)</M>,
                <br />
                or jointly over <M>S′ ⊆ S</M>
              </p>
            </div>
            <div className="px-5 pb-4 pt-2">
              <p className="font-mono text-[11.5px] leading-relaxed text-amber">
                disprove: <M>¬S<sub>i</sub>(canonical)</M>
              </p>
            </div>
          </div>
        </div>

        <MobileArrow />
        <DesktopArrow />

        {/* the grade, dark tile */}
        <div className={`flex flex-col rounded-tile bg-ink p-6 ${SHEEN_DARK}`}>
          <h3 className="text-[15.5px] font-semibold tracking-tight text-white">Anti-cheat grade</h3>
          <p className="mt-1 text-[12.5px] text-white/60">same grader for both modes</p>
          <ul className="mt-5 flex grow flex-col justify-center gap-2 text-[12.5px] text-white/85">
            <li>rebuild a clean project from source</li>
            <li>splice in only the slot bodies</li>
            <li>
              <code className="font-mono text-[12px]">lake build</code> + axiom allowlist
            </li>
            <li>screen trivializing typeclass instances</li>
          </ul>
          <p className="mt-4 border-t border-white/15 pt-3 text-[12.5px] leading-snug text-[#5fd3ab]">
            fully solved ⇔{' '}
            <M>
              S<sub>i</sub>
            </M>
            (<span className="font-mono">canonical</span>) proved for every{' '}
            <M>
              S<sub>i</sub> ∈ S
            </M>
          </p>
        </div>
      </div>

      {/* legend: semantic colors used above */}
      <div className="mt-6 flex flex-wrap items-center justify-center gap-x-7 gap-y-2 text-[12.5px] text-muted">
        <span className="flex items-center gap-2">
          <span className="h-2.5 w-2.5 rounded-[3px] border border-[rgb(49_108_165/0.5)] bg-paper" aria-hidden="true" />
          frozen or given
        </span>
        <span className="flex items-center gap-2">
          <span className="h-2.5 w-2.5 rounded-[3px] bg-accent" aria-hidden="true" />
          the agent fills
        </span>
        <span className="flex items-center gap-2">
          <span className="h-2.5 w-2.5 rounded-[3px] bg-amber" aria-hidden="true" />
          audit route, formal negative evidence
        </span>
      </div>
    </Section>
  )
}
