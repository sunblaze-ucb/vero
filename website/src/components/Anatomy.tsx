import { useState } from 'react'
import { ArrowUpRight } from '@phosphor-icons/react'
import Section from './ui/Section'
import CodePane, { type Region } from './ui/CodePane'
import { GITHUB_URL } from '../lib/site'

type FileView = { desc: string; code: string; regions: Region[]; link?: { href: string; label: string } }

type Entry = {
  path: string
  depth: number
  dir?: boolean
  dim?: boolean
  mark?: 'frozen' | 'agent'
  note?: string
  view?: FileView
}

const TREE: Entry[] = [
  { path: 'BankLedger/', depth: 0, dir: true },
  { path: 'Impl/', depth: 1, dir: true },
  {
    path: 'Account.lean',
    depth: 2,
    mark: 'agent',
    note: '4 code slots',
    view: {
      desc: 'Types and API signatures are frozen. Each API body is a marked slot: it holds the reference implementation in proof mode and becomes sorry in codeproof mode.',
      code: `abbrev AccountId := Nat
abbrev Balance := Nat
structure Account where
  id : AccountId
  balance : Balance
abbrev Ledger := List Account

abbrev CreateAccountSig := AccountId → Ledger → Ledger

def Bank.createAccount : CreateAccountSig :=
-- !benchmark @start code def=createAccount
  fun id ledger =>
    if ledger.any (fun a => a.id == id) then ledger
    else ⟨id, 0⟩ :: ledger
-- !benchmark @end code def=createAccount`,
      regions: [
        { from: 1, to: 8, kind: 'frozen', label: 'frozen' },
        { from: 11, to: 15, kind: 'agent', label: 'code slot' },
      ],
    },
  },
  { path: '…3 more modules', depth: 2, dim: true },
  {
    path: 'Harness.lean',
    depth: 1,
    mark: 'frozen',
    note: 'the interface',
    view: {
      desc: 'RepoImpl collects one field per API; canonical wires in the reference code in proof mode, the agent’s own code in codeproof mode. Every proof obligation is stated against canonical, so grading always goes through this interface.',
      code: `structure RepoImpl where
  createAccount : CreateAccountSig
  accountExists : AccountExistsSig
  getBalance    : GetBalanceSig

def canonical : RepoImpl :=
  { createAccount := Bank.createAccount,
    accountExists := Bank.accountExists,
    getBalance    := Bank.getBalance }`,
      regions: [{ from: 1, to: 9, kind: 'frozen', label: 'frozen' }],
    },
  },
  { path: 'Spec/', depth: 1, dir: true },
  {
    path: 'Account.lean',
    depth: 2,
    mark: 'frozen',
    note: '4 specs',
    view: {
      desc: 'Every spec is a predicate over an arbitrary RepoImpl, not a fixed implementation. This one parameterization drives both modes and the audit mechanism.',
      code: `-- creating a new account gives it zero balance
def spec_create_zero_balance (impl : RepoImpl) : Prop :=
  ∀ id ledger, impl.accountExists id ledger = false →
    impl.getBalance id (impl.createAccount id ledger) = some 0

-- after creating an account, it exists in the ledger
def spec_create_exists (impl : RepoImpl) : Prop :=
  ∀ id ledger,
    impl.accountExists id (impl.createAccount id ledger) = true`,
      regions: [{ from: 1, to: 9, kind: 'frozen', label: 'frozen' }],
    },
  },
  { path: '…3 more modules', depth: 2, dim: true },
  { path: 'Proof/', depth: 1, dir: true },
  {
    path: 'Account.lean',
    depth: 2,
    mark: 'agent',
    note: '8 proof slots',
    view: {
      desc: 'This file is generated fresh for each mode. In proof mode every spec gets a proof slot, axiom-clean, plus a disprove slot the agent can use to file an audit.',
      code: `-- prove the spec, or file an audit
theorem prove_create_zero_balance :
    spec_create_zero_balance canonical := by
  sorry

theorem disprove_create_zero_balance :
    ¬ spec_create_zero_balance canonical := by
  sorry`,
      regions: [
        { from: 2, to: 4, kind: 'agent', label: 'proof slot' },
        { from: 6, to: 8, kind: 'attn', label: 'audit slot' },
      ],
    },
  },
  {
    path: 'Test.lean',
    depth: 1,
    mark: 'frozen',
    note: '15 #guard',
    view: {
      desc: 'Conformance tests run against the reference implementation at curation time, so some bugs in the benchmark itself surface before any agent sees it.',
      code: `open Bank
#guard accountExists 1 (createAccount 1 []) = true
#guard getBalance 1 (createAccount 1 []) = some 0
#guard accountExists 1 (closeAccount 1 (createAccount 1 [])) = false`,
      regions: [{ from: 1, to: 4, kind: 'frozen', label: 'frozen' }],
    },
  },
  { path: 'lakefile.toml', depth: 1, dim: true },
  { path: 'manifest.json', depth: 1, dim: true },
  {
    path: 'INSTRUCTION.md',
    depth: 1,
    mark: 'frozen',
    note: 'the task',
    view: {
      desc: 'What the agent is handed: the rules of the run — benchmark scale, project layout, the marker grammar, oracle commands, and the exact done condition. The block below is a condensed summary; the real instruction is a longer per-mode template rendered into each sandbox.',
      code: `# Task  (summary — full template is longer)
Fill every \`!benchmark\` slot in this project.

- Mode: codeproof (write impl + proofs)
- Edit only slot interiors; frozen files are restored at grading
- Every spec must be proved axiom-clean; leave no sorry`,
      regions: [{ from: 1, to: 6, kind: 'frozen', label: 'given to the agent' }],
      link: { href: `${GITHUB_URL}/tree/main/templates/instruction`, label: 'templates/instruction/' },
    },
  },
]

const MARK_COLOR: Record<NonNullable<Entry['mark']>, string> = {
  frozen: 'var(--color-dafny)',
  agent: 'var(--color-accent)',
}

export default function Anatomy() {
  const clickable = TREE.filter((e) => e.view)
  const [active, setActive] = useState(0)
  const current = clickable[active]

  return (
    <Section
      id="task"
      title="Inside a benchmark instance"
      intro={
        <p>
          Not a prompt, a repository: every instance is a self-contained multi-module Lean 4 project. Browse the
          BankLedger exemplar:
        </p>
      }
    >
      <div className="grid grid-cols-1 gap-6 lg:grid-cols-[minmax(0,2fr)_minmax(0,3fr)]">
        {/* file tree */}
        <div className="self-start rounded-pane border border-line bg-paper-dim py-2" role="group" aria-label="Instance files">
          {TREE.map((e) => {
            const isActive = e.view && clickable[active] === e
            const row = (
              <>
                <span style={{ paddingLeft: `${e.depth * 18}px` }} />
                {e.mark && (
                  <span
                    aria-hidden="true"
                    className="mr-2 inline-block h-2 w-2 shrink-0 rounded-[2px]"
                    style={{ backgroundColor: MARK_COLOR[e.mark] }}
                  />
                )}
                <span className={e.dir ? 'font-medium text-muted' : e.dim ? 'text-faint' : 'text-ink'}>{e.path}</span>
                {e.note && <span className="ml-auto pl-3 font-mono text-[10.5px] text-muted">{e.note}</span>}
              </>
            )
            return e.view ? (
              <button
                key={e.depth + e.path}
                aria-pressed={isActive}
                onClick={() => setActive(clickable.indexOf(e))}
                className={`flex w-full items-center px-4 py-[7px] text-left font-mono text-[12.5px] transition-colors ${
                  isActive ? 'bg-paper shadow-[inset_2px_0_0_var(--color-accent)]' : 'hover:bg-paper/60'
                }`}
              >
                {row}
              </button>
            ) : (
              <div key={e.depth + e.path} className="flex items-center px-4 py-[7px] font-mono text-[12.5px]">
                {row}
              </div>
            )
          })}
          <p className="border-t border-line px-4 pb-1.5 pt-2.5 text-[11.5px] leading-snug text-muted">
            <span className="mr-1.5 inline-block h-2 w-2 rounded-[2px] bg-dafny align-middle" aria-hidden="true" />
            frozen{'  '}
            <span className="ml-3 mr-1.5 inline-block h-2 w-2 rounded-[2px] bg-accent align-middle" aria-hidden="true" />
            has agent slots
          </p>
        </div>

        {/* selected file */}
        <div>
          <CodePane title={`BankLedger/${treePath(current)}`} code={current.view!.code} regions={current.view!.regions} />
          <p className="mt-3 max-w-[64ch] text-[13.5px] leading-relaxed text-muted">{current.view!.desc}</p>
          {current.view!.link && (
            <a
              href={current.view!.link.href}
              target="_blank"
              rel="noreferrer"
              className="mt-2 inline-flex items-center gap-1 font-mono text-[12.5px] text-accent transition-colors hover:text-ink"
            >
              {current.view!.link.label}
              <ArrowUpRight size={12} aria-hidden="true" />
            </a>
          )}
        </div>
      </div>
    </Section>
  )
}

/** reconstruct the display path of a clickable entry from its tree position */
function treePath(entry: Entry): string {
  const idx = TREE.indexOf(entry)
  if (entry.depth === 1) return entry.path
  for (let i = idx - 1; i >= 0; i--) {
    if (TREE[i].dir && TREE[i].depth === entry.depth - 1) return `${TREE[i].path}${entry.path}`
  }
  return entry.path
}
