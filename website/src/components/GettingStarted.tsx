import { ArrowUpRight, PlugsConnected, Terminal, TreeStructure } from '@phosphor-icons/react'
import Section from './ui/Section'
import { SHEEN, SHEEN_DARK } from '../lib/glass'
import { GITHUB_URL } from '../lib/site'

const SHELL = [
  { cmd: 'uv sync && source .venv/bin/activate', note: '# Python 3.10+, uv, and a Lean toolchain (elan pulls v4.29.1)' },
  { cmd: 'cp .env.example .env', note: '# add the API key for your agent' },
  { cmd: 'vero run benchmark=bankledger agent=claude mode=proof', note: '# proof mode on the exemplar' },
  { cmd: 'vero run benchmark=tiny_unsat mode=codeproof', note: '# exercise the audit flow end to end' },
]

const STEPS = [
  {
    icon: Terminal,
    title: 'Run a benchmark',
    body: 'One command renders the sandbox, runs the agent, extracts the artifact, and grades it. The report gives per-spec verdicts and an axiom breakdown.',
    link: { href: `${GITHUB_URL}/blob/main/docs/gen-eval-tutorial.md`, label: 'Gen / eval tutorial' },
  },
  {
    icon: PlugsConnected,
    title: 'Bring your own agent',
    body: 'The agent is a small swappable part of the harness: one method, about fifteen lines, and yours is in. It edits the slots with whatever Lean tooling it likes.',
    link: { href: `${GITHUB_URL}/blob/main/docs/agents.md`, label: 'Agent integration guide' },
  },
  {
    icon: TreeStructure,
    title: 'Extend the suite',
    body: 'New instances go through the same curation pipeline as the originals; adding a source language means writing one new translation stage.',
    link: { href: `${GITHUB_URL}/blob/main/src/vero/curation/README.md`, label: 'Curation pipeline' },
  },
]

export default function GettingStarted() {
  return (
    <Section
      id="getting-started"
      title="Run it in four commands"
      intro={<p>Everything is open source: harness, grader, and the full benchmark suite.</p>}
    >
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-[minmax(0,11fr)_minmax(0,9fr)]">
        <div className={`flex flex-col overflow-hidden rounded-tile bg-ink ${SHEEN_DARK}`}>
          <div className="border-b border-white/10 px-5 py-2.5">
            <span className="font-mono text-xs text-white/45">shell</span>
          </div>
          <pre className="my-auto overflow-x-auto px-6 py-5 text-[13px] leading-[1.9]">
            <code className="font-mono">
              {SHELL.map((l) => (
                <div key={l.cmd}>
                  <span className="text-white/40">{l.note}</span>
                  {'\n'}
                  <span className="select-none text-[#5fd3ab]">$ </span>
                  <span className="text-white/90">{l.cmd}</span>
                  {'\n'}
                </div>
              ))}
            </code>
          </pre>
        </div>
        <div className={`flex flex-col rounded-tile bg-tint-green p-7 ${SHEEN}`}>
          {STEPS.map((s, i) => (
            <div key={s.title} className={i > 0 ? 'mt-5 border-t border-ink/10 pt-5' : ''}>
              <h3 className="flex items-center gap-2 text-[15px] font-medium text-ink">
                <s.icon size={16} className="text-accent" aria-hidden="true" />
                {s.title}
              </h3>
              <p className="mt-1.5 text-[13.5px] leading-relaxed text-body">{s.body}</p>
              <a
                href={s.link.href}
                target="_blank"
                rel="noreferrer"
                className="mt-2 inline-flex items-center gap-1 text-[13px] text-accent transition-colors hover:text-ink"
              >
                {s.link.label}
                <ArrowUpRight size={12} aria-hidden="true" />
              </a>
            </div>
          ))}
        </div>
      </div>
    </Section>
  )
}
