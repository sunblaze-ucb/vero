import { useState } from 'react'
import { GithubLogo, List, X } from '@phosphor-icons/react'
import { GITHUB_URL, PAPER_URL } from '../lib/site'

const LINKS = [
  { href: '#leaderboard', label: 'Leaderboard' },
  { href: '#modes', label: 'Modes' },
  { href: '#task', label: 'The task' },
  { href: '#evaluation', label: 'Evaluation' },
  { href: '#audit', label: 'Audit' },
  { href: '#benchmarks', label: 'Instances' },
]

function Wordmark() {
  return (
    <a href="#top" className="flex items-center gap-2">
      <svg viewBox="0 0 32 32" className="h-[18px] w-[18px]" aria-hidden="true">
        <path
          d="M5 16.5 L12.5 24 L27 8"
          fill="none"
          stroke="var(--color-accent)"
          strokeWidth="4.5"
          strokeLinecap="round"
          strokeLinejoin="round"
        />
      </svg>
      <span className="text-[16px] font-semibold tracking-tight text-ink">Vero</span>
    </a>
  )
}

export default function Nav() {
  const [open, setOpen] = useState(false)

  return (
    <header className="sticky top-0 z-40 border-b border-line bg-paper/90 backdrop-blur-md">
      <nav className="mx-auto flex h-[58px] max-w-[1080px] items-center justify-between px-5 sm:px-8">
        <Wordmark />
        <div className="hidden items-center gap-6 lg:flex">
          {LINKS.map((l) => (
            <a key={l.href} href={l.href} className="text-[13.5px] text-muted transition-colors hover:text-ink">
              {l.label}
            </a>
          ))}
        </div>
        <div className="flex items-center gap-5">
          <a href={PAPER_URL} className="hidden text-[13.5px] text-muted transition-colors hover:text-ink sm:block">
            Paper
          </a>
          <a
            href={GITHUB_URL}
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-1.5 text-[13.5px] text-ink transition-colors hover:text-accent"
          >
            <GithubLogo size={16} aria-hidden="true" />
            GitHub
          </a>
          <button
            type="button"
            aria-label={open ? 'Close menu' : 'Open menu'}
            aria-expanded={open}
            onClick={() => setOpen((v) => !v)}
            className="rounded-ctl border border-line p-1.5 text-muted lg:hidden"
          >
            {open ? <X size={17} aria-hidden="true" /> : <List size={17} aria-hidden="true" />}
          </button>
        </div>
      </nav>
      {open && (
        <div className="border-b border-t border-line bg-paper px-5 py-2 shadow-sm lg:hidden">
          {LINKS.map((l) => (
            <a
              key={l.href}
              href={l.href}
              onClick={() => setOpen(false)}
              className="block py-2.5 text-sm text-muted transition-colors hover:text-ink"
            >
              {l.label}
            </a>
          ))}
        </div>
      )}
    </header>
  )
}
