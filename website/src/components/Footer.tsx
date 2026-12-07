import { GITHUB_URL, PAPER_URL } from '../lib/site'

const LINKS = [
  { href: '/leaderboard/', label: 'Results' },
  { href: GITHUB_URL, label: 'GitHub' },
  { href: PAPER_URL, label: 'Paper' },
  { href: `${GITHUB_URL}/blob/main/docs/gen-eval-tutorial.md`, label: 'Docs' },
  { href: `${GITHUB_URL}/tree/main/reference/BankLedger`, label: 'BankLedger exemplar' },
  { href: `${GITHUB_URL}/blob/main/LICENSE`, label: 'License' },
]

export default function Footer() {
  return (
    <footer className="border-t border-line">
      <div className="mx-auto flex max-w-[1080px] flex-col gap-4 px-5 py-8 sm:px-8 md:flex-row md:items-center md:justify-between">
        <div className="flex items-center gap-2">
          <svg viewBox="0 0 32 32" className="h-[15px] w-[15px]" aria-hidden="true">
            <path
              d="M5 16.5 L12.5 24 L27 8"
              fill="none"
              stroke="var(--color-accent)"
              strokeWidth="4.5"
              strokeLinecap="round"
              strokeLinejoin="round"
            />
          </svg>
          <span className="text-[13px] text-body">
            Vero: Can AI Agents Build Formally Verified Software Repositories?
          </span>
        </div>
        <nav aria-label="Footer" className="flex flex-wrap gap-x-6 gap-y-2">
          {LINKS.map((l) => (
            <a
              key={l.label}
              href={l.href}
              {...(l.href.startsWith('/') ? {} : { target: '_blank', rel: 'noreferrer' })}
              className="text-[13px] text-muted transition-colors hover:text-ink"
            >
              {l.label}
            </a>
          ))}
        </nav>
      </div>
    </footer>
  )
}
