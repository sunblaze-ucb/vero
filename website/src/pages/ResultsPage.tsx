import { GithubLogo } from '@phosphor-icons/react'
import Footer from '../components/Footer'
import { GITHUB_URL } from '../lib/site'
import { useRoute } from './results/shared'
import LeaderboardView from './results/LeaderboardView'
import RunDetail from './results/RunDetail'
import CompareView from './results/CompareView'
import ExtendedView from './results/ExtendedView'

function ResultsNav() {
  return (
    <header className="sticky top-0 z-40 border-b border-line bg-paper/90 backdrop-blur-md">
      <nav className="mx-auto flex h-[58px] max-w-[1120px] items-center justify-between px-5 sm:px-8">
        <a href="#/" className="flex items-center gap-2">
          <svg viewBox="0 0 32 32" className="h-[18px] w-[18px]" aria-hidden="true">
            <path d="M5 16.5 L12.5 24 L27 8" fill="none" stroke="var(--color-accent)" strokeWidth="4.5" strokeLinecap="round" strokeLinejoin="round" />
          </svg>
          <span className="text-[16px] font-semibold tracking-tight text-ink">Vero</span>
          <span className="ml-1 text-[13.5px] text-muted">leaderboard</span>
        </a>
        <div className="flex items-center gap-5">
          <a href="#/extended" className="hidden text-[13.5px] text-muted transition-colors hover:text-ink sm:block">
            Extended results
          </a>
          <a href="/" className="text-[13.5px] text-muted transition-colors hover:text-ink">
            Overview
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
        </div>
      </nav>
    </header>
  )
}

export default function ResultsPage() {
  const route = useRoute()

  return (
    <>
      <ResultsNav />
      <main className="mx-auto w-full max-w-[1120px] px-5 pb-20 sm:px-8">
        {route.view === 'run' ? (
          <RunDetail id={route.id} />
        ) : route.view === 'compare' ? (
          <CompareView ids={route.ids} />
        ) : route.view === 'extended' ? (
          <ExtendedView />
        ) : (
          <LeaderboardView />
        )}
      </main>
      <Footer />
    </>
  )
}
