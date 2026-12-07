import { GithubLogo, ChartLineUp, FileText } from '@phosphor-icons/react'
import HeroCanvas from './ui/HeroCanvas'
import { AUTHORS, PAPER_URL, GITHUB_URL } from '../lib/site'

const hasEqual = AUTHORS.some((a) => a.eq)

export default function Hero() {
  return (
    <div id="top" className="relative overflow-hidden">
      {/* animated proof lattice: code (colored leaves) aggregating into one verified root */}
      <HeroCanvas className="pointer-events-none absolute inset-0 h-full w-full opacity-90 [mask-image:radial-gradient(ellipse_54%_66%_at_50%_46%,transparent_34%,black_74%)]" />
      <div className="relative mx-auto max-w-[52rem] px-5 pb-24 pt-20 text-center sm:px-8 md:pb-28 md:pt-28">
        <h1 className="text-[44px] font-semibold leading-[1.1] tracking-tight text-ink md:text-[60px] [text-wrap:balance]">
          Can AI agents build
          <br />
          <span className="text-accent">formally verified</span> software?
        </h1>
        <p className="mx-auto mt-5 max-w-[54ch] text-[17px] leading-relaxed text-muted [text-wrap:pretty]">
          Vero is the first repository-level benchmark for verified code generation in Lean 4, curated from real-world
          projects. Given a multi-module Lean 4 project, an AI agent is tasked to produce implementations and
          machine-checked proofs that every specification holds.
        </p>

        <p className="mx-auto mt-7 flex max-w-[46rem] flex-wrap justify-center gap-x-1 gap-y-1 text-[15px] leading-relaxed [text-wrap:balance]">
          {AUTHORS.map((a, i) => (
            <span key={a.name} className="whitespace-nowrap">
              {a.url ? (
                <a
                  href={a.url}
                  target="_blank"
                  rel="noreferrer"
                  className="font-medium text-ink underline-offset-4 transition-colors hover:text-accent hover:underline"
                >
                  {a.name}
                </a>
              ) : (
                <span className="font-medium text-ink">{a.name}</span>
              )}
              {a.eq && <sup className="ml-px font-semibold text-accent">*</sup>}
              {i < AUTHORS.length - 1 && <span className="text-faint">,&nbsp;</span>}
            </span>
          ))}
        </p>
        {hasEqual && (
          <p className="mt-2.5 text-[12.5px] text-faint">
            <span className="text-accent">*</span> Equal contribution
          </p>
        )}

        <div className="mt-8 flex flex-wrap items-center justify-center gap-3">
          <a
            href={GITHUB_URL}
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-2 rounded-full bg-accent px-5 py-2.5 text-[14.5px] font-medium text-white transition-[filter] hover:brightness-110 active:translate-y-px"
          >
            <GithubLogo size={16} weight="fill" aria-hidden="true" />
            GitHub
          </a>
          <a
            href={PAPER_URL}
            className="flex items-center gap-2 rounded-full border border-line-strong bg-paper/70 px-5 py-2.5 text-[14.5px] text-ink backdrop-blur-sm transition-colors hover:border-faint hover:bg-paper-dim active:translate-y-px"
          >
            <FileText size={16} weight="bold" aria-hidden="true" />
            Paper
          </a>
          <a
            href="#leaderboard"
            className="flex items-center gap-2 rounded-full border border-accent/30 bg-[linear-gradient(135deg,rgba(14,115,85,0.18),rgba(14,115,85,0.07))] px-5 py-2.5 text-[14.5px] font-medium text-accent shadow-[inset_0_1px_0_rgba(255,255,255,0.55)] backdrop-blur-md backdrop-saturate-150 transition-colors hover:border-accent/55 hover:bg-[linear-gradient(135deg,rgba(14,115,85,0.26),rgba(14,115,85,0.12))] active:translate-y-px"
          >
            <ChartLineUp size={16} weight="bold" aria-hidden="true" />
            Results
          </a>
        </div>
      </div>
    </div>
  )
}
