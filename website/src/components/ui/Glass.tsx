import type { ReactNode } from 'react'

/* liquid-glass approximation, kept very light: gradient fill + saturated blur
   + layered inner highlights; readable even where backdrop-filter is unsupported */
export function Glass({ children, className = '' }: { children: ReactNode; className?: string }) {
  return (
    <div
      className={`rounded-pane border border-white/60 bg-[linear-gradient(135deg,rgba(255,255,255,0.62),rgba(255,255,255,0.28))] shadow-[inset_0_1px_0_rgba(255,255,255,0.7),inset_0_-1px_0_rgba(255,255,255,0.2)] backdrop-blur-md backdrop-saturate-150 ${className}`}
    >
      {children}
    </div>
  )
}

export function GlassChip({ children }: { children: ReactNode }) {
  return (
    <span className="rounded-ctl border border-white/60 bg-[linear-gradient(135deg,rgba(255,255,255,0.55),rgba(255,255,255,0.22))] px-2 py-0.5 font-mono text-[11px] text-body shadow-[inset_0_1px_0_rgba(255,255,255,0.65)] backdrop-blur-sm backdrop-saturate-150">
      {children}
    </span>
  )
}

export function Kicker({ children, light = false }: { children: ReactNode; light?: boolean }) {
  return <p className={`text-[12.5px] font-medium ${light ? 'text-white/55' : 'text-muted'}`}>{children}</p>
}
