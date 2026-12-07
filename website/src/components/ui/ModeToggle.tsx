import type { Mode } from '../../data/results'

export const MODE_LABEL: Record<Mode, string> = { codeproof: 'Code and proof', proof: 'Proof only' }

export default function ModeToggle({ mode, setMode }: { mode: Mode; setMode: (m: Mode) => void }) {
  return (
    <div role="group" aria-label="Evaluation mode" className="flex w-fit rounded-ctl border border-line p-0.5">
      {(['codeproof', 'proof'] as Mode[]).map((m) => (
        <button
          key={m}
          aria-pressed={mode === m}
          onClick={() => setMode(m)}
          className={`rounded-[6px] px-3.5 py-1.5 text-[13px] transition-colors ${
            mode === m ? 'bg-ink text-paper' : 'text-muted hover:text-ink'
          }`}
        >
          {MODE_LABEL[m]}
        </button>
      ))}
    </div>
  )
}
