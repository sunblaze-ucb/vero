import { useState } from 'react'
import { Check, Copy } from '@phosphor-icons/react'
import Section from './ui/Section'
const BIBTEX = `@article{ye2026vero,
  title={Vero: Can AI Agents Build Formally Verified Software Repositories?},
  author={Ye, Zhe and Lou, Hantao and Sun, Yuechun and Song, Peiyang and Yan, Zhengxu and Kasriel, Timothe and Zhang, Qingyang and Yang, Kaiyu and Kong, Soonho and He, Jingxuan and Song, Dawn},
  journal={arXiv preprint arXiv:2608.13522},
  year={2026}
}`

export default function Citation() {
  const [copied, setCopied] = useState(false)

  const copy = async () => {
    try {
      await navigator.clipboard.writeText(BIBTEX)
      setCopied(true)
      setTimeout(() => setCopied(false), 1600)
    } catch {
      // clipboard unavailable or denied: leave the button as "Copy"
    }
  }

  return (
    <Section id="citation" title="Citing Vero" className="pb-20 md:pb-24">
      <div className="mx-auto max-w-[46rem] overflow-hidden rounded-pane border border-line bg-paper-dim">
        <div className="flex items-center justify-between border-b border-line py-1.5 pl-4 pr-2">
          <span className="font-mono text-xs text-muted">BibTeX</span>
          <button
            type="button"
            onClick={copy}
            aria-live="polite"
            className="flex items-center gap-1.5 rounded-ctl px-2.5 py-1.5 text-[12px] text-muted transition-colors hover:bg-line/60 hover:text-ink"
          >
            {copied ? (
              <>
                <Check size={13} className="text-accent" aria-hidden="true" /> Copied
              </>
            ) : (
              <>
                <Copy size={13} aria-hidden="true" /> Copy
              </>
            )}
          </button>
        </div>
        <pre className="overflow-x-auto px-5 py-4 font-mono text-[12.5px] leading-relaxed text-body">{BIBTEX}</pre>
      </div>
    </Section>
  )
}
