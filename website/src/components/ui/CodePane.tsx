import { tokenizeLean } from '../../lib/lean'

export type Region = {
  from: number // 1-indexed, inclusive
  to: number
  kind: 'frozen' | 'agent' | 'attn'
  label?: string
}

const REGION_STYLE: Record<Region['kind'], { border: string; bg: string; text: string }> = {
  frozen: { border: 'border-l-[var(--color-dafny)]', bg: 'bg-[rgb(49_108_165/0.06)]', text: 'text-[var(--color-dafny)]' },
  agent: { border: 'border-l-[var(--color-accent)]', bg: 'bg-[rgb(14_115_85/0.07)]', text: 'text-[var(--color-accent)]' },
  attn: { border: 'border-l-[var(--color-amber)]', bg: 'bg-[rgb(143_106_30/0.08)]', text: 'text-[var(--color-amber)]' },
}

type Props = {
  code: string
  title?: string
  regions?: Region[]
  /** when set, lines outside these ranges are dimmed */
  focus?: [number, number] | [number, number][] | null
  lineNumbers?: boolean
  className?: string
  caption?: string
}

export default function CodePane({ code, title, regions = [], focus = null, lineNumbers = true, className = '', caption }: Props) {
  const lines = code.replace(/\n$/, '').split('\n')

  const regionOf = (n: number) => regions.find((r) => n >= r.from && n <= r.to)
  const focusRanges: [number, number][] | null =
    focus === null ? null : Array.isArray(focus[0]) ? (focus as [number, number][]) : [focus as [number, number]]

  return (
    <figure className={className}>
      <div className="overflow-hidden rounded-pane border border-line bg-paper-dim">
        {title && (
          <div className="border-b border-line px-4 py-2">
            <span className="font-mono text-xs text-muted">{title}</span>
          </div>
        )}
        <pre className="overflow-x-auto py-3 text-[13px] leading-[1.6]">
          <code>
            {lines.map((line, i) => {
              const n = i + 1
              const region = regionOf(n)
              const style = region ? REGION_STYLE[region.kind] : null
              const dimmed = focusRanges !== null && !focusRanges.some(([a, b]) => n >= a && n <= b)
              return (
                <div
                  key={n}
                  className={`flex border-l-2 transition-opacity duration-300 ${
                    style ? `${style.border} ${style.bg}` : 'border-l-transparent'
                  } ${dimmed ? 'opacity-35' : 'opacity-100'}`}
                >
                  {lineNumbers && (
                    <span className="w-10 shrink-0 select-none pr-3 text-right font-mono text-faint/70">{n}</span>
                  )}
                  <span className="whitespace-pre pr-4 font-mono text-body">
                    {tokenizeLean(line).map((tok, j) =>
                      tok.cls ? (
                        <span key={j} className={tok.cls}>
                          {tok.text}
                        </span>
                      ) : (
                        <span key={j}>{tok.text}</span>
                      ),
                    )}
                    {line === '' ? ' ' : ''}
                  </span>
                  {region?.label && n === region.from && (
                    <span
                      className={`ml-auto mr-3 hidden shrink-0 self-center font-mono text-[10px] uppercase tracking-wide md:inline ${style!.text}`}
                    >
                      {region.label}
                    </span>
                  )}
                </div>
              )
            })}
          </code>
        </pre>
      </div>
      {caption && <figcaption className="mt-2 px-1 text-[12.5px] text-muted">{caption}</figcaption>}
    </figure>
  )
}
