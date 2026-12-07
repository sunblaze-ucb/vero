export type Tok = { text: string; cls: string | null }

const KEYWORDS = new Set([
  'def',
  'abbrev',
  'structure',
  'theorem',
  'where',
  'by',
  'fun',
  'if',
  'then',
  'else',
  'import',
  'namespace',
  'end',
  'let',
  'have',
  'exact',
  'intro',
  'induction',
  'cases',
  'generalizing',
  'deriving',
  'macro',
  'Prop',
])

const OBLIGATION = /^(spec|prove|disprove|unsat|sat)_\w+$|^joint_unsat$|^canonical$/

const MASTER = new RegExp(
  [
    String.raw`--.*$`, // comment to EOL
    String.raw`"[^"]*"`, // string
    String.raw`0x[0-9A-Fa-f]+|\b\d+\b`, // number
    String.raw`[A-Za-z_][A-Za-z0-9_']*`, // identifier
    String.raw`[→←↔∀∃¬∧∨⊻≠≤≥×⟨⟩«»]|:=|=>|\|`, // symbols
  ].join('|'),
  'gmu',
)

/** Minimal Lean 4 tokenizer for display. One line in, spans out. */
export function tokenizeLean(line: string): Tok[] {
  const out: Tok[] = []
  let last = 0
  for (const m of line.matchAll(MASTER)) {
    const idx = m.index ?? 0
    if (idx > last) out.push({ text: line.slice(last, idx), cls: null })
    const s = m[0]
    let cls: string | null = null
    if (s.startsWith('--')) {
      cls = /^--\s*!(benchmark|solution|curation)/.test(s) ? 'tok-marker' : 'tok-cm'
    } else if (s.startsWith('"')) {
      cls = 'tok-str'
    } else if (/^(0x[0-9A-Fa-f]+|\d+)$/.test(s)) {
      cls = 'tok-num'
    } else if (s === 'sorry') {
      cls = 'tok-sorry'
    } else if (KEYWORDS.has(s)) {
      cls = 'tok-kw'
    } else if (OBLIGATION.test(s)) {
      cls = 'tok-spec'
    } else if (/^[A-Z]/.test(s)) {
      cls = 'tok-ty'
    } else if (/^[a-z_]/i.test(s)) {
      cls = null
    } else {
      cls = 'tok-op'
    }
    out.push({ text: s, cls })
    last = idx + s.length
  }
  if (last < line.length) out.push({ text: line.slice(last), cls: null })
  return out
}
