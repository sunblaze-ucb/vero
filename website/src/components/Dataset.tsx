import { useMemo, useState } from 'react'
import { ArrowRight, ArrowUpRight, CaretDown, CaretUp } from '@phosphor-icons/react'
import Section from './ui/Section'
import { GlassChip, Kicker } from './ui/Glass'
import { SHEEN } from '../lib/glass'
import { INSTANCES, LANG_COLORS, LANG_ORDER, langCounts, type Instance, type SourceLang } from '../data/instances'
import { RESULTS } from '../data/results'

type SortKey = 'id' | 'apis' | 'specs'
type SortDir = 'asc' | 'desc'

const PIPELINE = [
  { id: 'discover', note: null },
  { id: 'select', note: null },
  { id: 'plan', note: null },
  { id: 'translate', note: null },
  { id: 'spec write', note: 'Python track' },
  { id: 'validate', note: null },
]

function PipelineStrip() {
  return (
    <div className={`mx-auto mb-10 max-w-[46rem] rounded-tile bg-tint-violet p-6 ${SHEEN}`}>
      <Kicker>Curation pipeline</Kicker>
      <div className="mt-3 flex flex-wrap items-center gap-x-2 gap-y-2.5">
        {PIPELINE.map((s, i) => (
          <span key={s.id} className="flex items-center gap-2">
            <GlassChip>
              {s.id}
              {s.note && <span className="ml-1.5 text-[10px] text-faint">({s.note})</span>}
            </GlassChip>
            {i < PIPELINE.length - 1 && <ArrowRight size={12} className="text-faint" aria-hidden="true" />}
          </span>
        ))}
      </div>
      <p className="mt-3 text-[13px] leading-relaxed text-body">
        Every stage runs as an LLM agent; a human reviews its output before the next stage begins.
      </p>
    </div>
  )
}

function SortHeader({
  label,
  k,
  align = 'right',
  sortKey,
  sortDir,
  onToggle,
}: {
  label: string
  k: SortKey
  align?: 'left' | 'right'
  sortKey: SortKey
  sortDir: SortDir
  onToggle: (k: SortKey) => void
}) {
  return (
    <button
      type="button"
      onClick={() => onToggle(k)}
      className={`inline-flex items-center gap-1 text-muted transition-colors hover:text-ink ${
        align === 'right' ? 'justify-end' : ''
      }`}
      aria-label={`Sort by ${label}`}
    >
      {label}
      {sortKey === k &&
        (sortDir === 'asc' ? (
          <CaretUp size={11} weight="bold" aria-hidden="true" />
        ) : (
          <CaretDown size={11} weight="bold" aria-hidden="true" />
        ))}
    </button>
  )
}

function LangMark({ lang }: { lang: SourceLang }) {
  return (
    <span className="inline-flex items-center gap-2">
      <span
        aria-hidden="true"
        className="inline-block h-2 w-2 rounded-[2px]"
        style={{ backgroundColor: LANG_COLORS[lang] }}
      />
      <span className="text-[13px] text-body">{lang}</span>
    </span>
  )
}

export default function Dataset() {
  const [filter, setFilter] = useState<SourceLang | 'All'>('All')
  const [sortKey, setSortKey] = useState<SortKey>('id')
  const [sortDir, setSortDir] = useState<SortDir>('asc')

  const counts = langCounts()
  const maxSpecs = Math.max(...INSTANCES.map((i) => i.specs))
  const maxApis = Math.max(...INSTANCES.map((i) => i.apis))

  const rows = useMemo(() => {
    const filtered = filter === 'All' ? INSTANCES : INSTANCES.filter((i) => i.lang === filter)
    const dir = sortDir === 'asc' ? 1 : -1
    return [...filtered].sort((a, b) =>
      sortKey === 'id' ? dir * a.id.localeCompare(b.id) : dir * (a[sortKey] - b[sortKey]),
    )
  }, [filter, sortKey, sortDir])

  const totals = rows.reduce(
    (acc, r) => ({ apis: acc.apis + r.apis, specs: acc.specs + r.specs }),
    { apis: 0, specs: 0 },
  )

  const toggleSort = (key: SortKey) => {
    if (key === sortKey) setSortDir((d) => (d === 'asc' ? 'desc' : 'asc'))
    else {
      setSortKey(key)
      setSortDir(key === 'id' ? 'asc' : 'desc')
    }
  }

  const ariaSort = (k: SortKey): 'ascending' | 'descending' | undefined =>
    sortKey === k ? (sortDir === 'asc' ? 'ascending' : 'descending') : undefined

  return (
    <Section
      id="benchmarks"
      title={`${INSTANCES.length} instances from real-world repositories`}
      intro={
        <p>
          Two curation tracks feed the suite. Formal sources (Dafny, Verus, Coq) are translated with their existing
          specifications; Python sources get specifications written from upstream documented behavior and test
          suites, manually reviewed for semantic fidelity. The table lists eval set {RESULTS.meta.version}.
        </p>
      }
    >
      <PipelineStrip />

      {/* proportional share bar: width ∝ instance count, 2px surface gaps, 4px rounded ends */}
      <div className="flex h-2.5 gap-[2px] overflow-hidden rounded-[4px]" role="img" aria-label="Instance count by source language">
        {LANG_ORDER.map((lang) => (
          <div
            key={lang}
            style={{ width: `${(counts[lang] / INSTANCES.length) * 100}%`, backgroundColor: LANG_COLORS[lang] }}
            title={`${lang}: ${counts[lang]} instances`}
          />
        ))}
      </div>

      {/* legend chips double as filters */}
      <div className="mt-4 flex flex-wrap items-center gap-2">
        {(['All', ...LANG_ORDER] as const).map((lang) => {
          const isActive = filter === lang
          return (
            <button
              key={lang}
              type="button"
              aria-pressed={isActive}
              onClick={() => setFilter(lang)}
              className={`flex items-center gap-2 rounded-ctl border px-3 py-1.5 text-[13px] transition-colors ${
                isActive ? 'border-ink bg-paper-dim text-ink' : 'border-line text-muted hover:border-line-strong hover:text-ink'
              }`}
            >
              {lang !== 'All' && (
                <span
                  aria-hidden="true"
                  className="inline-block h-2 w-2 rounded-[2px]"
                  style={{ backgroundColor: LANG_COLORS[lang] }}
                />
              )}
              {lang}
              <span className="font-mono text-[11px] text-faint">
                {lang === 'All' ? INSTANCES.length : counts[lang]}
              </span>
            </button>
          )
        })}
        <span className="ml-auto hidden font-mono text-[12px] text-muted md:block">
          {rows.length} instances, {totals.apis.toLocaleString()} APIs, {totals.specs.toLocaleString()} specs
        </span>
      </div>

      <div className="mt-4 max-h-[560px] overflow-auto rounded-pane border border-line">
        <table className="w-full min-w-[760px] text-sm">
          <thead className="sticky top-0 z-10 bg-paper-dim">
            <tr className="text-left text-xs">
              <th scope="col" aria-sort={ariaSort('id')} className="px-5 py-3 font-normal">
                <SortHeader label="Instance" k="id" align="left" sortKey={sortKey} sortDir={sortDir} onToggle={toggleSort} />
              </th>
              <th scope="col" className="px-4 py-3 font-normal text-muted">
                Source
              </th>
              <th scope="col" className="px-4 py-3 font-normal text-muted">
                Domain
              </th>
              <th scope="col" aria-sort={ariaSort('apis')} className="px-4 py-3 text-right font-normal">
                <SortHeader label="APIs" k="apis" sortKey={sortKey} sortDir={sortDir} onToggle={toggleSort} />
              </th>
              <th scope="col" aria-sort={ariaSort('specs')} className="px-4 py-3 text-right font-normal">
                <SortHeader label="Specs" k="specs" sortKey={sortKey} sortDir={sortDir} onToggle={toggleSort} />
              </th>
              <th scope="col" className="px-4 py-3 font-normal text-muted">
                License
              </th>
              <th scope="col" className="px-5 py-3 font-normal text-muted">
                Upstream
              </th>
            </tr>
          </thead>
          <tbody>
            {rows.map((r: Instance) => (
              <tr key={r.id} className="border-t border-line transition-colors hover:bg-paper-dim/60">
                <td className="px-5 py-2.5 font-mono text-[13px] text-ink">{r.id}</td>
                <td className="px-4 py-2.5">
                  <LangMark lang={r.lang} />
                </td>
                <td className="px-4 py-2.5 text-[13px] text-body">{r.domain}</td>
                <td className="px-4 py-2.5 text-right">
                  <span className="font-mono text-[13px] text-ink">{r.apis}</span>
                  <span
                    aria-hidden="true"
                    className="mt-1 block h-[3px] rounded-full"
                    style={{
                      width: `${Math.max(4, (r.apis / maxApis) * 100)}%`,
                      backgroundColor: LANG_COLORS[r.lang],
                      marginLeft: 'auto',
                      opacity: 0.7,
                    }}
                  />
                </td>
                <td className="px-4 py-2.5 text-right">
                  <span className="font-mono text-[13px] text-ink">{r.specs}</span>
                  <span
                    aria-hidden="true"
                    className="mt-1 block h-[3px] rounded-full"
                    style={{
                      width: `${Math.max(4, (r.specs / maxSpecs) * 100)}%`,
                      backgroundColor: LANG_COLORS[r.lang],
                      marginLeft: 'auto',
                      opacity: 0.7,
                    }}
                  />
                </td>
                <td className="px-4 py-2.5 text-[12px] text-muted">{r.license}</td>
                <td className="px-5 py-2.5">
                  <a
                    href={r.upstreamUrl}
                    target="_blank"
                    rel="noreferrer"
                    className="inline-flex items-center gap-1 text-[12.5px] text-body transition-colors hover:text-accent"
                  >
                    {r.upstream}
                    <ArrowUpRight size={11} aria-hidden="true" />
                  </a>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p className="mx-auto mt-5 max-w-[46rem] text-[13px] leading-relaxed text-muted">
        API and spec counts are the scored obligations for each instance. Instances derived from copyleft upstreams
        keep their upstream license; everything else ships under Apache-2.0.
      </p>
    </Section>
  )
}
