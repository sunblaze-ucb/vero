export type SourceLang = 'Dafny' | 'Verus' | 'Coq' | 'Python'

export type Instance = {
  id: string
  lang: SourceLang
  domain: string
  apis: number
  specs: number
  upstream: string
  upstreamUrl: string
  license: string
}

export const LANG_COLORS: Record<SourceLang, string> = {
  Dafny: 'var(--color-dafny)',
  Verus: 'var(--color-verus)',
  Coq: 'var(--color-coq)',
  Python: 'var(--color-python)',
}

/** The benchmark suite (eval set v1.1). */
export const INSTANCES: Instance[] = [
  { id: 'arithmetic', lang: 'Verus', domain: 'Arithmetic lemma library', apis: 54, specs: 191, upstream: 'verus-lang/verus (vstd)', upstreamUrl: 'https://github.com/verus-lang/verus', license: 'MIT' },
  { id: 'base58', lang: 'Python', domain: 'Base58 encoding', apis: 4, specs: 53, upstream: 'keis/base58', upstreamUrl: 'https://github.com/keis/base58', license: 'MIT' },
  { id: 'cachetools', lang: 'Python', domain: 'Caching data structures', apis: 5, specs: 74, upstream: 'tkem/cachetools', upstreamUrl: 'https://github.com/tkem/cachetools', license: 'MIT' },
  { id: 'croniter', lang: 'Python', domain: 'Cron expression iteration', apis: 3, specs: 55, upstream: 'kiorky/croniter', upstreamUrl: 'https://github.com/kiorky/croniter', license: 'MIT' },
  { id: 'dedekind_reals', lang: 'Coq', domain: 'Constructive real numbers', apis: 17, specs: 82, upstream: 'rocq-community/dedekind-reals', upstreamUrl: 'https://github.com/rocq-community/dedekind-reals', license: 'MIT' },
  { id: 'deposit_sc', lang: 'Dafny', domain: 'Merkle-tree smart contract', apis: 22, specs: 79, upstream: 'ConsenSys/deposit-sc-dafny', upstreamUrl: 'https://github.com/ConsenSys/deposit-sc-dafny', license: 'Apache-2.0' },
  { id: 'difflib', lang: 'Python', domain: 'Sequence diffing', apis: 3, specs: 49, upstream: 'python/cpython', upstreamUrl: 'https://github.com/python/cpython', license: 'PSF-2.0' },
  { id: 'dijkstar', lang: 'Python', domain: 'Shortest-path search', apis: 3, specs: 43, upstream: 'wylee/dijkstar', upstreamUrl: 'https://github.com/wylee/dijkstar', license: 'MIT' },
  { id: 'ecdsa', lang: 'Python', domain: 'Elliptic-curve signatures', apis: 9, specs: 48, upstream: 'tlsfuzzer/python-ecdsa', upstreamUrl: 'https://github.com/tlsfuzzer/python-ecdsa', license: 'MIT' },
  { id: 'flocq', lang: 'Coq', domain: 'Floating-point formalization', apis: 73, specs: 203, upstream: 'flocq/flocq', upstreamUrl: 'https://gitlab.inria.fr/flocq/flocq', license: 'LGPL-3.0+' },
  { id: 'galoistools', lang: 'Python', domain: 'Finite-field algebra', apis: 11, specs: 48, upstream: 'sympy/sympy', upstreamUrl: 'https://github.com/sympy/sympy', license: 'BSD-3-Clause' },
  { id: 'greenery', lang: 'Python', domain: 'Regular-expression algebra', apis: 7, specs: 26, upstream: 'qntm/greenery', upstreamUrl: 'https://github.com/qntm/greenery', license: 'MIT' },
  { id: 'huffman', lang: 'Coq', domain: 'Huffman coding correctness', apis: 27, specs: 127, upstream: 'rocq-community/huffman', upstreamUrl: 'https://github.com/rocq-community/huffman', license: 'LGPL-2.1+' },
  { id: 'intervaltree', lang: 'Python', domain: 'Interval trees', apis: 3, specs: 56, upstream: 'chaimleib/intervaltree', upstreamUrl: 'https://github.com/chaimleib/intervaltree', license: 'Apache-2.0' },
  { id: 'ipaddress', lang: 'Python', domain: 'IP address parsing', apis: 5, specs: 68, upstream: 'python/cpython', upstreamUrl: 'https://github.com/python/cpython', license: 'PSF-2.0' },
  { id: 'json', lang: 'Dafny', domain: 'JSON serialization', apis: 31, specs: 64, upstream: 'dafny-lang/libraries', upstreamUrl: 'https://github.com/dafny-lang/libraries', license: 'MIT' },
  { id: 'jsonpatch', lang: 'Python', domain: 'JSON patch application', apis: 5, specs: 27, upstream: 'stefankoegl/python-json-patch', upstreamUrl: 'https://github.com/stefankoegl/python-json-patch', license: 'BSD-3-Clause' },
  { id: 'linked_list', lang: 'Python', domain: 'Linked lists', apis: 64, specs: 109, upstream: 'TheAlgorithms/Python', upstreamUrl: 'https://github.com/TheAlgorithms/Python', license: 'MIT' },
  { id: 'munkres', lang: 'Python', domain: 'Assignment optimization', apis: 4, specs: 19, upstream: 'bmc/munkres', upstreamUrl: 'https://github.com/bmc/munkres', license: 'Apache-2.0' },
  { id: 'netaddr', lang: 'Python', domain: 'Network address arithmetic', apis: 5, specs: 40, upstream: 'netaddr/netaddr', upstreamUrl: 'https://github.com/netaddr/netaddr', license: 'BSD-3-Clause' },
  { id: 'networkx', lang: 'Python', domain: 'Graph algorithms', apis: 6, specs: 40, upstream: 'networkx/networkx', upstreamUrl: 'https://github.com/networkx/networkx', license: 'BSD-3-Clause' },
  { id: 'ntheory', lang: 'Python', domain: 'Number theory', apis: 8, specs: 62, upstream: 'sympy/sympy', upstreamUrl: 'https://github.com/sympy/sympy', license: 'BSD-3-Clause' },
  { id: 'packaging_version', lang: 'Python', domain: 'Version parsing and ordering', apis: 5, specs: 74, upstream: 'pypa/packaging', upstreamUrl: 'https://github.com/pypa/packaging', license: 'Apache-2.0 / BSD-2' },
  { id: 'piggybank', lang: 'Coq', domain: 'Smart contract state machine', apis: 4, specs: 23, upstream: 'AU-COBRA/ConCert', upstreamUrl: 'https://github.com/AU-COBRA/ConCert', license: 'MIT' },
  { id: 'portion', lang: 'Python', domain: 'Interval arithmetic', apis: 6, specs: 63, upstream: 'AlexandreDecan/portion', upstreamUrl: 'https://github.com/AlexandreDecan/portion', license: 'LGPL-3.0+' },
  { id: 'primefac', lang: 'Python', domain: 'Integer factorization', apis: 3, specs: 56, upstream: 'elliptic-shiho/primefac-fork', upstreamUrl: 'https://github.com/elliptic-shiho/primefac-fork', license: 'MIT' },
  { id: 'primepy', lang: 'Python', domain: 'Primality utilities', apis: 7, specs: 9, upstream: 'janaindrajit/primePy', upstreamUrl: 'https://github.com/janaindrajit/primePy', license: 'MIT' },
  { id: 'prolepticgregorian', lang: 'Python', domain: 'Calendar arithmetic', apis: 6, specs: 61, upstream: 'python/cpython', upstreamUrl: 'https://github.com/python/cpython', license: 'PSF-2.0' },
  { id: 'pyradix', lang: 'Python', domain: 'Radix routing tables', apis: 6, specs: 52, upstream: 'mjschultz/py-radix', upstreamUrl: 'https://github.com/mjschultz/py-radix', license: 'ISC' },
  { id: 'pythonconstraint', lang: 'Python', domain: 'Constraint solving', apis: 4, specs: 20, upstream: 'python-constraint/python-constraint', upstreamUrl: 'https://github.com/python-constraint/python-constraint', license: 'BSD-2-Clause' },
  { id: 'reedsolo', lang: 'Python', domain: 'Reed-Solomon codes', apis: 5, specs: 48, upstream: 'tomerfiliba-org/reedsolomon', upstreamUrl: 'https://github.com/tomerfiliba-org/reedsolomon', license: 'Unlicense / MIT-0' },
  { id: 'rsa', lang: 'Python', domain: 'RSA cryptography', apis: 6, specs: 63, upstream: 'sybrenstuvel/python-rsa', upstreamUrl: 'https://github.com/sybrenstuvel/python-rsa', license: 'Apache-2.0' },
  { id: 'semver', lang: 'Python', domain: 'Semantic versioning', apis: 5, specs: 53, upstream: 'rbarrois/python-semanticversion', upstreamUrl: 'https://github.com/rbarrois/python-semanticversion', license: 'BSD-2-Clause' },
  { id: 'sequences', lang: 'Dafny', domain: 'Verified sequence library', apis: 39, specs: 84, upstream: 'dafny-lang/libraries', upstreamUrl: 'https://github.com/dafny-lang/libraries', license: 'MIT' },
  { id: 'sortedcontainers', lang: 'Python', domain: 'Sorted containers', apis: 71, specs: 49, upstream: 'grantjenks/python-sortedcontainers', upstreamUrl: 'https://github.com/grantjenks/python-sortedcontainers', license: 'Apache-2.0' },
  { id: 'textdistance', lang: 'Python', domain: 'String distance metrics', apis: 2, specs: 59, upstream: 'life4/textdistance', upstreamUrl: 'https://github.com/life4/textdistance', license: 'MIT' },
  { id: 'textwrap', lang: 'Python', domain: 'Text wrapping', apis: 2, specs: 60, upstream: 'python/cpython', upstreamUrl: 'https://github.com/python/cpython', license: 'PSF-2.0' },
  { id: 'toposort', lang: 'Python', domain: 'Topological sorting', apis: 2, specs: 15, upstream: 'ericvsmith/toposort', upstreamUrl: 'https://gitlab.com/ericvsmith/toposort', license: 'Apache-2.0' },
  { id: 'unicode', lang: 'Dafny', domain: 'Unicode encoding', apis: 30, specs: 46, upstream: 'dafny-lang/libraries', upstreamUrl: 'https://github.com/dafny-lang/libraries', license: 'MIT' },
  { id: 'verdict', lang: 'Verus', domain: 'X.509 certificate validation', apis: 87, specs: 117, upstream: 'secure-foundations/verdict', upstreamUrl: 'https://github.com/secure-foundations/verdict', license: 'MIT / Apache-2.0' },
  { id: 'verified_bitmasks', lang: 'Dafny', domain: 'Verified bitmask structures', apis: 88, specs: 124, upstream: 'achreto/verified-bitmasks', upstreamUrl: 'https://github.com/achreto/verified-bitmasks', license: 'MIT' },
  { id: 'verified_ironkv', lang: 'Verus', domain: 'Distributed key-value store', apis: 133, specs: 239, upstream: 'verus-lang/verified-ironkv', upstreamUrl: 'https://github.com/verus-lang/verified-ironkv', license: 'MIT' },
  { id: 'vest', lang: 'Verus', domain: 'Verified parsers and serializers', apis: 29, specs: 42, upstream: 'secure-foundations/vest', upstreamUrl: 'https://github.com/secure-foundations/vest', license: 'MIT' },
]

export const LANG_ORDER: SourceLang[] = ['Python', 'Dafny', 'Verus', 'Coq']

export function langCounts() {
  const counts = { Python: 0, Dafny: 0, Verus: 0, Coq: 0 } as Record<SourceLang, number>
  for (const i of INSTANCES) counts[i.lang]++
  return counts
}
