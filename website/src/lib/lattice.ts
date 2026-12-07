/**
 * The proof-lattice artwork: language-colored leaves (code) merging through
 * fine ink wires into a single verified-green root. Deterministic for a given
 * seed; `progress` in [0,1] reveals the lattice level by level, left to right.
 */

export const LATTICE_COLORS = {
  ink: '#191d23',
  accent: '#0e7355',
  palette: ['#316ca5', '#9b5824', '#6d5398', '#8a701a'],
}

export type LatticeOpts = {
  w: number
  h: number
  seed: number
  leaves: number
  x0: number // leaf band start, fraction of w
  x1: number // root position, fraction of w
  pull: number // vertical pull toward center per level
  s: number // stroke scale
  rootCheck: boolean
}

type Node = { x: number; y: number; color?: string; leaf: boolean }
type Edge = { a: Node; p: Node; d: number }

function mulberry32(a: number) {
  return function () {
    a |= 0
    a = (a + 0x6d2b79f5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

export function buildLattice(o: LatticeOpts) {
  const rnd = mulberry32(o.seed)
  const jitter = (s: number) => (rnd() - 0.5) * s

  const { palette } = LATTICE_COLORS
  const block = Math.ceil(o.leaves / palette.length)
  let level: Node[] = []
  for (let i = 0; i < o.leaves; i++) {
    const t = (i + 0.5) / o.leaves
    level.push({
      x: o.w * o.x0 + rnd() * o.w * 0.07,
      y: o.h * (0.05 + 0.9 * t) + jitter(o.h * 0.02),
      color: palette[Math.floor(i / block)],
      leaf: true,
    })
  }

  const levels = Math.ceil(Math.log2(o.leaves))
  // geometric level widths: early (rich) levels get room, late (sparse) levels stay short
  const ratio = 0.78
  const weights: number[] = []
  for (let d = 0; d < levels; d++) weights.push(Math.pow(ratio, d))
  const wsum = weights.reduce((a, b) => a + b, 0)
  const span = (o.x1 - o.x0 - 0.09) * o.w

  const edges: Edge[] = []
  const nodesByLevel: Node[][] = [level]
  let xCursor = o.w * (o.x0 + 0.09)

  for (let d = 0; d < levels; d++) {
    const gap = (span * weights[d]) / wsum
    xCursor += gap
    const next: Node[] = []
    for (let i = 0; i < level.length; i += 2) {
      const a = level[i]
      const b = level[i + 1] || level[i]
      let py = (a.y + b.y) / 2
      py += (o.h / 2 - py) * o.pull + jitter(o.h * 0.015)
      const p: Node = { x: xCursor + jitter(gap * 0.35), y: py, leaf: false }
      edges.push({ a, p, d }, { a: b, p, d })
      next.push(p)
    }
    level = next
    nodesByLevel.push(level)
  }
  const root = level[0]
  root.x = o.w * o.x1
  root.y = o.h / 2 + (root.y - o.h / 2) * 0.3

  return { edges, nodesByLevel, root, levels }
}

export type Lattice = ReturnType<typeof buildLattice>

/** progress ∈ [0,1]: levels fade in sequentially; the root check lands last. */
export function drawLattice(ctx: CanvasRenderingContext2D, o: LatticeOpts, lat: Lattice, progress: number) {
  const { ink, accent } = LATTICE_COLORS
  const { edges, nodesByLevel, root, levels } = lat
  const slice = 1 / (levels + 1)
  const levelAlpha = (d: number) => Math.max(0, Math.min(1, (progress - d * slice) / slice))

  ctx.clearRect(0, 0, o.w, o.h)

  for (const { a, p, d } of edges) {
    const reveal = levelAlpha(d)
    if (reveal === 0) continue
    const last = d >= levels - 2
    ctx.strokeStyle = a.leaf ? a.color! : last ? accent : ink
    ctx.globalAlpha = (a.leaf ? 0.34 : last ? 0.5 : 0.13 + d * 0.015) * reveal
    ctx.lineWidth = last ? o.s * 1.5 : o.s * (a.leaf ? 1.0 : 0.8)
    const mx = (a.x + p.x) / 2
    ctx.beginPath()
    ctx.moveTo(a.x, a.y)
    ctx.bezierCurveTo(mx, a.y, mx, p.y, p.x, p.y)
    ctx.stroke()
  }

  for (let d = 0; d < nodesByLevel.length; d++) {
    const reveal = levelAlpha(Math.max(0, d - 1))
    if (reveal === 0) continue
    for (const n of nodesByLevel[d]) {
      if (n === root) continue
      ctx.beginPath()
      if (n.leaf) {
        ctx.fillStyle = n.color!
        ctx.globalAlpha = 0.85 * reveal
        ctx.arc(n.x, n.y, o.s * 2.4, 0, 7)
      } else if (d >= nodesByLevel.length - 3) {
        ctx.fillStyle = accent
        ctx.globalAlpha = 0.75 * reveal
        ctx.arc(n.x, n.y, o.s * 2.2, 0, 7)
      } else {
        ctx.fillStyle = ink
        ctx.globalAlpha = 0.3 * reveal
        ctx.arc(n.x, n.y, o.s * 1.6, 0, 7)
      }
      ctx.fill()
    }
  }

  // root: solid accent disc with a white check, popping in at the end
  const rootReveal = levelAlpha(levels)
  if (rootReveal > 0) {
    const scale = o.rootCheck ? 0.6 + 0.4 * rootReveal : 1
    ctx.globalAlpha = rootReveal
    if (o.rootCheck) {
      const r = o.s * 13 * scale
      ctx.beginPath()
      ctx.fillStyle = accent
      ctx.arc(root.x, root.y, r, 0, 7)
      ctx.fill()
      ctx.strokeStyle = '#ffffff'
      ctx.lineWidth = o.s * 3.4 * scale
      ctx.lineCap = 'round'
      ctx.lineJoin = 'round'
      ctx.beginPath()
      ctx.moveTo(root.x - r * 0.42, root.y + r * 0.02)
      ctx.lineTo(root.x - r * 0.08, root.y + r * 0.36)
      ctx.lineTo(root.x + r * 0.46, root.y - r * 0.3)
      ctx.stroke()
    } else {
      ctx.beginPath()
      ctx.fillStyle = accent
      ctx.arc(root.x, root.y, o.s * 3.2, 0, 7)
      ctx.fill()
    }
  }
  ctx.globalAlpha = 1
}
