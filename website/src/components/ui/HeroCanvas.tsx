import { useEffect, useRef } from 'react'
import { buildLattice, drawLattice, type LatticeOpts } from '../../lib/lattice'

/**
 * Animated proof-lattice behind the hero: draws itself in left to right on
 * load (storytelling: many pieces of code aggregating into one verified root).
 * Collapses to the finished frame under prefers-reduced-motion.
 */
export default function HeroCanvas({ className = '' }: { className?: string }) {
  const ref = useRef<HTMLCanvasElement>(null)

  useEffect(() => {
    const canvas = ref.current
    if (!canvas) return
    const ctx = canvas.getContext('2d')
    if (!ctx) return

    let raf = 0
    const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches

    const setup = () => {
      const rect = canvas.getBoundingClientRect()
      const dpr = Math.min(window.devicePixelRatio || 1, 2)
      canvas.width = Math.round(rect.width * dpr)
      canvas.height = Math.round(rect.height * dpr)
      const opts: LatticeOpts = {
        w: canvas.width,
        h: canvas.height,
        seed: 20260706,
        leaves: rect.width < 640 ? 40 : 88,
        x0: 0.02,
        x1: 0.965,
        pull: 0.16,
        s: dpr,
        rootCheck: true,
      }
      return { opts, lattice: buildLattice(opts) }
    }

    let { opts, lattice } = setup()

    if (reduce) {
      drawLattice(ctx, opts, lattice, 1)
    } else {
      const t0 = performance.now()
      const DURATION = 2400
      const tick = (now: number) => {
        const t = Math.min(1, (now - t0) / DURATION)
        // ease-out so the root check settles gently
        drawLattice(ctx, opts, lattice, 1 - Math.pow(1 - t, 2.2))
        if (t < 1) raf = requestAnimationFrame(tick)
      }
      raf = requestAnimationFrame(tick)
    }

    let firstObserve = true
    const ro = new ResizeObserver(() => {
      if (firstObserve) {
        firstObserve = false // observe() fires once immediately; don't kill the intro
        return
      }
      cancelAnimationFrame(raf)
      ;({ opts, lattice } = setup())
      drawLattice(ctx, opts, lattice, 1)
    })
    ro.observe(canvas)

    return () => {
      cancelAnimationFrame(raf)
      ro.disconnect()
    }
  }, [])

  return <canvas ref={ref} aria-hidden="true" className={className} />
}
