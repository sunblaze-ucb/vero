import { useEffect, useRef } from 'react'

/** Counts a stat up on first view. Static under reduced motion. */
export default function CountUp({ value, className = '' }: { value: string; className?: string }) {
  const ref = useRef<HTMLSpanElement>(null)
  const target = parseInt(value.replace(/,/g, ''), 10)

  useEffect(() => {
    const el = ref.current
    if (!el) return
    if (window.matchMedia('(prefers-reduced-motion: reduce)').matches || !Number.isFinite(target)) {
      el.textContent = value
      return
    }
    let raf = 0
    const io = new IntersectionObserver(
      ([entry]) => {
        if (!entry.isIntersecting) return
        io.disconnect()
        const t0 = performance.now()
        const DURATION = 900
        const tick = (now: number) => {
          const t = Math.min(1, (now - t0) / DURATION)
          const eased = 1 - Math.pow(1 - t, 3)
          el.textContent = Math.round(target * eased).toLocaleString('en-US')
          if (t < 1) raf = requestAnimationFrame(tick)
          else el.textContent = value
        }
        raf = requestAnimationFrame(tick)
      },
      { threshold: 0.5 },
    )
    io.observe(el)
    return () => {
      io.disconnect()
      cancelAnimationFrame(raf)
    }
  }, [value, target])

  return (
    <span ref={ref} className={className}>
      {value}
    </span>
  )
}
