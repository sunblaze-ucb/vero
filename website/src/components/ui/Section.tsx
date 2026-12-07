import type { ReactNode } from 'react'
import Reveal from './Reveal'

type Props = {
  id: string
  title: string
  intro?: ReactNode
  children: ReactNode
  className?: string
}

export default function Section({ id, title, intro, children, className = '' }: Props) {
  return (
    <section id={id} className={`mx-auto w-full max-w-[1120px] px-5 py-16 sm:px-8 md:py-20 ${className}`}>
      <div className="mx-auto max-w-[44rem] text-center">
        <h2 className="text-[28px] font-semibold leading-tight tracking-tight text-ink md:text-[34px] [text-wrap:balance]">
          {title}
        </h2>
        {intro && <div className="mt-4 text-[16px] leading-[1.65] text-muted [text-wrap:pretty]">{intro}</div>}
      </div>
      <Reveal className="mt-10">{children}</Reveal>
    </section>
  )
}
