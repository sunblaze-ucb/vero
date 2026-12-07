import Nav from './components/Nav'
import Hero from './components/Hero'
import Bento from './components/Bento'
import Leaderboard from './components/Leaderboard'
import Modes from './components/Modes'
import EvalFlow from './components/EvalFlow'
import Audit from './components/Audit'
import Anatomy from './components/Anatomy'
import Dataset from './components/Dataset'
import GettingStarted from './components/GettingStarted'
import Citation from './components/Citation'
import Footer from './components/Footer'

export default function App() {
  return (
    <>
      <Nav />
      <main>
        <Hero />
        <Bento />
        <Leaderboard />
        <Modes />
        <Anatomy />
        <EvalFlow />
        <Audit />
        <div aria-hidden="true" className="pointer-events-none mx-auto max-w-[1120px] select-none px-5 sm:px-8">
          <img
            src="/art-band.webp"
            alt=""
            className="h-[110px] w-full object-cover opacity-80 [mask-image:linear-gradient(to_bottom,transparent,black_35%,black_65%,transparent)]"
          />
        </div>
        <Dataset />
        <GettingStarted />
        <Citation />
      </main>
      <Footer />
    </>
  )
}
