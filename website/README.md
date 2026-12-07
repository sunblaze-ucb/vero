# Vero website

Static site for the Vero benchmark, built with Vite + React + TypeScript + Tailwind v4.

```bash
pnpm install
pnpm dev            # dev server
pnpm build          # production build into dist/
pnpm preview        # serve the production build
```

Two pages ship from one build: the overview at `/` and the leaderboard at `/leaderboard/`.

Content:

- Benchmark inventory: `src/data/instances.ts`.
- Results (landing overview chart + the whole `/leaderboard/` page): `src/data/results.json`.
- Links and authors: `src/lib/site.ts`.
