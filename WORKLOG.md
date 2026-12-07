# WORKLOG

Dated log of notable changes and decisions. Newest entry on top.

## 2026-12-06

- **Project website added under `website/`** (Vite + React + TypeScript + Tailwind v4). Two pages from one build: the overview at `/` and the leaderboard at `/leaderboard/`. Inventory lives in `src/data/instances.ts`, results in `src/data/results.json`. See `website/README.md`.
- **The website reports eval set v1.1** (the camera-ready evaluation): `verdict` has 87 APIs / 117 specs and `verified_ironkv` 133 / 239, so the suite totals 43 / 909 / 2,920. Top result is GPT-5.5 (xhigh) at 24 code-and-proof / 22 proof-only; 12 instances resist every run. Costs match the paper's cost table. The version is shown on the leaderboard pages and the benchmark table.
