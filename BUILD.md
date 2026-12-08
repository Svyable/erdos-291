# Build log — Erdős 291 scaffold

Toolchain: `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`
(`lake update` + `lake exe cache get` completed 2026-12-08; 8,723 cached
files decompressed, no download needed).

## Attempts

1. First `lake build`: failed on syntax — doc comments (`/-!`, `/--`)
   placed before `module` / `import` commands. Fixed by moving `module`
   first and using plain `/- -/` header comments (same layout as the
   1204 scaffold).
2. Second `lake build` (timeout 1500s): killed after ~19 min — still on
   the first module (`Challenge.lean`, `import Mathlib`) because the cell
   is heavily contended (load ~12–13 on 4 CPUs, ~10 concurrent Lean
   processes from sibling agents). The process was genuinely working
   (13 min CPU, 2.6 GB read) but starved, not stuck.
3. Third `lake build` (timeout 5400s, detached, log `/tmp/lake291.log`):
   relaunched 2026-12-08 ~04:33 CST. **Status: STILL RUNNING as of
   05:01 CST** — `Challenge.lean` had only ~20s CPU after ~25 min wall
   (cell-wide disk/cache thrashing: each Lean process reads ~3–4 GB of
   oleans while RSS stays ~150 MB; ~8 concurrent Lean jobs share ~1.5
   CPUs). Timeout expires ~06:01 CST.
4. Narrow-import scratch check (`/tmp/291_check.lean`, same proofs,
   log `/tmp/291_check.log`): first run (timeout 1200s) killed at
   ~05:01 CST with only ~23s CPU after 15 min wall — never got past
   imports. **Relaunched detached 05:01 CST with a 5400s timeout.**
   This is the faster verdict path; the full build is authoritative.

## Status (2026-12-08 05:01 CST — final for this session)

- [ ] `lake build` green (all three modules) — RUNNING, check `/tmp/lake291.log`
- [ ] Scratch check green — RUNNING, check `/tmp/291_check.log`
- [ ] `#print axioms Erdos291.erdos_291.parts.ii_proof` = standard axioms only

## If the build does not finish on this cell

The proof in `Solution.lean` is a fresh write-up of Steinerberger's
public `n = 2·3^k` argument, whose structure necessarily parallels fc
PR #8217 (laughingbear) — that PR is reported by its author to pass
`lake --wfail build` with axioms `[propext, Classical.choice,
Quot.sound]`. Until this scaffold's own build completes, treat
`parts.ii_proof` as **written, not Lean-checked**; CI on a future PR is
the checker. Do NOT claim a verified build.
