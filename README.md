# Erdős 291 — scope scaffold (expansion scan, 2026-12-07)

## Problem (erdosproblems.com/291)

`L_n = lcm(1..n)`, `a_n` defined by `∑_{k≤n} 1/k = a_n / L_n`.
Does `(a_n, L_n) = 1` and `(a_n, L_n) > 1` both occur infinitely often?

## Status (verified firsthand 2026-12-08)

- **parts.ii (`gcd > 1` infinitely often) — solved, proof known.**
  Steinerberger's observation on the problem page: any `n` beginning
  with `2` in base `3` has `3 ∣ (a_n, L_n)`. The fc file
  (`FormalConjectures/ErdosProblems/291.lean`, local clone at
  fc commit `599cfdfc`, `git fetch` + diff vs `origin/main` empty on
  2026-12-08) still carries `parts.ii` as a `sorry` — **not yet proved
  in fc**. BUT an open PR already proves it:
  - **fc PR #8217** (laughingbear, 2026-11-23, open, mergeable, state
    `blocked`): proves `parts.ii` in ~30 lines via `n = 2·3^k`,
    `lake --wfail build` passes per the author, axioms
    `[propext, Classical.choice, Quot.sound]`. Fixes fc issue #8216
    (open, unassigned).
  - So the remaining fc work on parts.ii is **review/merge of #8217**,
    not a new proof. Any fresh proof here duplicates it.
- **steinerberger_generalization — solved AND already formalized.**
  Wilms (Alexander Wilms, `8xp4jtb47i5h/erdos291-lean`) proved the full
  iff criterion in Lean: Palomar entry **PALOMAR-2026-11-28-000053**
  (registered 2026-11-28, commit `15c8d6a0`), 0 sorries,
  comparator-confirmed, replayed through Lean's kernel and the
  independent nanoda kernel. The fc variant is still a `sorry`; the
  remaining fc work is linking that Palomar entry as `formal_proof`
  (per the fc AGENTS.md rule for `research solved` problems) and
  removing the sorry — a linking step, not new mathematics.
- **parts.i (`gcd = 1` infinitely often) — open.** Do not touch; the
  Shiu heuristic is unproved and Wu–Yan is conditional on Schanuel.
- Docstring caveat (flagged by Wilms' formalization.yaml, verified
  against the fc file): the fc docstring's claim that leading digit
  `p − 1` forces `p ∣ (a_n, L_n)` **fails for `p = 2`**, and it states
  the congruence `a_n ≡ H_k (mod p)` without the factor `L_n / q`.
  The `p = 3` case used for parts.ii is unaffected.

## Novelty verdict

**Formalization of a known result, zero new mathematics.** Steinerberger's
observation (problem page) + the `n = 2·3^k` specialization. This
scaffold is a re-derivation for the record and a build check; it claims
nothing new. If #8217 merges, this scaffold is moot for parts.ii.

## What this scaffold contains

- `Challenge.lean` — the exact fc statement (defs `L`, `a`, `parts.ii`,
  `steinerberger_generalization`), sorry-marked, copied verbatim from fc.
- `Solution.lean` — the proof. First lemma: the leading-digit
  congruence lemma (mod-`p` reduction of `a_n`, stated in `ZMod p`,
  proof `sorry` — Wilms' Palomar entry already proves the full
  criterion, so duplicating it here is out of scope). Then `parts.ii`,
  proved from scratch via `n = 2·3^k` (Steinerberger's argument;
  structure necessarily parallels PR #8217's public proof — cited,
  not copied verbatim).
- `formalization.yaml` — draft Palomar-style metadata.

## Shippable form

- parts.ii: fc PR (issue #8216) — **already exists as #8217**; needs
  review/merge, not a new PR.
- steinerberger_generalization: link Wilms' Palomar entry
  PALOMAR-2026-11-28-000053 as `formal_proof` in fc and drop the sorry.

## Build status

See `BUILD.md` (written 2026-12-08). TL;DR: **written, not Lean-checked.**
Cell starved: ~8 concurrent Lean jobs share ~1.5 CPUs with disk/cache
thrashing (each Lean process reads ~3–4 GB of oleans, ~2.5% CPU share).
`lake build` (90-min timeout, until ~06:01 CST) and a narrow-import
scratch check (`/tmp/291_check.lean`, same 90-min window) are both still
running detached; logs `/tmp/lake291.log`, `/tmp/291_check.log`.
Do NOT claim a verified build until one of them goes green.
