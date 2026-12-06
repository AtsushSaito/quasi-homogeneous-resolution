# Journal (append-only)

One entry per run: date, task ID, what was tried, what passed (`verify.sh` output line), what failed,
what the next run should do.  Failures are recorded as failures.

## 2026-12-06 — setup
Scaffold created (Spec, Solution, verify.sh, roadmap, queue).  Nothing compiled end to end yet:
the drafting session could not reach the Mathlib cache.  K1–K6 unverified.

## 2026-12-06 — T024, T009 (autonomous run)
Note docs/notes-ja/bergh-isomorphism-2026-12-06.md (subagent, arXiv PDFs).  Bergh's main theorem has
no "isomorphism where the stabiliser is trivial" clause (v1 Thm 1.2 p.3).  AQS 2507.01232v3 Thm 5.1
p.14 states it, without proof, citing Bergh Thm 1.1 (divisorialification), not Thm 1.2.  Inference
(not in a source): trivial stabiliser ⇒ all of Bergh's invariants vanish ⇒ Algorithm E's centres avoid
such points, provided the combined invariant compares the independence index first (Prop 6.11 not
read).  T024 done; T009 blocked on that point; new task T032.  No Lean file touched.
