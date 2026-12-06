# Journal (append-only)

One entry per run: date, task ID, what was tried, what passed (`verify.sh` output line), what failed,
what the next run should do.  Failures are recorded as failures.

## 2026-12-06 — setup
Scaffold created (Spec, Solution, verify.sh, roadmap, queue).  Nothing compiled end to end yet:
the drafting session could not reach the Mathlib cache.  K1–K6 unverified.

## 2026-12-06 — T020, T021, T022 (autonomous run; no human check, per the human's instruction)
T020: scripts/deg_search.m2, p = 2, 3, 5, weights ≤ 6, degree ≤ 24, biased to p | d or p | w_i
(sparse random, faces x^{ap}+y^{bp}, z^p + z g + h).  (A4) and degenerate (qhReport's closed-orthant
test): 113 / 136 / 65.  Route 1 (qhVerify) on all 314: CONFIRM 314, no TORIC-FAIL, no ERROR.
T021: scripts/deg_coordchange.m2, all graded coordinate changes over F_p (exhaustive when the group
has ≤ 3000 tuples) and 3000 sampled over F_{p^2}.  Not made non-degenerate: p = 2 only — 6 over F_2,
3 over F_4 (exhaustive) + 1 not found in the F_4 sample.
T022: for those 4, the degenerate face is a compact edge on a coordinate plane ((x^5+y^2)^2 type);
graded changes restrict to scalings on that plane, so they stay degenerate over F̄_2 (hand argument
in the note, instead of the elimination with generic coefficients the task suggested).  Route 1
CONFIRM and route 2 (berghArms) OK for all 4.  No example with route 1 failing and route 2 succeeding.
Limits: only graded coordinate changes; only the search range above; "not found" ≠ "none".
No Lean file touched, so verify.sh was not rerun on this branch.

## 2026-12-06 — T029 (autonomous run)
Literature note docs/notes-ja/toric-limits-2026-12-06.md, written by a subagent from arXiv PDFs it
downloaded (page numbers are arXiv-version pages).  Read: 2202.10874 (AGM: perfect field, Def 1.2
closed-cone non-degeneracy, Thm 1.3 needs a subdivision compatible with the Gröbner fan), 2110.11276
(dFGPM: curves, any char, re-embedding), 1401.5204, 1208.3173 (Tevelev, char 0 projective), 0711.2833
(plane branch non-degenerate iff ≤ 1 characteristic pair, over C), 1511.03907, Goldin–Teissier preprint.
Not read (marked 未読): Varchenko, Khovanskii, Kouchnirenko, Oka; Math. Ann. volume of dFGPM unchecked.
Open as stated in the sources: local, higher-dimensional, char p version of Teissier's question.
No Lean file touched.
