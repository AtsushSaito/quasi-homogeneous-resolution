# Journal (append-only)

One entry per run: date, task ID, what was tried, what passed (`verify.sh` output line), what failed,
what the next run should do.  Failures are recorded as failures.

## 2026-12-06 — setup
Scaffold created (Spec, Solution, verify.sh, roadmap, queue).  Nothing compiled end to end yet:
the drafting session could not reach the Mathlib cache.  K1–K6 unverified.

## 2026-12-06 — T001, T002 (and T003 by the human)
Environment: `lake exe cache get` (9176 files) and `lake build` with the pinned Mathlib; no `lake update`.

What failed first:
* `QHKernels/Spec.lean` did not compile: `Unknown identifier Field` (missing import).
* With the import added, `lake build --wfail` still failed: Mathlib is a module-system package, and a
  non-module file importing it gets a warning, which `--wfail` turns into an error.
  Fix (approved by the human): `module`, `public import …`, `@[expose] public section` in Spec.lean.
* `verify.sh` step 1 never compared the hash in spec.lock with the file's hash: with a wrong hash
  `--strict` printed PASS.  The human asked for the fix; one line added (`want` vs `have`).
  Re-tested: wrong hash → FAIL, right hash → PASS, Spec edited after review → FAIL.

T001 (proofs): one lemma name was wrong in the draft: `inv_eq_one₀` does not exist; `inv_eq_one`
(Mathlib/Algebra/Group/Basic.lean:463) does.  The other names in HANDOFF §2 exist as written.

T002 (statement audit, lean-statement-auditor run as a subagent): K1 faithful; K2–K6 weaker than
the paper.  K2/K3 only spoke of points with values in a field, so they could not tell μ_p from
the trivial group when p | r (e.g. 1+ε in F_2[ε]); K4 excluded s = 0; K5/K6 are trivial arithmetic
and their docstrings overclaimed.  The human chose to strengthen K2–K4:
* K2, K3: for every K-algebra A and every unit t ∈ Aˣ (functor of points, sees non-reduced μ_r).
* K4: commutative monoid M, unit t, any s ∈ M (s = 0 included).
* K5, K6: statements unchanged; docstrings and HANDOFF §4 now say what they do NOT state.
Re-audit: K1–K4 faithful, K5–K6 weaker (honestly labelled), no vacuous statement, targets.txt OK.
In Japanese, what each says:
* K1: モノイドで「t^a = 1 かつ t^b = 1」⇔「t^gcd(a,b) = 1」。
* K2: 体 K に値をとる点（座標 c_i、重み d_i）と任意の K 代数 A、単元 t ∈ Aˣ について、
  t が点を固定する ⇔ t^r = 1（r = c_i ≠ 0 の重みの gcd）。安定化群スキーム = μ_r の点の関手版。
* K3: 任意の K 代数 A で、単元 t が 0 でない s を固定（t⁻¹s = s）するなら t = 1。
* K4: 可換モノイドの作用で、単元 t と任意の s（0 を含む）に対し (t⁻¹s)·(t·u) = s·u。
* K5: ℤ/r の元はすべて −1 の整数倍（自明な算術）。
* K6: ℤ で d − a = n ⇔ n ≤ d かつ a = d − n（移項）。

T003: the human reviewed Spec.lean and approved it; at the human's request the agent wrote
`e7543262…  QHKernels/Spec.lean` into spec.lock.

verify.sh, last line (draft mode): `PASS: 6 targets, all spec files reviewed`
verify.sh --strict, local (not CI, so still "draft"): `PASS: 6 targets, all spec files reviewed`
Axioms: k4 none; k1, k2, k3, k5, k6 [propext, Classical.choice, Quot.sound].
Also: lean/ci/lean.yml copied to .github/workflows/lean.yml at the human's request.
Next run: after merge, check that `verify.sh --strict` passes in CI on main; then T004/T005.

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

## 2026-12-06 — T024, T009 (autonomous run)
Note docs/notes-ja/bergh-isomorphism-2026-12-06.md (subagent, arXiv PDFs).  Bergh's main theorem has
no "isomorphism where the stabiliser is trivial" clause (v1 Thm 1.2 p.3).  AQS 2507.01232v3 Thm 5.1
p.14 states it, without proof, citing Bergh Thm 1.1 (divisorialification), not Thm 1.2.  Inference
(not in a source): trivial stabiliser ⇒ all of Bergh's invariants vanish ⇒ Algorithm E's centres avoid
such points, provided the combined invariant compares the independence index first (Prop 6.11 not
read).  T024 done; T009 blocked on that point; new task T032.  No Lean file touched.
