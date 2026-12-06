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
