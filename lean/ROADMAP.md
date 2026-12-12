# Formalization roadmap: Statement M in Lean 4

Goal: a Lean 4 + Mathlib proof of Statement M (docs/MATH.md), with nothing assumed beyond Mathlib
and the three standard axioms.  This is a multi-month project.  Mathlib (checked 2026-12-05) has
schemes, smooth and proper morphisms, Proj, group schemes, fibered categories and descent; it has
**no algebraic spaces, no algebraic stacks, no coarse spaces, no blow-ups**.

Order of work: statements first, proofs second.  A phase is "done" only when
`sh lean/scripts/verify.sh --strict` passes in CI on main for its targets.

| Phase | Content | Depends on | Exit criterion |
|---|---|---|---|
| P0 | Kernel lemmas K1–K6 (pure algebra) | Mathlib | K1–K6 in targets.txt, Spec reviewed |
| P1 | Survey: for each notion in docs/MATH.md §3 (steps 1–6), what Mathlib has, what is missing, candidate definitions.  Output: lean/SURVEY.md | — | human accepts the survey |
| P2 | The graded-ring side with schemes only: extended Rees algebra `B`, `Proj B≥0 → Spec R` proper, isomorphism over `X∖{v}`, `B_n ≅ R_{≥n}` | P0 | targets proved |
| P3 | Statement of M using schemes where possible.  Decide (human): state `X~` as an algebraic space (needs P4) or prove a scheme version | P1 | Spec file reviewed and locked |
| P4 | Definitions: algebraic spaces, algebraic stacks, quotient stacks `[U/G]`, inertia, tame, coarse space.  Upstream to Mathlib where possible | P1 | Defs reviewed and locked |
| P5 | Keel–Mori (existence of coarse space for finite inertia), AOV tame ⇔ linearly reductive stabilisers | P4 | targets proved |
| P6 | Bergh: standard pairs, stacky blow-ups, root stacks, conormal invariants, Algorithms A–E, Theorem 1.2 | P4, P5 | targets proved |
| P7 | Assemble Statement M; add lean4checker and Comparator to the gate | P2, P3, P5, P6 | Comparator accepts M against the reviewed statement |

Shortcuts considered and their status:
* **Conditional theorem** ("if Bergh's Theorem 1.2 holds for Y then M"): allowed as an intermediate
  target only if the hypothesis is an explicit argument of the theorem and the name ends in
  `_assuming_bergh`.  It is never reported as a proof of M.
* **Toric-only route** (Bergh's Algorithms A/B on fans are pure combinatorics): a good early
  sub-project inside P6, and it connects to the Macaulay2 package; it does not prove M by itself.

Human decisions needed (agents stop and ask; they do not decide):
1. Every change to a reviewed spec/definition file, and every new line in spec.lock.
2. The choice in P3 (algebraic space vs scheme version of M).
3. Whether a definition is upstreamed to Mathlib or kept local.

## Extensions beyond the quasi-homogeneous case (tasks tagged `ext`)

* **M′ (semi-quasi-homogeneous)**: f = f_d + terms of higher weighted degree, f_d satisfying (A4).
  Paper argument drafted 2026-12-06 (not reviewed, not checked by computation); expected to be a
  case of Włodarczyk's "almost homogeneous" theorem.  Tasks T010–T012.
* **R_0 not a field** (singular locus inside the fixed locus): not written down yet.  Task T013.
* Out of reach by this method: general singularities in characteristic p (open in dimension ≥ 4),
  "regular" instead of "smooth" over non-perfect fields, non-tame stabilisers.

## Applications of the resolution (tasks tagged `rat`)

Questions about the singularity answered through the resolution, not part of the Lean target:
* **Rationality**: conjectured criterion `d < Σ w_i` for hypersurfaces in every characteristic
  (a-invariant negative in general).  Sketch only, 2026-12-06; probably known (Flenner, Watanabe).
  Tasks T014–T016, T019.
* **Grauert–Riemenschneider vanishing**: conjectured equivalent to Kodaira-type vanishing on
  Proj R, hence automatic for Cohen–Macaulay R.  Sketch only.  Tasks T017–T018.
These are paper/Macaulay2 tasks; the rules of lean/CLAUDE.md about reporting failures and not
overstating results apply to them as well.
