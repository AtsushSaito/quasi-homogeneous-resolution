# Lean formalisation: isolated quasi-homogeneous singularities

Status: **draft**. Every statement below has a Lean proof accepted by the Lean kernel, but the
statements themselves (the files under `QHKernels/Spec/`) have not yet been reviewed by a human,
except `QHKernels/Spec.lean`. By the rules of this project (`CLAUDE.md`) nothing here is called
"verified" until that review is done and `scripts/verify.sh --strict` passes in CI on `main`.

The Lean code (about 69,000 lines, 353 modules) was written by AI agents (Claude). Goals, rules and
the acceptance gate were set by a human. See "How AI was used" below.

**Start here:** `QHKernels/Spec/Main.lean` lists the headline statements; `ARCHITECTURE.md` explains
how the library is organised.

## What is stated and proved

Setting. `k` is a field of any characteristic. `R` is a finitely generated `ℕ`-graded `k`-algebra
which is a domain, with `R₀ = k`, and whose punctured spectrum `Spec R ∖ {vertex}` is smooth over
`k` ("isolated quasi-homogeneous singularity"; `Spec.QHSetting`).

1. **Resolution** (`Spec.StatementMSchemeIsoOffVertex`, in `QHKernels/Spec/StatementM.lean`).
   There is a scheme `X′`, smooth over `k`, and a proper birational morphism `π : X′ → Spec R`
   which is an isomorphism over the punctured spectrum. No restriction on the characteristic, the
   weights or the dimension.
2. **Cohomology of the structure sheaf** (`Spec.RouteCTheoremO`, `QHKernels/Spec/RationalO.lean`).
   For the `X′` constructed in 1 and every `i ≥ 0`:
   `H^{i+1}(X′, O) = 0` if and only if the graded Čech complex computing `H^{i+2}_m(R)` is exact
   in all degrees `n ≥ 0`.
3. **Hypersurfaces** (`Spec.HypersurfaceRationalBoth`, `QHKernels/Spec/RationalOmega.lean`).
   Let `R = k[x₁,…,x_N]/(f)`, `N ≥ 3`, `f` weighted homogeneous of degree `d` for weights `wᵢ > 0`.
   Then there is one resolution `X′` as in 1 such that
   - `H^i(X′, O) = 0` for all `i > 0` if and only if `d < Σ wᵢ`, and
   - `H^i(X′, ω) = 0` for all `i > 0`, where `ω = ⋀^{N−1} Ω_{X′/k}`
     (vanishing of Grauert–Riemenschneider type, in every characteristic).
4. **General rings, `ω` side** (`Spec.RouteCTheoremOmega`, `Spec.GeneralRationalBoth`,
   `QHKernels/Spec/GeneralOmega.lean`). For the same `X′` and every `i ≥ 0`:
   `H^{i+1}(X′, ω) = 0` if and only if the graded Čech complex of `⋀^D Ω_{R/k}` is exact at
   position `i+2` in all degrees `n > 0`. (`D` enters only through the hypothesis that
   `⋀^{D+1} Ω` is supported at the vertex, `Spec.PuncturedTopTorsion`.)
5. **Bridge to `R`** (`Spec.OmegaCechDuality`, `Spec.GorensteinTypeRationalBoth`,
   `Spec.CMGorensteinTypeRational`, `QHKernels/Spec/OmegaDuality.lean`). If a homogeneous
   `ρ : ⋀^D Ω_{R/k} → R` shifts degrees by `a` and becomes an isomorphism after inverting each
   generator, then at Čech positions `p ≥ 2` the `ω`-complex in degree `n` is exact iff the
   `R`-complex in degree `n + a` is. Hence: `H^{i+1}(X′, ω) = 0` iff the `R`-complex is exact at
   `i+2` in degrees `n > a`; and under four explicit Cohen–Macaulay-type exactness hypotheses,
   all `H^i(X′, ω)`, `i > 0`, vanish and all `H^i(X′, O)`, `i > 0`, vanish iff `a < 0`.
6. **Complete intersections** (`Spec.CompleteIntersectionRationalBoth`,
   `QHKernels/Spec/CompleteIntersection.lean`, `QHKernels/Spec/OmegaDualityCI.lean`).
   `R = k[x₁,…,x_N]/(f₁,…,f_c)`, `f` a weakly regular sequence of degrees `dⱼ`: there is one `X′`
   with `H^i(X′, O) = 0` for all `i > 0` iff `Σ dⱼ < Σ wᵢ`, and `H^i(X′, ω) = 0` for all `i > 0`.
   `ρ` is built from bordered Jacobian minors; a Jacobian criterion is part of the development.
7. **Examples** (`QHKernels/Spec/Examples.lean`, `QHKernels/Spec/ExamplesRational.lean`,
   `QHKernels/Spec/Tests.lean`; e.g. `Spec.E8AnyFieldBoth`: `x² + y³ + z⁵` over *every* field,
   including characteristic 2, 3, 5, both sides vanish).

   | singularity | condition on `k` | `H^i(X′, O)`, `i > 0` |
   |---|---|---|
   | `xy = z²` (A₁) | any field | all vanish |
   | `x² + y³ + z⁵` (E₈), `d = 30 < 31` | 2, 3, 5 invertible | all vanish |
   | `x³ + y³ + z³`, `d = 3 = Σw` | 3 invertible | not all vanish |
   | `x² + y³ + z⁷`, `d = 42 ≥ 41` | 2, 3, 7 invertible | not all vanish |

Cohomology means Mathlib's sheaf cohomology (`Sheaf.H'`) of the underlying abelian sheaf on the
whole of `X′`. `ω` is the sheafification of `U ↦ ⋀^D Ω_{Γ(U)/k}` (`QHKernels/Spec/OmegaDefs.lean`).

## What is *not* stated

- "`R` has rational singularities". Statements 2 and 3 are about the one resolution `X′` that is
  constructed. Independence of the resolution, `π_*O = O`, and the identification with
  `R^iπ_*` are standard facts that are not formalised here. Over a *perfect* field,
  Chatzistamatiou–Rülling (arXiv:0911.3599, Theorem 1) show that `R^iπ_*O` and `R^iπ_*ω` do not
  depend on the resolution; over an imperfect field this is open (their 4.4.1).
- A version of statement 5 without `ρ` (graded duality for non-Gorenstein rings).
- A closed example with `c ≥ 2` in statement 6: `Spec/OmegaDualityExample.lean` (two quadrics)
  is only partly proved (`TwoQuadricsRegular`, `TwoQuadricsPuncturedOmegaCech`,
  `TwoQuadricsRationalBoth` have no proof).
- Comparison of the Čech complexes used on the `R` side with Mathlib's `localCohomology`.
- Projectivity of `π`, the structure of the exceptional locus, minimality, equivariance.
- Three propositions in the statement files have no proof: `ReesStartCechDegreeZero` is **false**
  for infinite index sets (a corrected version `ReesStartCechDegreeZeroFinite` has a proof draft),
  and two parts of the two-quadrics example (see above).

## How to check it yourself

Requirements: [elan](https://github.com/leanprover/elan). The toolchain and the Mathlib commit are
pinned (`lean-toolchain`, `lake-manifest.json`); do not run `lake update`.

```sh
cd lean
lake exe cache get        # prebuilt Mathlib
sh scripts/verify.sh      # the gate, draft mode
```

The last line should read `DRAFT PASS: <n> targets (not yet 'verified': spec review pending)`.
The gate

0. checks that all dependencies are at their pinned revisions;
1. checks that statement files contain statements only (no proofs, no notation, no macros);
2. rejects `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`;
3. builds everything with warnings as errors;
4. for each line `theorem proposition` of `targets.txt`, checks that the theorem has exactly the
   type of the proposition;
5. checks that each such theorem depends only on `propext`, `Classical.choice`, `Quot.sound`;
6. replays every module with the independent checker `leanchecker`;
7. for each proposition that has hypotheses, checks a *non-vacuity witness* listed in
   `witnesses.txt`: a theorem exhibiting one concrete object that satisfies all the hypotheses at
   once (so that no theorem is true only because its hypotheses are contradictory).

## How to read the statements

A reader who wants to check *what* is claimed should start with `QHKernels/Spec/Main.lean`
(one page: the headline statements, where they are, what they mean), then read about 300 lines:

1. `QHKernels/Spec/StatementM.lean` — `puncturedSpec`, `QHSetting`, the resolution statements.
2. `QHKernels/Spec/SchemeCoh.lean` — `structureModule`, `CohomologyVanishesOn`.
3. `QHKernels/Spec/OmegaDefs.lean` — `Omega.canonicalModule`.
4. `QHKernels/Spec/RationalO.lean` — `RouteCTheoremO`, `HypersurfaceRationalO`.
5. `QHKernels/Spec/RationalOmega.lean` — `HypersurfaceRationalOmega`, `HypersurfaceRationalBoth`.
6. `QHKernels/Spec/GeneralOmega.lean`, `QHKernels/Spec/OmegaDuality.lean`,
   `QHKernels/Spec/CompleteIntersection.lean`, `QHKernels/Spec/OmegaDualityCI.lean` — the general
   statements 4–6.

A mathematical account, with references and the relation to known results, is in
`../paper/main.pdf` (draft).

`Smooth`, `IsProper`, `BirationalOver`, `Proj`, `Spec` are Mathlib's.

## Map of the library

"Route C" is the name of the construction: starting from `R[s]`, repeat the operation
`A ↦ A″` (a weighted extended Rees algebra along the fixed locus of a cyclic stabiliser) on
multigraded rings until the torus action is free, then take `Proj` of a ray subring.

| directory under `QHKernels/` | mathematical unit |
|---|---|
| `Spec/Main.lean` | **start here**: the seven headline statements, with file:line and paper theorem |
| `Spec.lean`, `Spec/` | all statements (`def X : Prop`), and the constructions they need (`Spec/OmegaDefs.lean`) |
| `Resolution/` | Theorem A: the construction of `X′` (units, free quotients, the step, weighted Rees algebras, termination) |
| `StructureSheaf/` | Theorem B: the `𝒪` side (start, step, chain, hypersurfaces) |
| `TopForms/` | Theorem C: the `ω` side — `Hypersurface/` (canonical module of a hypersurface), `ProjStart/` (Proj charts and the start), `StepRoot/` and `StepFine/` (one step of the construction), `Chain/` (assembly along the construction), `General/` (the general statement) |
| `Bridge/` | Theorem D and Corollary E (`ρ`, Gorenstein/CM type); for complete intersections the residue map `ρ` and the combined statement of Theorem F (`CIMain.lean`); the two-quadrics example |
| `CompleteIntersection/` | Theorem F, `𝒪` side: local cohomology of complete intersections |
| `Foundations/` | tools used by several units: `SchemeCoh/` (sheaf cohomology, Čech criterion), `ProjCoh/` (cohomology of `Proj`), `CechRees/` (Čech complexes of localisations, "Lemma K"), `GradedCech/`, `GradedDuality/` (graded local cohomology), `Differentials/` (Kähler differentials, exterior powers), `ProjProper.lean` |
| `Examples/` | `Basic/`, `Rational/` (the examples), `Tests/` (general theorems applied to concrete rings: E₈ in every characteristic, cones, one example traced through every step), `Independent/` (the same cohomology computed a second way from Mathlib only, Mayer–Vietoris) |
| `Witness/` | non-vacuity witnesses (one concrete object satisfying all hypotheses of a statement) |
| `Early/` | earlier results not used by the headline theorems (`StackyFan/`, `SemiQH.lean`, `Rees.lean`, `Solution.lean`: proofs of `Spec.lean`) |

Folders are named by mathematical unit (2026-12-12).  Namespaces were NOT renamed, so that the
theorem names in `targets.txt` stay valid: e.g. the files in `TopForms/StepFine/` declare
`QHKernels.RationalOmega5.*`, those in `Resolution/` declare `QHKernels.RouteC.*`.  See
`ARCHITECTURE.md` for the layers and the dependency rule.

## Trust base

- The Lean 4 kernel and the three standard axioms above.
- Mathlib's definitions of schemes, smoothness, properness, `Proj`, sheaf cohomology.
- The statement files. This is the part a human has to read; it is the main remaining risk.
- Independent audits by AI agents that were not shown the authors' reasoning
  (`AUDIT-2026-12-10.md`, `JOURNAL.md`): no critical or major discrepancy between the statements
  and the intended mathematics was found; the audits did not read the proofs line by line.
- Computer algebra cross-checks in Macaulay2 on explicit examples (`../scripts/`, `../results/`).

## How AI was used

The human owner fixed the target statements' intent, the rules in `CLAUDE.md` and the gate.
AI agents drafted the statements, wrote all proofs, wrote the witnesses and carried out the
audits. `JOURNAL.md` is the append-only log, including failures and corrections;
`targets.txt` and `witnesses.txt` are append-only.

## Known limitations

- Statements are drafts until reviewed (see the first paragraph).
- Several presentations of Čech complexes coexist, related by proved comparison statements.
- Some propositions carry hypotheses their proofs do not use.
- The paper arguments behind the formalisation (`../docs/notes-ja/`) are in Japanese and
  unrefereed. No claim of novelty is made.
