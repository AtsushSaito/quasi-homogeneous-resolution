# Lean formalisation: isolated quasi-homogeneous singularities

Status: **draft**. Every statement below has a Lean proof accepted by the Lean kernel, but the
statements themselves (the files under `QHKernels/Spec/`) have not yet been reviewed by a human,
except `QHKernels/Spec.lean`. By the rules of this project (`CLAUDE.md`) nothing here is called
"verified" until that review is done and `scripts/verify.sh --strict` passes in CI on `main`.

The Lean code (about 55,000 lines, 300 modules) was written by AI agents (Claude). Goals, rules and
the acceptance gate were set by a human. See "How AI was used" below.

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
4. **Examples** (`QHKernels/Spec/Examples.lean`, `QHKernels/Spec/ExamplesRational.lean`).

   | singularity | condition on `k` | `H^i(X′, O)`, `i > 0` |
   |---|---|---|
   | `xy = z²` (A₁) | any field | all vanish |
   | `x² + y³ + z⁵` (E₈), `d = 30 < 31` | 2, 3, 5 invertible | all vanish |
   | `x³ + y³ + z³`, `d = 3 = Σw` | 3 invertible | not all vanish |
   | `x² + y³ + z⁷`, `d = 42 ≥ 41` | 2, 3, 7 invertible | not all vanish |

Cohomology means Mathlib's sheaf cohomology (`Sheaf.H'`) of the underlying abelian sheaf on the
whole of `X′`. `ω` is the sheafification of `U ↦ ⋀^D Ω_{Γ(U)/k}` (`QHKernels/Omega/Defs.lean`).

## What is *not* stated

- "`R` has rational singularities". Statements 2 and 3 are about the one resolution `X′` that is
  constructed. Independence of the resolution, `π_*O = O`, and the identification with
  `R^iπ_*` are standard facts that are not formalised here.
- The `ω` side for rings that are not hypersurfaces (work in progress).
- Comparison of the Čech complexes used on the `R` side with Mathlib's `localCohomology`.
- Projectivity of `π`, the structure of the exceptional locus, minimality, equivariance.
- Two propositions in the statement files have no proof: `ReesStartCechDegreeZero` is **false**
  for infinite index sets (a corrected version `ReesStartCechDegreeZeroFinite` is proved), and
  `RouteCReachOmegaCechIff` is not yet proved under that name.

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

A reader who wants to check *what* is claimed needs about 300 lines:

1. `QHKernels/Spec/StatementM.lean` — `puncturedSpec`, `QHSetting`, the resolution statements.
2. `QHKernels/Spec/SchemeCoh.lean` — `structureModule`, `CohomologyVanishesOn`.
3. `QHKernels/Omega/Defs.lean` — `Omega.canonicalModule`.
4. `QHKernels/Spec/RationalO.lean` — `RouteCTheoremO`, `HypersurfaceRationalO`.
5. `QHKernels/Spec/RationalOmega.lean` — `HypersurfaceRationalOmega`, `HypersurfaceRationalBoth`.

`Smooth`, `IsProper`, `BirationalOver`, `Proj`, `Spec` are Mathlib's.

## Map of the library

"Route C" is the name of the construction: starting from `R[s]`, repeat the operation
`A ↦ A″` (a weighted extended Rees algebra along the fixed locus of a cyclic stabiliser) on
multigraded rings until the torus action is free, then take `Proj` of a ray subring.

| directory under `QHKernels/` | content |
|---|---|
| `Spec.lean`, `Spec/` | all statements (`def X : Prop`) |
| `RouteC/` | the resolution: units, free quotients, the step, weighted Rees algebras, termination |
| `SchemeCoh/`, `ProjCoh/` | sheaf cohomology, Čech criterion, cohomology of `Proj` |
| `CechRees/` | Čech complexes of localisations; invariance under one step ("Lemma K") |
| `GradedCech/`, `GradedDuality/` | graded local cohomology of polynomial rings and hypersurfaces |
| `RationalO/` | statement 2 and the structure-sheaf half of statement 3 |
| `Omega/` | Kähler differentials and the canonical sheaf |
| `RationalOmega/`, `RationalOmega2/` … `RationalOmega5/` | the `ω` half of statement 3 |
| `Examples/`, `ExamplesRational/` | the examples |
| `Witness/` | non-vacuity witnesses |
| `StackyFan/`, `SemiQH.lean`, `Rees.lean`, `Solution.lean` | earlier, independent results |

Directory names such as `RationalOmega2` … `5` and file prefixes `M2`, `M5` record the order of
work, not the content; a re-organisation by content is planned.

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
