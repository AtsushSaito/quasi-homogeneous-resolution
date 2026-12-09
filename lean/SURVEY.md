# SURVEY — what the pinned Mathlib has for docs/MATH.md §3

STATUS 2026-12-09: drafted by AI (task T004), unreviewed.  Not accepted by a human yet (ROADMAP P1
exit criterion).

How this was made.  Mathlib commit `913696b210883bcac87e56594fe0dc6822048c1a` (lean/lake-manifest.json),
toolchain `leanprover/lean4:v4.37.0-rc2`.  Every declaration name and path below was found by `grep`
in `lean/.lake/packages/mathlib/Mathlib/` on 2026-12-09 (paths are relative to that directory;
`file:line` is the line of the declaration).  "Not found" means: the listed regular expressions had
no hit in any `*.lean` file of that directory.  It does not mean that no equivalent exists under a
name I did not think of, and nothing outside Mathlib (other libraries, open pull requests) was
searched.  I read declaration headers and module docstrings, not the proofs; I did not check that
each declaration means exactly what the paper notion means beyond what its docstring says.

## 0. Summary

| Area | Mathlib | Verdict |
|---|---|---|
| Schemes, `Spec`, `Proj`, open subschemes, fibre products | present | usable now |
| Morphisms: smooth, étale, proper, finite, birational | present | usable now |
| `Proj 𝒜 → Spec 𝒜₀` proper | present (instance) | usable now |
| Graded rings, homogeneous ideals, weighted homogeneous polynomials | present | usable now |
| Rees algebra of a filtration / extended Rees algebra | only `reesAlgebra I` for one ideal | small local definition needed |
| Group schemes (`GrpObj` in `Over S`), Hopf algebras, `𝔾ₘ` as a Hopf algebra, diagonalizable Hopf algebras | present | usable; `μ_r`, actions on schemes, stabilisers missing |
| Stacks as pseudofunctors with descent (`IsStack`) | present (categorical) | no algebraic-geometry layer on top |
| Algebraic spaces, algebraic stacks, quotient stacks, inertia, tame, coarse space, Keel–Mori | not found | blocks steps 1–5 as written |
| Blow-ups, weighted/stacky blow-ups, root stacks, destackification | not found | blocks step 5 |
| Toric varieties, fans, stacky fans | not found (convex cones and faces exist) | blocks step 4 as written, and T008 |
| Continued fractions | present (`GenContFract`) | Hirzebruch–Jung form (`a - 1/b`) not found |

Consequence for Statement M: with schemes only, the hypotheses of M and a conclusion with `X~` a
scheme can be stated today (lean/QHKernels/Spec/StatementM.lean).  M as written (`X~` an algebraic
space) cannot, and none of steps 1, 2 (as a statement about a stack), 3, 5 of §3 can be stated.

## 1. Setting (§1) and step 1 — smooth quotient stack `[((X∖{v}) × 𝔸¹)/𝔾ₘ]`

Has:
* Graded rings: `GradedRing` `RingTheory/GradedAlgebra/Basic.lean:64`, `GradedAlgebra` (abbrev) `:167`,
  `GradedRing.proj` `:97`.  Irrelevant ideal: `HomogeneousIdeal.irrelevant`
  `RingTheory/GradedAlgebra/Homogeneous/Ideal.lean:582`.
  Finite generation by homogeneous elements: `GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero`
  `RingTheory/GradedAlgebra/FiniteType.lean:45`.
* Weighted homogeneous polynomials: `MvPolynomial.IsWeightedHomogeneous`
  `RingTheory/MvPolynomial/WeightedHomogeneous.lean:120`, `weightedHomogeneousSubmodule` `:126`;
  Euler identity `IsWeightedHomogeneous.sum_weight_X_mul_pderiv` `RingTheory/MvPolynomial/EulerIdentity.lean:61`.
* Schemes: `AlgebraicGeometry.Spec`, open subschemes `Scheme.Opens.ι` (`AlgebraicGeometry/Restrict.lean:51`),
  restriction of a morphism `f ∣_ U` (`morphismRestrict`, `Restrict.lean:576`, notation `:580`),
  `HasPullbacks Scheme` (`AlgebraicGeometry/Pullbacks.lean:480`), affine space `AffineSpace` `𝔸(n; S)`
  (`AlgebraicGeometry/AffineSpace.lean:42`).
* Smooth morphisms: `AlgebraicGeometry.Smooth` `AlgebraicGeometry/Morphisms/Smooth.lean:58`,
  `SmoothOfRelativeDimension` `:126`, `Scheme.Hom.smoothLocus` `:299`; ring side in `RingTheory/Smooth/`
  (`Algebra.IsStandardSmooth` `RingTheory/Smooth/StandardSmooth.lean:72`).  So **(A4) can be stated**
  (done in `Spec/StatementM.lean`, `QHSetting`).
* Group schemes: `GrpObj` `CategoryTheory/Monoidal/Grp.lean:43` applied to `Over S`;
  `Spec` of a Hopf algebra is a group scheme: `instGrpObjSpecAsOverSpec` `AlgebraicGeometry/Group/Affine.lean:254`,
  functor `hopfSpec` `:177`.  Laurent polynomials are a Hopf algebra: `LaurentPolynomial.instHopfAlgebra`
  `RingTheory/HopfAlgebra/MonoidAlgebra.lean:68` (its docstring says this is `𝔾ₘ/R`).
  A group scheme over a field that is geometrically reduced and locally of finite type is smooth:
  `smooth_of_grpObj` `AlgebraicGeometry/Group/Smooth.lean:63`.
* Stacks, categorical: `Pseudofunctor.IsPrestack` `CategoryTheory/Sites/Descent/IsPrestack.lean:159`,
  `Pseudofunctor.IsStack` `CategoryTheory/Sites/Descent/IsStack.lean:49` (pseudofunctors
  `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`; the docstring says fibres are not required to be groupoids);
  fibered categories `Functor.IsFibered` `CategoryTheory/FiberedCategory/Fibered.lean:64`;
  topologies on `Scheme`: `zariskiTopology` `AlgebraicGeometry/Sites/BigZariski.lean:54`,
  `etaleTopology` `AlgebraicGeometry/Sites/Etale.lean:41`, `fppfTopology`, `fpqcTopology`
  `AlgebraicGeometry/Sites/Fpqc.lean:53, :75`.

Missing (regex → hits):
* `AlgebraicSpace|[Aa]lgebraic space` → 0 files.  `AlgebraicStack|[Aa]lgebraic stack` → 0 files.
  `[Qq]uotient stack` → 0 files.
* A named scheme `𝔾ₘ` (`Gm|𝔾ₘ` hits only the formal group law `RingTheory/FormalGroup/Basic.lean:161`
  and the docstring above).  It can be written as `Spec` of `R[T;T⁻¹]` with the existing instance.
* Action of a group scheme on a scheme: `ModObj` exists (`CategoryTheory/Monoidal/Mod.lean:62`) but
  `grep -l "ModObj|MulAction" AlgebraicGeometry/` hits only elliptic-curve files; no action of a group
  scheme on a scheme, no torsors of group schemes (`CategoryTheory/Sites/NonabelianCohomology/H1.lean`
  defines `H^1` of a presheaf of groups on a family of objects; its docstring marks the sheaf version TODO).
* "Smooth algebraic stack": nothing.

Candidate definitions (none written; all are P4 work and human decisions):
* `[U/G]` as the pseudofunctor `T ↦ (G-torsors P → T for the fppf topology, with an equivariant map
  P → U)`, shown to satisfy `IsStack fppfTopology`; "algebraic" = representable diagonal + smooth
  (or fppf) atlas.  For `G = 𝔾ₘ` torsors are line bundles, so a concrete alternative is
  `T ↦ (L invertible on T, plus a 𝔾ₘ-equivariant map from the complement of the zero section)`;
  for `U = Spec` of a graded ring this is "graded-algebra maps into `⊕ L^n`", which avoids torsors.
  Whether invertible sheaves on schemes are available in a usable form was not checked.

## 2. Step 2 — stabilisers, `μ_r`, finite inertia

Has:
* The coordinate computation is K1–K3 of `QHKernels/Spec.lean` (functor-of-points form).
* Diagonalizable Hopf algebras: `IsDiagonalizable` `RingTheory/HopfAlgebra/Diagonalizable.lean:48`,
  group algebras are diagonalizable `IsDiagonalizable.monoidAlgebra` `:82`; group-like elements
  `RingTheory/HopfAlgebra/GroupLike.lean`.  So `μ_r = Spec k[ℤ/r]` can be *written* as `Spec` of
  `MonoidAlgebra k (Multiplicative (ZMod r))` with existing instances.
* Finite morphisms `IsFinite` `AlgebraicGeometry/Morphisms/Finite.lean:42`.

Missing:
* A named `μ_r` group scheme, closed subgroup schemes, the classification "closed subgroup schemes of
  `𝔾ₘ` are `𝔾ₘ` and `μ_r`" (not searched beyond the names `rootsOfUnity`, `IsDiagonalizable`; the
  hits for `rootsOfUnity` are about groups of units, not group schemes).
* Stabiliser group scheme of a point under an action; inertia stack.  `Inertia|inertia` hits 36 files;
  judging by the file paths only (the first 12 are under `NumberTheory/`, the others I listed are
  under `RingTheory/`: `Ideal/`, `DedekindDomain/`, `Invariant/`, `Unramified/`, `Frobenius.lean`)
  they concern inertia of primes in ring extensions, not stacks; I did not open them.  `[Ss]tabili[sz]er` under
  `AlgebraicGeometry/` → 0 files.

Candidate: stabiliser of `u : T → U` as the fibre product `G ×_{U × U} T` (action, projection);
"finite inertia" as `IsFinite` of the inertia morphism after pull-back to an atlas.

## 3. Step 3 — tame, linearly reductive

Has: only `IsDiagonalizable` (above).
Missing: `LinearlyReductive|linearly reductive` → 0 files; tame stacks (no stacks);
exactness of invariants for comodules was not searched.
Candidate: "linearly reductive" = the invariants functor on comodules of the Hopf algebra is exact;
"tame" (Abramovich–Olsson–Vistoli) needs the coarse space, so it depends on step 4.

## 4. Step 4 — properness, coarse space, toric criterion

Has:
* `IsProper` `AlgebraicGeometry/Morphisms/Proper.lean:39`; valuative criteria
  `IsProper.eq_valuativeCriterion` `AlgebraicGeometry/ValuativeCriterion.lean:331`.
* `Proj` as a scheme `AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean:862`, `Proj.toSpecZero`
  `AlgebraicGeometry/ProjectiveSpectrum/Basic.lean:150`, affine charts `Proj.basicOpenIsoSpec` `:160`,
  functoriality `Proj.map` `AlgebraicGeometry/ProjectiveSpectrum/Functor.lean:150`, and
  **`instance [Algebra.FiniteType (𝒜 0) A] : IsProper (Proj.toSpecZero 𝒜)`**, last instance of
  `AlgebraicGeometry/ProjectiveSpectrum/Proper.lean` (ℕ-gradings; any graded ring of finite type over
  its degree-0 part, generators of any positive degrees).
* `reesAlgebra I : Subalgebra R R[X]` for one ideal `RingTheory/ReesAlgebra.lean:37`
  (`mem_reesAlgebra_iff : f ∈ reesAlgebra I ↔ ∀ i, f.coeff i ∈ I ^ i` `:62`).
  `Ideal.Filtration` `RingTheory/Filtration.lean:51` is for `I`-filtrations of a module.
* Convex cones: `PointedCone` `Geometry/Convex/Cone/Pointed.lean:31`, faces `IsFaceOf`
  `Geometry/Convex/Cone/Face/Basic.lean:52`, `Face` `Geometry/Convex/Cone/Face/Lattice.lean:41`,
  `PointedCone.IsSimplicial` `Geometry/Convex/Cone/Simplicial.lean:43`.

Missing:
* Rees algebra of the filtration `R_{≥n}` (the `I^i` in `reesAlgebra` cannot be replaced by a
  filtration), extended (ℤ-graded) Rees algebra.  Mathlib's `Proj` is for ℕ-gradings only, which is
  enough for `B≥0`.
* Coarse space: `[Cc]oarse (moduli )?space` → 0 files.  Keel–Mori: `Keel` hits 6 files, none about it
  judging by path (`Tactic/`, `Data/Fin/`, `Order/Fin/`, `Lean/Expr/`, `Data/String/`).  Quotient of a scheme by a finite group scheme: not found
  (`RingTheory/Invariant/Basic.lean` has invariant subrings of finite groups acting on rings).
* Toric varieties and fans: `ToricVariety|[Tt]oric variet` → 0 files; `Fan` is the categorical
  product cone (`CategoryTheory/Limits/Shapes/Products.lean:58`); the toric properness criterion
  (Cox–Little–Schenck 3.4.11) cannot be stated.
* Closed substack, stacky weighted blow-up: nothing.

What can be done with schemes only (task T006, `Spec/ProjProper.lean`): the coarse space of the
stacky weighted blow-up is, on paper, `Proj B≥0` with `B≥0 = ⊕_{n≥0} R_{≥n} t^n`; its properness
over `Spec R` follows from the Mathlib instance once `B≥0` is shown to be of finite type over
`(B≥0)_0 ≅ R` (paper: generators `x_i t^j`, `1 ≤ j ≤ w_i`).  This replaces the toric argument of
step 4 for the coarse space; it says nothing about the stack or about `Proj B≥0` *being* its coarse
space.  Candidate definition used there: `IsWeightedRees 𝒜 ℬ φ` (a characterisation by an injective
map into `A[X]`, so that no instance has to be built inside a spec file).

## 5. Step 5 — destackification, birational

Has:
* Birational: `Scheme.PartialIso` `AlgebraicGeometry/Birational/Birational.lean:49` (isomorphism
  between dense opens), `Scheme.Birational` `:198`, `Scheme.BirationalOver` `:222`,
  `Scheme.BirationalMap` (for irreducible schemes) `AlgebraicGeometry/Birational/BirationalMap.lean:44`.
* `IsIso (π ∣_ U)` expresses "isomorphism over `U`".
* Normalization of a morphism `AlgebraicGeometry/Normalization.lean:123`, Zariski's main theorem
  statements in `AlgebraicGeometry/ZariskisMainTheorem.lean` (not needed by the outline; listed
  because they are the nearest tools for "proper birational").

Missing:
* Blow-ups: `Blowup|BlowUp|[Bb]low-up|blowup` → 6 files, of which only `RingTheory/ReesAlgebra.lean:17`
  is about geometry, and it says "blowup in the future".  No blow-up of a scheme in an ideal sheaf.
* `[Rr]oot stack` → 0, `[Dd]estackif` → 0, standard pairs, stacky blow-ups, Bergh's invariants: nothing.
* Smooth algebraic space: nothing (see step 1).

## 6. Step 6 — local structure (predictions only)

Has: cotangent space of a local ring `IsLocalRing.CotangentSpace` `RingTheory/Ideal/Cotangent.lean:297`,
Kähler differentials `RingTheory/Kaehler/Basic.lean`, regular local rings `IsRegularLocalRing`
`RingTheory/RegularLocalRing/Defs.lean:52`, Henselian local rings `HenselianLocalRing`
`RingTheory/Henselian.lean:93`, fibres `Scheme.Hom.fiber` `AlgebraicGeometry/Fiber.lean:37`,
continued fractions `GenContFract` `Algebra/ContinuedFractions/Basic.lean:109`.
The arithmetic of the weights is K5 of `QHKernels/Spec.lean`.
Missing: quotient `𝔸^{n-1}/μ_r` as a scheme, cyclic quotient singularities, étale-local structure
of coarse spaces, Hirzebruch–Jung (negative-regular) continued fractions (not found under the names
searched: `ContinuedFraction|GenContFract`), dual graphs/intersection numbers of a resolution.
Step 6 is not needed for Statement M.

## 7. Statement M: what is stated, what is missing (task T007)

Stated in `lean/QHKernels/Spec/StatementM.lean` (drafted by AI, unreviewed):
* `QHSetting k R 𝒜`: the setting of §1 with (A4), all with existing Mathlib notions.
* `StatementMScheme`: there are a **scheme** `X'` and `π : X' → Spec R`, `X'` smooth over `k`, `π`
  proper and birational.
* `StatementMSchemeIsoOffVertex`: the same plus `π` an isomorphism over `X∖{v}`.

These are **not** Statement M.  M asks for an algebraic space; asking for a scheme is stronger, and
the outline of §3 does not show it (the coarse space of the destackified stack is an algebraic
space; whether it is a scheme would need, for example, that every step of Bergh's algorithm has
projective coarse map — I did not look this up in Bergh's paper).  In the catalog examples the
toric route does give schemes.  The second statement additionally contains the clause that MATH.md
marks as "expected, not claimed" (tasks T009, T032).

Definitions that the faithful M needs and Mathlib lacks:
1. Algebraic spaces over a scheme (étale sheaf with representable diagonal and étale atlas), with
   `Smooth`, `IsProper`, and "birational" for morphisms from an algebraic space to a scheme.
   This alone suffices to *state* M.
To state the *steps* of §3 as lemmas, in addition:
2. Algebraic stacks; quotient stack `[U/G]` for a group scheme acting on a scheme; smoothness.
3. Stabiliser group schemes / inertia stack; "finite inertia".
4. Coarse space of a stack with finite inertia (Keel–Mori existence and properness of the coarse map).
5. Tame stacks, linearly reductive group schemes (`μ_r` is).
6. Blow-up of a stack in a smooth centre, root stack along a divisor, standard pairs, and the
   statement of Bergh's Theorem 1.2.
7. For the combinatorial sub-project (T008): fans and stacky fans (local definitions over `ℤ^n`).

Decision for the human (ROADMAP P3; agents do not decide): target `StatementMScheme` (stronger,
needs a projectivity argument that the notes do not contain), or wait for definition 1.

## 8. Things that surprised me

* Properness of `Proj 𝒜 → Spec 𝒜₀` for any ℕ-graded ring of finite type over `𝒜₀` is already an
  instance, so T006 reduces to finite generation of `⊕ R_{≥n} t^n`, pure algebra (same style as P0).
* Mathlib already has `IsStack` for pseudofunctors and the fppf/fpqc topologies on `Scheme`, so the
  "stack" half of "algebraic stack" exists; the "algebraic" half and algebraic spaces do not.
* `Scheme.BirationalOver` exists, so "birational" needs no local definition.
