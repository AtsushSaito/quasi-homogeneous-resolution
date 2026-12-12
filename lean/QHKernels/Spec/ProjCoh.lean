module

/-
Spec/ProjCoh.lean — statement drafts for packages P0 and P1 (sheaf side) of
lean/PLAN-rationality.md §7 and docs/notes-ja/rationality-route-c-2026-12-10.md §4 ((S-Proj)):
the NAMED final model `X′ = Proj ⊕_{j ≥ 0} A_{jχ}` of route C, and the cohomology of the structure
sheaf of a `Proj` in terms of a Čech complex of rings of fractions of degree `0`.

STATUS: drafted by AI, unreviewed.  Compiles.

Layout (historical).  When this file was written, Spec/SchemeCoh.lean and Spec/CechRees.lean
both declared `QHKernels.Spec.locCechD` and no file could import both (the declaration of
Spec/SchemeCoh.lean is now `locTupleCechD`).  This file imports Spec/SchemeCoh.lean and does
not mention `LocCechExactAt` of Spec/CechRees.lean.  The statements that use
`LocCechExactAt` are in Spec/ProjCohAlg.lean; the two sides meet in `AwayCechExactAt`, which is
defined in Spec/CechCompare.lean with Mathlib only.  The composite statement is not stated in
this file.

Reviewing burden.  Only `def`s; the only definition that is not a `Prop` is `rayProjMap ℬ ψ`, the
composite `Proj ℬ → Spec ℬ_0 → Spec R` for a ring map `ψ : R → ℬ_0` (no proof inside).
`awayCechRes` and `AwayCechExactAt` are in Spec/CechCompare.lean.
The ray subring is NOT constructed here (its grading needs proofs: Resolution/Ray.lean,
`rayGrading.gradedAlgebra`).  As in Spec/RouteCRay.lean it is characterised: the statements are
for EVERY ℕ-graded `k`-algebra `(S, ℬ)` with `φ : S → A` satisfying `IsRaySubring 𝒜 χ ℬ φ`, and
every `ψ : R → ℬ_0` with `φ ∘ ψ = θ` (there is exactly one such `ψ`, `φ` being injective;
`RayModelExists` says that such `(S, ℬ, φ, ψ)` exist for a valid stage).  That two such models
are isomorphic, compatibly with `π`, is NOT stated.

Content.
* (P0) `rayProjMap`, `RayModelExists`, `RouteCFinalNamedModel`, `RouteCFinalNamedIsoOffVertex`.
* (P1, sheaf side) `ProjCohVanishingIffAway`.
-/
public import QHKernels.Spec.RouteCModel
public import QHKernels.Spec.RouteCRay
public import QHKernels.Spec.SchemeCoh
public import QHKernels.Spec.CechCompare
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

/-! ### (P0) the named final model -/

/-- `π : Proj ℬ → Spec R`: the structure morphism `Proj ℬ → Spec ℬ_0` followed by `Spec ψ` for a
ring map `ψ : R → ℬ_0`.  (In the application `ψ` is bijective and `π` is "the" morphism
`X′ → Spec R`.) -/
noncomputable def rayProjMap {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    {τ : Type*} [SetLike τ S] [AddSubgroupClass τ S] (ℬ : ℕ → τ) [GradedRing ℬ]
    (ψ : R →+* ℬ 0) : Proj ℬ ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ)

/-- Non-vacuity of the statements below: a valid stage `t` has a ray model — an ℕ-graded
`k`-algebra `(S, ℬ)` with `φ : S → A` identifying `ℬ j` with `A_{jχ}` (`IsRaySubring`) and a ring
map `ψ : R → ℬ_0` with `φ ∘ ψ = θ`.  It does NOT assume that `t` is free on its good set, and it
does NOT state uniqueness. -/
def RayModelExists : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (Ρ : Set R)
    (t : RouteCStage k R), t.Valid Ρ →
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S)
      (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0),
      IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) ∧ ∀ ρ : R, φ (ψ ρ : S) = t.θ ρ

/-- (P0) The conclusion of `RouteCEnd` for the NAMED `X′`.  `t` a stage over a domain `R` that is
valid for `Ρ` and free on its good set, `Ρ` non-empty and not containing `0`; `(S, ℬ, φ)` ANY ray
subring of `(t.A, t.𝒜, t.χ)` and `ψ : R → ℬ_0` with `φ ∘ ψ = θ`.  Then for `X′ = Proj ℬ` and
`π = rayProjMap ℬ ψ`: `X′` is smooth over `k`, `π` is proper, `π` is birational, and `π` is an
isomorphism over `D(ρ)` for every `ρ ∈ Ρ`.

Against `RouteCFinalModel`: that statement is `∃ X′ π, …`; this one is for the given `X′`, `π`. -/
def RouteCFinalNamedModel : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R] (Ρ : Set R)
    (t : RouteCStage k R), t.Valid Ρ → t.Free → Ρ.Nonempty → (∀ ρ ∈ Ρ, ρ ≠ 0) →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0),
      IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) → (∀ ρ : R, φ (ψ ρ : S) = t.θ ρ) →
      Smooth (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper (rayProjMap ℬ ψ) ∧
      Scheme.BirationalOver (rayProjMap ℬ ψ) (𝟙 (Spec (CommRingCat.of R))) ∧
      ∀ ρ ∈ Ρ, IsIso (rayProjMap ℬ ψ ∣_
        (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens))

/-- (P0) The conclusion of `StatementMSchemeIsoOffVertex` for the NAMED `X′`: `(R, 𝒜)` an
ℕ-graded domain with a non-zero homogeneous element of positive degree, `t` a stage that is valid
for the set of these elements and free on its good set, `(S, ℬ, φ)` any ray subring of
`(t.A, t.𝒜, t.χ)` and `ψ : R → ℬ_0` with `φ ∘ ψ = θ`.  Then `X′ = Proj ℬ` is smooth over `k` and
`π = rayProjMap ℬ ψ : X′ → Spec R` is proper, birational and an isomorphism over the punctured
cone.

Against `RouteCFinalIsoOffVertex`: that statement is `∃ X′ π, …`. -/
def RouteCFinalNamedIsoOffVertex : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (t : RouteCStage k R),
    t.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} → t.Free →
    (∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0) →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0),
      IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) → (∀ ρ : R, φ (ψ ρ : S) = t.θ ρ) →
      Smooth (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper (rayProjMap ℬ ψ) ∧
      Scheme.BirationalOver (rayProjMap ℬ ψ) (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (rayProjMap ℬ ψ ∣_ puncturedSpec 𝒜)

/-! ### (P1, sheaf side) cohomology of `O` on a `Proj` and the Čech complex of the `(S_f)_0` -/

/-- (P1, sheaf side; (S-Proj) of the note.)  `S` an ℕ-graded commutative ring, `f i` (`i ∈ J`,
finitely many) homogeneous of positive degrees `m i`, such that the irrelevant ideal `S_+` is
contained in the radical of the ideal generated by the `f i`.  Then for every `n`:
`H^{n+1}(Proj S, O) = 0` (Mathlib's `Sheaf.H'`, see `CohomologyVanishesOn`) iff the alternating
Čech complex of the rings `(S_{f_σ})_0` is exact at the position `n + 2`, i.e. the open Čech
complex of degree `0` has no cohomology in degree `n + 1`.

No Noetherian or finiteness hypothesis on `S`.  Not stated: `H^0`; an isomorphism of cohomology
groups; other sheaves `O(d)`; the same with `LocCechExactAt` (see the file header). -/
def ProjCohVanishingIffAway : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (𝒜 : ℕ → τ) [GradedRing 𝒜] (J : Type) [LinearOrder J] [Finite J] (f : J → S) (m : J → ℕ)
    (hf : ∀ j, f j ∈ 𝒜 (m j)), (∀ j, 0 < m j) →
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
    ∀ n : ℕ, CohomologyVanishesOn (structureModule (Proj 𝒜)) (n + 1) ⊤ ↔
      AwayCechExactAt 𝒜 f m hf (n + 2)

end QHKernels.Spec

end
