module

/-
Spec/Omega.lean — statement drafts for work package W1 of lean/PLAN-rationality.md (task T064):
the sheaf of relative differentials `Ω_{X/k}`, exterior powers of `𝒪_X`-modules, and the canonical
module `ω_{X/k} = ⋀^D Ω_{X/k}` of a scheme `X` over `Spec k`.

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  Proof drafts for the nine propositions
are in QHKernels/Foundations/Differentials/*.lean (they compile locally; draft, not verified).

REVIEWING BURDEN (read this first).  The objects below are CONSTRUCTIONS, and constructions of
presheaves of modules need proofs (functoriality of the restriction maps).  A spec file contains
no theorems, so the constructions are NOT in this file: they are in the statement file
`QHKernels/Spec/OmegaDefs.lean` (definitions and the proofs their fields need, nothing else),
which this file imports.  A review of this file is incomplete without a review of the
following definitions of `QHKernels/Spec/OmegaDefs.lean`:
* `Omega.structureMap π` — for `π : X ⟶ Spec k`, the morphism of presheaves of rings on `X` from
  the constant presheaf `k` to `𝒪_X` (`k ≅ Γ(Spec k, ⊤) → Γ(X, ⊤) → Γ(X, U)`).
* `Omega.kaehlerPresheaf π` — the presheaf `U ↦ Ω_{Γ(X, U)/k}` (Mathlib's
  `PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'` for
  `structureMap π`).  A presheaf, in general not a sheaf.
* `Omega.sheafifyFunctor X`, `Omega.toSheafify P` — Mathlib's sheafification of presheaves of
  modules (`PresheafOfModules.sheafification (𝟙 _)`) and the unit `P ⟶ P^sh` of its adjunction.
* `Omega.differentials π` — `Ω_{X/k}` := the sheafification of `kaehlerPresheaf π`.
* `Omega.presheafExteriorPower M n` — the presheaf `U ↦ ⋀ⁿ_{R(U)} M(U)` for a presheaf of modules
  `M` over a presheaf of commutative rings `R`, with restriction `m₁ ∧ … ∧ mₙ ↦ m₁|_V ∧ … ∧ mₙ|_V`
  (`Omega.exteriorPowerSemilinearMap`); `Omega.presheafExteriorPowerMap f n` its functoriality.
* `Omega.modulesExteriorPower M n` — `⋀ⁿ M` for `M : X.Modules` := the sheafification of
  `presheafExteriorPower M.val n`.
* `Omega.canonicalModule π D` — `ω_{X/k}` := `modulesExteriorPower (differentials π) D`.

Design notes (for the reviewer).
* The base is affine, `Spec k` with `k` any commutative ring.  For a general base `S` the presheaf
  `U ↦ Ω_{Γ(X, U)/Γ(S, ⊤)}` is not the right one; that case is not treated.
* `D` is a parameter of `canonicalModule`.  The object is defined for every `π` and every `D`; it
  is the canonical module when `π` is smooth of relative dimension `D`.  Nothing here says that
  the relative dimension of a smooth morphism is locally constant, and no `ω` is defined for a
  smooth morphism whose relative dimension varies between components.
* Why constructions and not characterisations: "locally on each affine open `U`, `ω|_U` is
  isomorphic to `(⋀^D Ω_{Γ(X,U)/k})^~`" is satisfied by every line bundle on `ℙ¹`.  Here `ω` is one
  object; the propositions below are consequences of the construction, used as sanity checks.
* The statements `… ≅ tilde …` assert the existence of an isomorphism of `𝒪`-modules on an AFFINE
  scheme `Spec A`, where a quasi-coherent module is determined up to isomorphism by its module of
  global sections.  `OmegaSpecSections` and the two `…AffineOpenSections` statements are stronger
  in form: they say that a named canonical map is bijective, on every affine open of an arbitrary
  scheme over `Spec k`.  These maps are morphisms of presheaves, so they are compatible with
  restriction between affine opens; the two statements say nothing about non-affine opens.
* What is NOT stated: that `Ω_{X/k}` is quasi-coherent for general `X`; that it is locally free of
  rank `D` for `π` smooth of relative dimension `D`; the conormal sequence; any compatibility of
  `ω` with base change, open immersions or étale maps; any duality.
-/
public import QHKernels.Spec.OmegaDefs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- For every morphism `π : Spec A ⟶ Spec k`, the canonical map
`Ω_{Γ(Spec A, ⊤)/k} → Γ(Spec A, Ω_{Spec A/k})` (the unit of sheafification on global sections) is
bijective.  Here `k → Γ(Spec A, ⊤)` is the ring map induced by `π`. -/
def OmegaSpecSections : Prop :=
  ∀ (k A : CommRingCat.{u}) (π : Spec A ⟶ Spec k),
    Function.Bijective ((Omega.toSheafify (Omega.kaehlerPresheaf π)).app (op ⊤)).hom

/-- For a `k`-algebra `A`: `Ω_{Spec A/k} ≅ (Ω_{A/k})^~`. -/
def OmegaSpecIsoTilde : Prop :=
  ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A],
    Nonempty (Omega.differentials (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≅
      tilde (ModuleCat.of A Ω[A⁄k]))

/-- Exterior powers of modules on an affine scheme: `⋀ⁿ (N^~) ≅ (⋀ⁿ_R N)^~`. -/
def OmegaExteriorPowerTilde : Prop :=
  ∀ (R : CommRingCat.{u}) (N : ModuleCat.{u} R) (n : ℕ),
    Nonempty (Omega.modulesExteriorPower (tilde N) n ≅ tilde (N.exteriorPower n))

/-- For a `k`-algebra `A` and every `D`: `ω_{Spec A/k} ≅ (⋀^D Ω_{A/k})^~`.  No
smoothness is assumed. -/
def OmegaCanonicalSpecIsoTilde : Prop :=
  ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (D : ℕ),
    Nonempty (Omega.canonicalModule (Spec.map (CommRingCat.ofHom (algebraMap k A))) D ≅
      tilde (ModuleCat.of A (⋀[A]^D Ω[A⁄k])))

/-- For a `k`-algebra `A` and every `D`: `Γ(Spec A, ω_{Spec A/k}) ≅ ⋀^D Ω_{A/k}` as
`A`-modules (`moduleSpecΓFunctor` is Mathlib's global sections functor to `A`-modules). -/
def OmegaCanonicalSpecSections : Prop :=
  ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (D : ℕ),
    Nonempty (moduleSpecΓFunctor.obj
        (Omega.canonicalModule (Spec.map (CommRingCat.ofHom (algebraMap k A))) D) ≅
      ModuleCat.of A (⋀[A]^D Ω[A⁄k]))

/-- Affine space: for `𝔸ⁿ_k = Spec k[x₁, …, xₙ]`, `ω_{𝔸ⁿ/k}` (with `D = n`) is
isomorphic to the structure sheaf. -/
def OmegaCanonicalAffineSpaceTrivial : Prop :=
  ∀ (k : Type u) [CommRing k] (n : ℕ),
    Nonempty (Omega.canonicalModule
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) n ≅
      SheafOfModules.unit (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).ringCatSheaf)

/-- If `A ≠ 0` is standard smooth of relative dimension `D` over `k` (Mathlib's
`Algebra.IsStandardSmoothOfRelativeDimension`), then `ω_{Spec A/k}` is isomorphic to the structure
sheaf. -/
def OmegaCanonicalStandardSmoothTrivial : Prop :=
  ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (D : ℕ) [Nontrivial A]
    [Algebra.IsStandardSmoothOfRelativeDimension D k A],
    Nonempty (Omega.canonicalModule (Spec.map (CommRingCat.ofHom (algebraMap k A))) D ≅
      SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf)

/-- For every scheme `X` over `Spec k` and every affine open `U ⊆ X`, the canonical map
`Ω_{Γ(X, U)/k} → Γ(U, Ω_{X/k})` (the unit of sheafification on sections over `U`) is bijective.
Here `k → Γ(X, U)` is the ring map induced by `π`.  (`OmegaSpecSections` is the case
`X = Spec A`, `U = ⊤`.) -/
def OmegaAffineOpenSections : Prop :=
  ∀ (k : CommRingCat.{u}) (X : Scheme.{u}) (π : X ⟶ Spec k) (U : X.Opens), IsAffineOpen U →
    Function.Bijective ((Omega.toSheafify (Omega.kaehlerPresheaf π)).app (op U)).hom

/-- For every scheme `X` over `Spec k`, every `D` and every affine open `U ⊆ X`, the
canonical map `⋀^D Ω_{Γ(X, U)/k} → ⋀^D_{Γ(X, U)} Γ(U, Ω_{X/k}) → Γ(U, ω_{X/k})` (the `D`-th exterior
power of the unit of the first sheafification, followed by the unit of the second) is bijective. -/
def OmegaCanonicalAffineOpenSections : Prop :=
  ∀ (k : CommRingCat.{u}) (X : Scheme.{u}) (π : X ⟶ Spec k) (D : ℕ) (U : X.Opens),
    IsAffineOpen U →
    Function.Bijective
      ((Omega.presheafExteriorPowerMap (R := X.presheaf)
          (Omega.toSheafify (Omega.kaehlerPresheaf π)) D ≫
        Omega.toSheafify (Omega.presheafExteriorPower (R := X.presheaf)
          (Omega.differentials π).val D)).app (op U)).hom

end QHKernels.Spec
