module

/-
TopForms/StepFine/FineKCech.lean — Lemma K-ω of docs/notes-ja/rationality-route-c-2026-12-10.md
§5.3, exactness, in the degrees `(m, 0) ∈ ι × ℤ`: target `reesOmegaCechFineZero`
(`Spec.ReesOmegaCechFineZero` of Spec/RationalOmega5Step.lean, exactly as stated there).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  The `t`-degree-`0` statement `RationalOmega4.reesOmegaCechDegreeZero` for the
`ZMod r`-grading `stepCoarse 𝒜 ω`, cut down by the projections onto the pieces of
`⋀^{d+1} Ω_{A′/k}` for the grading of `A′` by `ι × ℤ` (`locCechExactAt_cut`).

* `kaehlerTopPiece_le_of_map`: monotonicity of `kaehlerTopPiece` along a map of degrees.
* `kaehlerTopPiece_reesFineSubmodule`: the pieces for `reesFineSubmodule` and `reesFinePiece`.
* `kaehlerTopPiece_fine_le_t`: the piece of degree `(m, n)` is in the piece of `t`-degree `n`.
* `locCechPieceG_le_locCechPiece`: the same for the pieces of the localisations.
* `reesFine_locProjCompat`: `LocProjCompat` for `A′` (any weight `s`) and `kaehlerProj`.
-/
public import QHKernels.TopForms.StepFine.FineRootGraded
public import QHKernels.TopForms.StepFine.DirectMain
public import QHKernels.TopForms.StepFine.DirectLoc
public import QHKernels.TopForms.StepRoot.StepKRees

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3
  QHKernels.RationalOmega4

universe u v

/-- Monotonicity of `kaehlerTopPiece` along an additive map of the degrees. -/
theorem kaehlerTopPiece_le_of_map (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {ι ι' : Type*} [AddCommMonoid ι] [AddCommMonoid ι'] {σ σ' : Type*} [SetLike σ A]
    [SetLike σ' A] (𝒜 : ι → σ) (ℬ : ι' → σ') (φ : ι →+ ι')
    (h : ∀ (q : ι) (a : A), a ∈ 𝒜 q → a ∈ ℬ (φ q)) (d : ℕ) (m : ι) :
    kaehlerTopPiece k 𝒜 d m ≤ kaehlerTopPiece k ℬ d (φ m) := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
  exact AddSubgroup.subset_closure ⟨φ q, a, fun j => φ (e j), b, h q a ha,
    fun j => h _ _ (hb j), by rw [← hq, map_add, map_sum], rfl⟩

/-- The pieces of a localisation indexed by a group `𝔐` are in the pieces indexed by `ℤ`, along
an additive map `φ : 𝔐 →+ ℤ`. -/
theorem locCechPieceG_le_locCechPiece {R : Type*} [CommRing R] {J : Type} [LinearOrder J]
    (x : J → R) (M : Type*) [AddCommGroup M] [Module R M] {𝔐 : Type*} [AddCommGroup 𝔐]
    (𝒢 : 𝔐 → AddSubgroup M) (ℋ : ℤ → AddSubgroup M) (φ : 𝔐 →+ ℤ) (h : ∀ μ, 𝒢 μ ≤ ℋ (φ μ))
    (e : J → 𝔐) (n : 𝔐) (σ : Finset J) :
    locCechPieceG x M 𝒢 e n σ ≤ locCechPiece x M ℋ (fun j => φ (e j)) (φ n) σ := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro z ⟨t, m, hm, hz⟩
  refine AddSubgroup.subset_closure ⟨t, m, ?_, hz⟩
  have h1 := h _ hm
  rwa [map_add, map_nsmul, map_sum, nsmul_eq_mul] at h1

section Fine

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} (ω : ι →+ ZMod r) (s : ℕ)

attribute [local instance] reesFineGradedAlgebra

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- `kaehlerTopPiece` only uses membership, so the pieces for the submodules
`reesFineSubmodule` and for the subgroups `reesFinePiece` are the same. -/
theorem kaehlerTopPiece_reesFineSubmodule (d : ℕ) (p : ι × ℤ) :
    kaehlerTopPiece k (reesFineSubmodule 𝒜 ω s) d p =
      kaehlerTopPiece k (reesFinePiece 𝒜 ω s) d p := rfl

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- An element of `A′` of degree `(m, n)` has `t`-degree `n`. -/
theorem reesFinePiece_le_t (q : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
    (hz : z ∈ reesFinePiece 𝒜 ω 1 q) : z ∈ reesTPiece (stepCoarse 𝒜 ω) 1 q.2 := by
  refine AddSubgroup.closure_induction (p := fun z _ => z ∈ reesTPiece (stepCoarse 𝒜 ω) 1 q.2)
    ?_ (zero_mem _) (fun _ _ _ _ h h' => add_mem h h') (fun _ _ h => neg_mem h) hz
  rintro z ⟨a, -, e⟩
  exact AddSubgroup.subset_closure ⟨a, e⟩

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- A top form of `A′` of degree `(m, n)` has `t`-degree `n`. -/
theorem kaehlerTopPiece_fine_le_t (d : ℕ) (p : ι × ℤ) :
    kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) d p ≤
      kaehlerTopPiece k (reesTPiece (stepCoarse 𝒜 ω) 1) d p.2 :=
  kaehlerTopPiece_le_of_map k (reesFinePiece 𝒜 ω 1) (reesTPiece (stepCoarse 𝒜 ω) 1)
    (AddMonoidHom.snd ι ℤ) (reesFinePiece_le_t k 𝒜 ω) d p

/-- `LocProjCompat` for the weighted Rees algebra with its grading by `ι × ℤ`, the pieces of
`⋀^d Ω` and the projections `kaehlerProj`. -/
theorem reesFine_locProjCompat (d : ℕ) {J : Type}
    (y : J → weightedReesAdjoin (stepCoarse 𝒜 ω) s) (e : J → ι × ℤ)
    (hy : ∀ j, y j ∈ reesFinePiece 𝒜 ω s (e j)) :
    LocProjCompat (reesFinePiece 𝒜 ω s) (kaehlerTopPiece k (reesFinePiece 𝒜 ω s) d) y e
      (kaehlerProj k (reesFineSubmodule 𝒜 ω s) d) where
  one_mem := one_mem_reesFinePiece 𝒜 ω s
  mul_mem := fun _ _ _ _ ha hb => mul_mem_reesFinePiece 𝒜 ω s ha hb
  x_mem := hy
  proj_mem := fun m η => kaehlerProj_mem k (reesFineSubmodule 𝒜 ω s) d m η
  proj_of_mem := fun m η hη => by
    rw [kaehlerProj_of_mem k (reesFineSubmodule 𝒜 ω s) d m m hη, ite_eq_left rfl]
  proj_smul := fun q a ha m η => kaehlerProj_smul k (reesFineSubmodule 𝒜 ω s) d q ha m η

end Fine

/-- Lemma K-ω, exactness, in the degrees `(m, 0)`. -/
theorem reesOmegaCechFineZero : Spec.ReesOmegaCechFineZero.{u, v} := by
  intro k _ A _ _ _ ι _ _ 𝒜 _ r _ ω hr hsm hfix J _ _ δ a hδ ha hspan y hy d hd m p
  let := stepCoarseGradedAlgebra 𝒜 ω
  have hcoarse := RationalOmega4.reesOmegaCechDegreeZero.{u} k A r (stepCoarse 𝒜 ω) hr hsm hfix
    J (fun j => ω (δ j)) a hδ (fun j => mem_stepCoarse_of_mem 𝒜 ω rfl (ha j)) hspan y hy d hd p
  have hC := reesFine_locProjCompat k 𝒜 ω 1 (d + 1) y (fun j => (δ j, ((ω (δ j)).val : ℤ)))
    (fun j => (mem_reesFinePiece 𝒜 ω 1).mpr ⟨a j, ha j, hy j⟩)
  exact locCechExactAt_cut hC (m, 0) (fun σ =>
    locCechPieceG_le_locCechPiece y _ _ _ (AddMonoidHom.snd ι ℤ)
      (fun μ => kaehlerTopPiece_fine_le_t k 𝒜 ω (d + 1) μ) _ (m, 0) σ) hcoarse

end QHKernels.RationalOmega5

end
