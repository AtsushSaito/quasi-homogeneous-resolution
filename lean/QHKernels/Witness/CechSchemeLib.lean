module

/-
Witness/CechSchemeLib.lean — the shared instances of Witness/CechScheme.lean:
the projective line `Proj ℚ[x, y]` with its cover `D₊(x)`, `D₊(y)`, and the localisations of `ℚ[T]`
at the powers of products of `T` and `T - 1`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.ProjCoh.SheafSide
public import QHKernels.Foundations.SchemeCoh.Affine
public import QHKernels.Foundations.SchemeCoh.LocalizationCech
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec AlgebraicGeometry CategoryTheory TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The projective line over `ℚ` -/

/-- The standard grading of `ℚ[x, y]`. -/
abbrev cechP1Grading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- The variables `x`, `y`. -/
noncomputable abbrev cechP1Gen : Fin 2 → MvPolynomial (Fin 2) ℚ := MvPolynomial.X

theorem cechP1Gen_mem (j : Fin 2) : cechP1Gen j ∈ cechP1Grading 1 :=
  MvPolynomial.isHomogeneous_X ℚ j

/-- The irrelevant ideal of `ℚ[x, y]` is contained in (the radical of) `(x, y)`. -/
theorem cechP1_irrelevant_le :
    (HomogeneousIdeal.irrelevant cechP1Grading).toIdeal ≤
      (Ideal.span (Set.range cechP1Gen)).radical := by
  intro p hp
  apply Ideal.le_radical
  have h0 : MvPolynomial.homogeneousComponent 0 p = 0 := by
    rw [← MvPolynomial.decomposition.decompose'_apply]
    exact hp
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  have hc : p.coeff 0 = 0 := by simpa using h0
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra hcon
  push Not at hcon
  have hm0 : m = 0 := Finsupp.ext fun i => hcon i (Set.mem_univ i)
  rw [hm0] at hm
  exact (MvPolynomial.mem_support_iff.mp hm) hc

/-- The projective line `ℙ¹_ℚ = Proj ℚ[x, y]`. -/
noncomputable abbrev cechP1 : Scheme := Proj cechP1Grading

/-- The cover of `ℙ¹` by `D₊(x)` and `D₊(y)`. -/
noncomputable abbrev cechP1U : Fin 2 → cechP1.Opens :=
  fun j => Proj.basicOpen cechP1Grading (cechP1Gen j)

theorem cechP1U_iSup : ⨆ j, cechP1U j = ⊤ :=
  ProjCoh.iSup_basicOpen_eq_top_of_radical cechP1Grading cechP1Gen cechP1_irrelevant_le

theorem cechP1U_isAffineOpen (j : Fin 2) : IsAffineOpen (cechP1U j) :=
  Proj.isAffineOpen_basicOpen cechP1Grading (cechP1Gen j) (cechP1Gen_mem j) Nat.one_pos

/-- Every finite intersection of members of the cover is affine: it is `D₊` of a monomial of
positive degree. -/
theorem cechP1U_iInf_isAffineOpen (p : ℕ) (s : Fin (p + 1) → Fin 2) :
    IsAffineOpen (⨅ k, cechP1U (s k)) := by
  have h := ProjCoh.cechOpen_basicOpen cechP1Grading cechP1Gen s
  have e : (⨅ k, cechP1U (s k)) =
      Proj.basicOpen cechP1Grading (∏ i ∈ Finset.univ.image s, cechP1Gen i) := h
  rw [e]
  refine Proj.isAffineOpen_basicOpen cechP1Grading _
    (m := ∑ i ∈ Finset.univ.image s, 1) ?_ ?_
  · exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℚ i
  · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pos]
    exact ⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩

/-! ### Localisations of `ℚ[T]` at products of `T` and `T - 1` -/

open Polynomial in
/-- The family `(T, T - 1)` in `ℚ[T]`; it generates the unit ideal. -/
noncomputable def cechAGen : Fin 2 → ℚ[X] := ![X, X - 1]

theorem cechAGen_span : Ideal.span (Set.range cechAGen) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h0 : cechAGen 0 ∈ Ideal.span (Set.range cechAGen) := Ideal.subset_span ⟨0, rfl⟩
  have h1 : cechAGen 1 ∈ Ideal.span (Set.range cechAGen) := Ideal.subset_span ⟨1, rfl⟩
  have h := sub_mem h0 h1
  simpa [cechAGen] using h

/-- `ℚ[T][1 / ∏ₖ f (s k)]` as a localised module of `ℚ[T]`. -/
abbrev cechALoc (p : ℕ) (s : Fin p → Fin 2) : Type :=
  LocalizedModule (Submonoid.powers (∏ k, cechAGen (s k))) (Polynomial ℚ)

/-- The localisation maps `ℚ[T] → ℚ[T][1 / ∏ₖ f (s k)]`. -/
noncomputable abbrev cechAMap (p : ℕ) (s : Fin p → Fin 2) :
    Polynomial ℚ →ₗ[Polynomial ℚ] cechALoc p s :=
  LocalizedModule.mkLinearMap (Submonoid.powers (∏ k, cechAGen (s k))) (Polynomial ℚ)

theorem cechAMap_isLocalizedModule (p : ℕ) (s : Fin p → Fin 2) :
    IsLocalizedModule (Submonoid.powers (∏ k, cechAGen (s k))) (cechAMap p s) :=
  localizedModuleIsLocalizedModule _

/-- The face maps `ℚ[T][1 / ∏ₖ f (t (δⱼ k))] → ℚ[T][1 / ∏ₖ f (t k)]`. -/
noncomputable def cechAFace (p : ℕ) (j : Fin (p + 1)) (t : Fin (p + 1) → Fin 2) :
    cechALoc p (t ∘ j.succAbove) →ₗ[Polynomial ℚ] cechALoc (p + 1) t :=
  SchemeCoh.can (hloc := cechAMap_isLocalizedModule) cechAGen cechALoc cechAMap
    (t ∘ j.succAbove) t (SchemeCoh.dvd_face cechAGen t j)

theorem cechAFace_comp (p : ℕ) (j : Fin (p + 1)) (t : Fin (p + 1) → Fin 2) :
    cechAFace p j t ∘ₗ cechAMap p (t ∘ j.succAbove) = cechAMap (p + 1) t :=
  SchemeCoh.can_comp (hloc := cechAMap_isLocalizedModule) cechAGen cechALoc cechAMap
    (t ∘ j.succAbove) t (SchemeCoh.dvd_face cechAGen t j)

end QHKernels.Witness

end
