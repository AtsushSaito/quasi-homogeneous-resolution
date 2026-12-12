module

/-
TopForms/Chain/PolyTop.lean — `Spec.PolyTopFormEquiv`: `⋀^n Ω_{k[X_0..X_{n-1}]/k}` is free of rank
one on `dX_0 ∧ … ∧ dX_{n-1}`, and the isomorphism with `k[X]` shifts the weighted degree by
`Σ_i wt i`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec MvPolynomial

universe u

section

variable {k : Type u} [CommRing k] {n : ℕ}

/-- `∂/∂X_i` lowers the weighted degree by `wt i`. -/
theorem pderiv_isWeightedHomogeneous {κ : Type*} (wt : κ → ℤ) (i : κ) {p : MvPolynomial κ k}
    {e : ℤ} (hp : IsWeightedHomogeneous wt p e) :
    IsWeightedHomogeneous wt (pderiv i p) (e - wt i) := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine (weightedHomogeneousSubmodule k wt (e - wt i)).sum_mem fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h0 : s i = 0
  · rw [h0, Nat.cast_zero, mul_zero, monomial_zero]
    exact (weightedHomogeneousSubmodule k wt (e - wt i)).zero_mem
  · refine isWeightedHomogeneous_monomial wt _ _ ?_
    have hs' : Finsupp.weight wt s = e := hp (mem_support_iff.mp hs)
    have hsplit : s = (s - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))).symm
    have h1 : Finsupp.weight wt s =
        Finsupp.weight wt (s - Finsupp.single i 1) + Finsupp.weight wt (Finsupp.single i 1) := by
      conv_lhs => rw [hsplit]
      rw [map_add]
    rw [Finsupp.weight_single, one_smul] at h1
    omega

/-- The determinant of a matrix whose `(i, j)` entry is weighted homogeneous of degree
`e j - c i` is weighted homogeneous of degree `Σ e - Σ c`. -/
theorem det_isWeightedHomogeneous {κ : Type*} (wt : κ → ℤ) (A : Matrix (Fin n) (Fin n)
    (MvPolynomial κ k)) (e c : Fin n → ℤ)
    (hA : ∀ i j, IsWeightedHomogeneous wt (A i j) (e j - c i)) :
    IsWeightedHomogeneous wt A.det (∑ j, e j - ∑ i, c i) := by
  rw [Matrix.det_apply]
  refine (weightedHomogeneousSubmodule k wt _).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine AddSubgroup.zsmul_mem (weightedHomogeneousSubmodule k wt _).toAddSubgroup ?_ _
  have h := IsWeightedHomogeneous.prod (s := Finset.univ) (fun j => A (σ j) j)
    (fun j => e j - c (σ j)) (fun j _ => hA (σ j) j)
  have hsum : ∑ j, (e j - c (σ j)) = ∑ j, e j - ∑ i, c i := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ c]
  rw [hsum] at h
  exact h

variable (k n)

/-- The basis `dX_i` of `Ω_{k[X]/k}`. -/
noncomputable abbrev dXBasis :
    Module.Basis (Fin n) (MvPolynomial (Fin n) k) Ω[MvPolynomial (Fin n) k⁄k] :=
  KaehlerDifferential.mvPolynomialBasis k (Fin n)

/-- `dX_0 ∧ … ∧ dX_{n-1}`. -/
noncomputable abbrev topForm : ⋀[MvPolynomial (Fin n) k]^n Ω[MvPolynomial (Fin n) k⁄k] :=
  exteriorPower.ιMulti (MvPolynomial (Fin n) k) n
    (fun j => KaehlerDifferential.D k (MvPolynomial (Fin n) k) (X j))

/-- The coefficient of `dX_0 ∧ … ∧ dX_{n-1}`. -/
noncomputable def topCoeff : ⋀[MvPolynomial (Fin n) k]^n Ω[MvPolynomial (Fin n) k⁄k] →ₗ[
    MvPolynomial (Fin n) k] MvPolynomial (Fin n) k :=
  exteriorPower.alternatingMapLinearEquiv (dXBasis k n).det

theorem topCoeff_ιMulti (v : Fin n → Ω[MvPolynomial (Fin n) k⁄k]) :
    topCoeff k n (exteriorPower.ιMulti _ n v) = (dXBasis k n).det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem topCoeff_ιMulti_D (b : Fin n → MvPolynomial (Fin n) k) :
    topCoeff k n (exteriorPower.ιMulti _ n fun j => KaehlerDifferential.D k _ (b j)) =
      (Matrix.of fun i j => pderiv i (b j)).det := by
  rw [topCoeff_ιMulti, Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

theorem dXBasis_eq : (fun j => dXBasis k n j) =
    fun j => KaehlerDifferential.D k (MvPolynomial (Fin n) k) (X j) :=
  funext fun j => KaehlerDifferential.mvPolynomialBasis_apply k (Fin n) j

theorem topCoeff_topForm : topCoeff k n (topForm k n) = 1 := by
  rw [topForm, ← dXBasis_eq, topCoeff_ιMulti]
  exact (dXBasis k n).det_self

theorem ιMulti_eq_det_smul :
    exteriorPower.ιMulti (MvPolynomial (Fin n) k) n =
      (dXBasis k n).det.smulRight (topForm k n) := by
  refine (dXBasis k n).ext_alternating fun v hv => ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  have hσ : (fun i => dXBasis k n (v i)) = (fun j => dXBasis k n j) ∘ σ := rfl
  rw [hσ, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  have h1 : (dXBasis k n).det (fun j => dXBasis k n j) = 1 := (dXBasis k n).det_self
  change exteriorPower.ιMulti _ n (fun j => dXBasis k n j) =
    (dXBasis k n).det (fun j => dXBasis k n j) • topForm k n
  rw [h1, one_smul, topForm, ← dXBasis_eq]

theorem eq_topCoeff_smul (y : ⋀[MvPolynomial (Fin n) k]^n Ω[MvPolynomial (Fin n) k⁄k]) :
    y = topCoeff k n y • topForm k n := by
  have h : (LinearMap.id : _ →ₗ[MvPolynomial (Fin n) k] _) =
      (topCoeff k n).smulRight (topForm k n) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change exteriorPower.ιMulti _ n v = topCoeff k n (exteriorPower.ιMulti _ n v) • topForm k n
    rw [topCoeff_ιMulti]
    exact congrArg (fun f => f v) (ιMulti_eq_det_smul k n)
  exact congrArg (fun f => f y) h

/-- `⋀^n Ω_{k[X]/k} ≃ k[X]`, `dX_0 ∧ … ∧ dX_{n-1} ↦ 1`. -/
noncomputable def topEquiv : ⋀[MvPolynomial (Fin n) k]^n Ω[MvPolynomial (Fin n) k⁄k] ≃ₗ[
    MvPolynomial (Fin n) k] MvPolynomial (Fin n) k :=
  LinearEquiv.ofLinearMap (topCoeff k n) (LinearMap.toSpanSingleton _ _ (topForm k n))
    (by
      ext
      simp [topCoeff_topForm])
    (LinearMap.ext fun y => (eq_topCoeff_smul k n y).symm)

theorem topEquiv_apply (y) : topEquiv k n y = topCoeff k n y := rfl

theorem topEquiv_symm_apply (g : MvPolynomial (Fin n) k) :
    (topEquiv k n).symm g = g • topForm k n := rfl

end

theorem polyTopFormEquiv : QHKernels.Spec.PolyTopFormEquiv.{u} := by
  intro k _ n wt
  refine ⟨topEquiv k n, topCoeff_topForm k n, ?_, ?_⟩
  · intro m y hy
    refine AddSubgroup.closure_induction
      (p := fun y _ => topEquiv k n y ∈ weightedHomogeneousSubmodule k wt (m - ∑ i, wt i))
      ?_ ?_ ?_ ?_ hy
    · rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
      rw [map_smul, topEquiv_apply, topCoeff_ιMulti_D, smul_eq_mul]
      have hd := det_isWeightedHomogeneous wt (Matrix.of fun i j => pderiv i (b j)) e wt
        fun i j => pderiv_isWeightedHomogeneous wt i (hb j)
      have h := IsWeightedHomogeneous.mul ha hd
      have hdeg : q + (∑ j, e j - ∑ i, wt i) = m - ∑ i, wt i := by rw [← hq]; ring
      rw [hdeg] at h
      exact h
    · rw [map_zero]; exact zero_mem _
    · intro y y' _ _ h h'
      rw [map_add]; exact add_mem h h'
    · intro y _ h
      rw [map_neg]; exact neg_mem h
  · intro m g hg
    rw [topEquiv_symm_apply]
    exact AddSubgroup.subset_closure ⟨m - ∑ i, wt i, g, wt, fun j => X j, hg,
      fun j => isWeightedHomogeneous_X k wt j, by ring, rfl⟩

end QHKernels.RationalOmega2

end
