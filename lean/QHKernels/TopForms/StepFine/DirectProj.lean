module

/-
TopForms/StepFine/DirectProj.lean — the projections of `⋀^d Ω_{A/k}` of a graded algebra onto its
pieces: the coaction `A → A[ι]`, the derivation `A[ι] → A[ι] ⊗_A Ω_{A/k}` (coefficientwise `d`),
and the additive maps `kaehlerProj 𝒜 d μ` with their values on homogeneous generators.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.TopForms.ProjStart.ProjSections
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange

@[expose] public section

namespace QHKernels.RationalOmega5

open TensorProduct

section Coeff

variable (A : Type*) [CommRing A] (ι : Type*) (W : Type*) [AddCommGroup W] [Module A W]

/-- The coefficient of `μ`, `A[ι] → A`, as an `A`-linear map. -/
noncomputable def coeffLin (μ : ι) : AddMonoidAlgebra A ι →ₗ[A] A :=
  (Finsupp.lapply μ).comp (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

theorem coeffLin_single [DecidableEq ι] (μ ν : ι) (a : A) :
    coeffLin A ι μ (AddMonoidAlgebra.single ν a) = if ν = μ then a else 0 := by
  simp [coeffLin, Finsupp.single_apply]

/-- "The coefficient of `μ`": `A[ι] ⊗_A W → W`, `f ⊗ w ↦ f_μ • w`. -/
noncomputable def coeffTensor (μ : ι) : AddMonoidAlgebra A ι ⊗[A] W →ₗ[A] W :=
  TensorProduct.lift ((LinearMap.lsmul A W).comp (coeffLin A ι μ))

theorem coeffTensor_single_tmul [DecidableEq ι] (μ ν : ι) (a : A) (w : W) :
    coeffTensor A ι W μ (AddMonoidAlgebra.single ν a ⊗ₜ[A] w) = if ν = μ then a • w else 0 := by
  rw [coeffTensor, TensorProduct.lift.tmul, LinearMap.comp_apply, coeffLin_single]
  split_ifs <;> simp

theorem prod_single_one [AddCommMonoid ι] {d : ℕ} (e : Fin d → ι) :
    ∏ j, (AddMonoidAlgebra.single (e j) (1 : A)) = AddMonoidAlgebra.single (∑ j, e j) 1 := by
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
  · simp [AddMonoidAlgebra.one_def]
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_mul_single,
      mul_one]

end Coeff

section Deriv

variable (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A] (ι : Type*)

/-- `a ↦ single μ 1 ⊗ da`, `k`-linear. -/
noncomputable def coeffDLin (μ : ι) : A →ₗ[k] AddMonoidAlgebra A ι ⊗[A] Ω[A⁄k] where
  toFun a := AddMonoidAlgebra.single μ (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A a
  map_add' a b := by rw [map_add, TensorProduct.tmul_add]
  map_smul' c a := by
    rw [Derivation.map_smul, RingHom.id_apply, TensorProduct.tmul_smul]

/-- Coefficientwise `d`: `Σ_μ single μ a_μ ↦ Σ_μ single μ 1 ⊗ d a_μ`, `k`-linear. -/
noncomputable def coeffDLinear : AddMonoidAlgebra A ι →ₗ[k] AddMonoidAlgebra A ι ⊗[A] Ω[A⁄k] :=
  (Finsupp.lsum k (fun μ => coeffDLin k A ι μ)).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem coeffDLinear_single (μ : ι) (a : A) :
    coeffDLinear k A ι (AddMonoidAlgebra.single μ a) =
      AddMonoidAlgebra.single μ (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A a := by
  simp [coeffDLinear, coeffDLin]

variable [AddCommMonoid ι]

/-- Coefficientwise `d` as a `k`-derivation of `A[ι]` with values in `A[ι] ⊗_A Ω_{A/k}`. -/
noncomputable def coeffDeriv :
    Derivation k (AddMonoidAlgebra A ι) (AddMonoidAlgebra A ι ⊗[A] Ω[A⁄k]) :=
  Derivation.mk' (coeffDLinear k A ι) (by
    intro x y
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' =>
      rw [add_mul, map_add, hx, hx', map_add, add_smul, smul_add]; abel
    | single μ a =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' =>
        rw [mul_add, map_add, hy, hy', map_add, smul_add, add_smul]; abel
      | single ν b =>
        rw [AddMonoidAlgebra.single_mul_single, coeffDLinear_single, coeffDLinear_single,
          coeffDLinear_single, Derivation.leibniz, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        simp [AddMonoidAlgebra.single_mul_single, add_comm])

theorem coeffDeriv_single (μ : ι) (a : A) :
    coeffDeriv k A ι (AddMonoidAlgebra.single μ a) =
      AddMonoidAlgebra.single μ (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A a :=
  coeffDLinear_single k A ι μ a

/-- The `A[ι]`-linear map `Ω_{A[ι]/k} → A[ι] ⊗_A Ω_{A/k}` of `coeffDeriv`. -/
noncomputable def coeffKaehler :
    Ω[AddMonoidAlgebra A ι⁄k] →ₗ[AddMonoidAlgebra A ι] AddMonoidAlgebra A ι ⊗[A] Ω[A⁄k] :=
  (coeffDeriv k A ι).liftKaehlerDifferential

theorem coeffKaehler_D_single (μ : ι) (a : A) :
    coeffKaehler k A ι (KaehlerDifferential.D k _ (AddMonoidAlgebra.single μ a)) =
      AddMonoidAlgebra.single μ (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A a := by
  rw [coeffKaehler, Derivation.liftKaehlerDifferential_comp_D, coeffDeriv_single]

end Deriv

section Coaction

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

/-- The coaction `A → A[ι]`, `a ↦ Σ_μ single μ a_μ`. -/
noncomputable def coaction : A →ₐ[k] AddMonoidAlgebra A ι :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i)
    (fun i => (AddMonoidAlgebra.lsingle i).comp (𝒜 i).subtype) rfl
    (fun ai aj => by simp [AddMonoidAlgebra.single_mul_single])).comp
    (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

theorem coaction_of_mem {μ : ι} {a : A} (ha : a ∈ 𝒜 μ) :
    coaction 𝒜 a = AddMonoidAlgebra.single μ a := by
  have h : (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom a =
      DirectSum.of (fun i => 𝒜 i) μ ⟨a, ha⟩ := DirectSum.decompose_of_mem 𝒜 ha
  rw [coaction, AlgHom.comp_apply, h]
  exact DirectSum.toAddMonoid_of
    (fun i => ((AddMonoidAlgebra.lsingle (R := k) (S := A) i).comp (𝒜 i).subtype).toAddMonoidHom)
    μ ⟨a, ha⟩

end Coaction

section Proj

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  (d : ℕ)

/-- The projection of `⋀^d Ω_{A/k}` onto the part of degree `μ`. -/
noncomputable def kaehlerProj (μ : ι) : ⋀[A]^d Ω[A⁄k] →+ ⋀[A]^d Ω[A⁄k] :=
  (coeffTensor A ι (⋀[A]^d Ω[A⁄k]) μ).toAddMonoidHom.comp <|
    (exteriorPower.baseChangeEquiv A Ω[A⁄k] (AddMonoidAlgebra A ι) d).symm.toLinearMap.toAddMonoidHom.comp <|
      (exteriorPower.map d (coeffKaehler k A ι)).toAddMonoidHom.comp <|
        RationalOmega3.extKaehlerAddHom k (coaction 𝒜) d

theorem kaehlerProj_generator (μ : ι) {q : ι} {a : A} (ha : a ∈ 𝒜 q) {e : Fin d → ι}
    {b : Fin d → A} (hb : ∀ j, b j ∈ 𝒜 (e j)) :
    kaehlerProj k 𝒜 d μ
        (a • exteriorPower.ιMulti A d (fun j => KaehlerDifferential.D k A (b j))) =
      if q + ∑ j, e j = μ then
        a • exteriorPower.ιMulti A d (fun j => KaehlerDifferential.D k A (b j)) else 0 := by
  have h1 : (fun j => KaehlerDifferential.D k (AddMonoidAlgebra A ι) (coaction 𝒜 (b j))) =
      fun j => KaehlerDifferential.D k (AddMonoidAlgebra A ι)
        (AddMonoidAlgebra.single (e j) (b j)) :=
    funext fun j => by rw [coaction_of_mem 𝒜 (hb j)]
  have h2 : (⇑(coeffKaehler k A ι) ∘ fun j => KaehlerDifferential.D k (AddMonoidAlgebra A ι)
        (AddMonoidAlgebra.single (e j) (b j))) =
      fun j => AddMonoidAlgebra.single (e j) (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A (b j) :=
    funext fun j => coeffKaehler_D_single k A ι (e j) (b j)
  simp only [kaehlerProj, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_toLinearMap]
  rw [RationalOmega3.extKaehlerAddHom_smul_ιMulti_D, coaction_of_mem 𝒜 ha, h1, map_smul,
    exteriorPower.map_apply_ιMulti, h2, map_smul, exteriorPower.baseChangeEquiv_symm_ιMulti_tmul,
    prod_single_one, TensorProduct.smul_tmul', smul_eq_mul, AddMonoidAlgebra.single_mul_single,
    mul_one, coeffTensor_single_tmul]

end Proj

end QHKernels.RationalOmega5

end
