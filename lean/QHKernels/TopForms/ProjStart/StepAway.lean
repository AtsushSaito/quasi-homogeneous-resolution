module

/-
TopForms/ProjStart/StepAway.lean — top differentials and localisation at one element: the term
`(⋀^d Ω_{A/k})[1/x]` of the Čech complex of `⋀^d Ω_{A/k}` is `⋀^d Ω_{A[1/x]/k}`; target
`kaehlerTopAwayEquiv` (Spec/RationalOmega3Step.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`(⋀^d Ω_A)[1/x] ≅ A_x ⊗ ⋀^d Ω_A ≅ ⋀^d (A_x ⊗ Ω_A) ≅ ⋀^d Ω_{A_x}` (localisation as base change;
exterior powers commute with base change; `A → A_x` is formally étale).
-/
public import QHKernels.Spec.RationalOmega3Step
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

namespace QHKernels.RationalOmega3

open TensorProduct KaehlerDifferential

universe u v

/-- `⋀^n` of a linear equivalence. -/
noncomputable def extPowCongr {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) :
    ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])

theorem extPowCongr_ιMulti {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) (m : Fin n → M) :
    extPowCongr n e (exteriorPower.ιMulti R n m) = exteriorPower.ιMulti R n (fun j => e (m j)) :=
  exteriorPower.map_apply_ιMulti _ _

section

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] (x : A) (d : ℕ)

/-- `(⋀^d Ω_{A/k})[1/x] ≃ ⋀^d Ω_{A[1/x]/k}`. -/
noncomputable def topAwayEquiv :
    LocalizedModule (Submonoid.powers x) (⋀[A]^d Ω[A⁄k]) ≃ₗ[Localization.Away x]
      ⋀[Localization.Away x]^d Ω[Localization.Away x⁄k] :=
  ((IsLocalizedModule.isBaseChange (Submonoid.powers x) (Localization.Away x)
      (LocalizedModule.mkLinearMap (Submonoid.powers x) (⋀[A]^d Ω[A⁄k]))).equiv.symm.trans
    (exteriorPower.baseChangeEquiv A Ω[A⁄k] (Localization.Away x) d)).trans
    (extPowCongr d (tensorKaehlerEquivOfFormallyEtale k A (Localization.Away x)))

theorem topAwayEquiv_mk (a : A) (b : Fin d → A) :
    topAwayEquiv k A x d (LocalizedModule.mkLinearMap (Submonoid.powers x) _
      (a • exteriorPower.ιMulti A d (fun j => D k A (b j)))) =
    algebraMap A (Localization.Away x) a •
      exteriorPower.ιMulti (Localization.Away x) d
        (fun j => D k (Localization.Away x) (algebraMap A (Localization.Away x) (b j))) := by
  rw [map_smul, ← algebraMap_smul (Localization.Away x) a, map_smul]
  congr 1
  rw [topAwayEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    IsBaseChange.equiv_symm_apply, exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul,
    extPowCongr_ιMulti]
  congr 1
  funext j
  rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]

end

theorem kaehlerTopAwayEquiv : QHKernels.Spec.KaehlerTopAwayEquiv.{u, v} := by
  intro k _ A _ _ x d
  exact ⟨topAwayEquiv k A x d, topAwayEquiv_mk k A x d⟩

end QHKernels.RationalOmega3

end
