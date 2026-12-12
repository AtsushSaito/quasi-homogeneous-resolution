module

/-
TopForms/StepRoot/StepRootDer.lean — for `B = C[X]/(X^r − t)` (given by `hsurj`, `hker`): a
derivation of `C` into a `B`-module that kills `t` extends to a derivation of `B` that kills the
root `x`; and from it the injectivity of `psi0` (Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootSpan
public import QHKernels.TopForms.StepRoot.StepRootPsi
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace QHKernels.RationalOmega4

open KaehlerDifferential TensorProduct Polynomial

noncomputable section

section Der

variable {k : Type*} [CommRing k] {C B : Type*} [CommRing C] [CommRing B] [Algebra k C]
  [Algebra k B] [Algebra C B] [IsScalarTower k C B]
  {M : Type*} [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]

/-- `P = Σ c_i X^i ↦ Σ x^i • δ0 c_i`. -/
def polyDer (δ0 : C →ₗ[k] M) (x : B) : C[X] →+ M where
  toFun P := P.sum fun i c => x ^ i • δ0 c
  map_zero' := Polynomial.sum_zero_index _
  map_add' P Q := Polynomial.sum_add_index P Q _ (fun i => by rw [map_zero, smul_zero])
    (fun i a b => by rw [map_add, smul_add])

omit [Algebra k B] [Algebra C B] [IsScalarTower k C B] [IsScalarTower k B M] in
theorem polyDer_monomial (δ0 : C →ₗ[k] M) (x : B) (i : ℕ) (c : C) :
    polyDer δ0 x (monomial i c) = x ^ i • δ0 c := by
  change (monomial i c).sum (fun i c => x ^ i • δ0 c) = _
  rw [Polynomial.sum_monomial_index]
  rw [map_zero, smul_zero]

omit [Algebra C B] [IsScalarTower k C B] in
theorem polyDer_smul (δ0 : C →ₗ[k] M) (x : B) (a : k) (P : C[X]) :
    polyDer δ0 x (a • P) = a • polyDer δ0 x P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [smul_add, map_add, hp, hq, map_add, smul_add]
  | monomial i c =>
    rw [Polynomial.smul_monomial, polyDer_monomial, polyDer_monomial, map_smul, smul_comm]

variable (δ0 : C →ₗ[k] M) (x : B)
  (hδ : ∀ c c' : C, δ0 (c * c') = algebraMap C B c • δ0 c' + algebraMap C B c' • δ0 c)

omit [Algebra k B] [IsScalarTower k C B] [IsScalarTower k B M] in
include hδ in
theorem polyDer_mul (P Q : C[X]) :
    polyDer δ0 x (P * Q) = aeval x P • polyDer δ0 x Q + aeval x Q • polyDer δ0 x P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, map_add, add_smul, smul_add]
    abel
  | monomial i a =>
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, map_add, hp, hq, map_add, map_add, add_smul, smul_add]
      abel
    | monomial j b =>
      rw [monomial_mul_monomial, polyDer_monomial, polyDer_monomial, polyDer_monomial,
        aeval_monomial, aeval_monomial, hδ, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        pow_add]
      congr 1 <;> congr 1 <;> ring

omit [Algebra k B] [IsScalarTower k C B] [IsScalarTower k B M] in
include hδ in
theorem δ0_one : δ0 1 = 0 := by
  have h := hδ 1 1
  rw [mul_one, (algebraMap C B).map_one, one_smul] at h
  exact left_eq_add.mp h

variable {r : ℕ} {t : C} (hx : algebraMap C B t = x ^ r) (ht : δ0 t = 0)
  (hker : ∀ P : C[X], aeval x P = 0 → ∃ Q, P = (X ^ r - Polynomial.C t) * Q)

omit [Algebra k B] [IsScalarTower k C B] [IsScalarTower k B M] in
include hδ hx ht hker in
theorem polyDer_eq_zero (P : C[X]) (hP : aeval x P = 0) : polyDer δ0 x P = 0 := by
  obtain ⟨Q, rfl⟩ := hker P hP
  have e1 : aeval x (X ^ r - Polynomial.C t : C[X]) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, hx, sub_self]
  have e2 : polyDer δ0 x (X ^ r - Polynomial.C t : C[X]) = 0 := by
    rw [map_sub, X_pow_eq_monomial, ← monomial_zero_left, polyDer_monomial,
      polyDer_monomial, ht, δ0_one δ0 hδ, smul_zero, smul_zero, sub_zero]
  rw [polyDer_mul δ0 x hδ, e1, e2, zero_smul, smul_zero, add_zero]

omit [Algebra k B] [IsScalarTower k C B] [IsScalarTower k B M] in
include hδ hx ht hker in
theorem polyDer_congr (P Q : C[X]) (h : aeval x P = aeval x Q) :
    polyDer δ0 x P = polyDer δ0 x Q := by
  have := polyDer_eq_zero δ0 x hδ hx ht hker (P - Q) (by rw [map_sub, h, sub_self])
  rw [map_sub] at this
  exact sub_eq_zero.mp this

include hδ hx ht hker in
/-- The extension of `δ0` to `B` that kills `x`. -/
theorem exists_derivation_of_root (hsurj : ∀ b : B, ∃ P : C[X], aeval x P = b) :
    ∃ δ : Derivation k B M, (∀ c, δ (algebraMap C B c) = δ0 c) ∧ δ x = 0 := by
  choose g hg using hsurj
  have key : ∀ (b : B) (P : C[X]), aeval x P = b → polyDer δ0 x (g b) = polyDer δ0 x P :=
    fun b P hP => polyDer_congr δ0 x hδ hx ht hker _ _ (by rw [hg, hP])
  let L : B →ₗ[k] M :=
    { toFun := fun b => polyDer δ0 x (g b)
      map_add' := fun b b' => by
        rw [key (b + b') (g b + g b') (by rw [map_add, hg, hg]), map_add]
      map_smul' := fun a b => by
        rw [key (a • b) (a • g b) (by
          rw [← algebraMap_smul C a (g b), map_smul, hg, algebraMap_smul]), polyDer_smul,
          RingHom.id_apply] }
  refine ⟨Derivation.mk' L fun b b' => ?_, fun c => ?_, ?_⟩
  · change polyDer δ0 x (g (b * b')) = b • polyDer δ0 x (g b') + b' • polyDer δ0 x (g b)
    rw [key (b * b') (g b * g b') (by rw [map_mul, hg, hg]), polyDer_mul δ0 x hδ, hg, hg]
  · change polyDer δ0 x (g (algebraMap C B c)) = δ0 c
    rw [key _ (monomial 0 c) (by rw [aeval_monomial, pow_zero, mul_one]), polyDer_monomial,
      pow_zero, one_smul]
  · change polyDer δ0 x (g x) = 0
    rw [key _ (monomial 1 1) (by rw [aeval_monomial, pow_one, map_one, one_mul]),
      polyDer_monomial, δ0_one δ0 hδ, smul_zero]

end Der

end

end QHKernels.RationalOmega4

end
