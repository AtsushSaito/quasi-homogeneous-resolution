module

/-
Examples/Basic/A1Charts.lean — proofs for task T059, part 3: the charts `D(x)`, `D(y)` of the `A_1`
cone `R = k[x, y, z] / (x y − z²)` are smooth over `k`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

For `(i, j) = (0, 1)` or `(1, 0)`: `R[1 / x_i] ≅ k[u, w][1 / u]`, by `x_i ↦ u`, `x_j ↦ w² / u`,
`z ↦ w`, with inverse `u ↦ x_i`, `w ↦ z` (`a1AwayEquiv`).  The right-hand side is a localisation
of a polynomial ring, hence smooth over `k`.
-/
public import QHKernels.Spec.Examples
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec

universe u

variable (k : Type u) [Field k]

theorem a1Gen_mul : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := by
  rw [← sub_eq_zero]
  change Ideal.Quotient.mk (Ideal.span {a1Eq k})
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

section Chart

/-- The target of the chart: `k[u, w][1 / u]`. -/
abbrev A1Chart : Type u :=
  Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)

variable (i j : Fin 3)

/-- The images of `X 0, X 1, X 2` in the chart: `x_i ↦ u`, `x_j ↦ w² / u`, the rest `↦ w`. -/
noncomputable def a1ChartVal (l : Fin 3) : A1Chart k :=
  if l = i then algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
  else if l = j then
    algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 *
      IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
  else algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)

variable {i j} (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
include hij

theorem a1ChartVal_rel : a1ChartVal k i j 0 * a1ChartVal k i j 1 = a1ChartVal k i j 2 ^ 2 := by
  have h := IsLocalization.Away.mul_invSelf (S := A1Chart k)
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [a1ChartVal, ite_true, show ¬ ((1 : Fin 3) = 0) by decide,
      show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide, ite_false]
    linear_combination
      (algebraMap _ (A1Chart k) (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) ^ 2 * h
  · simp only [a1ChartVal, ite_true, show ¬ ((0 : Fin 3) = 1) by decide,
      show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide, ite_false]
    linear_combination
      (algebraMap _ (A1Chart k) (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) ^ 2 * h

/-- `R → k[u, w][1 / u]`. -/
noncomputable def a1ChartHom : A1Cone k →ₐ[k] A1Chart k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (a1ChartVal k i j)) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, a1Eq, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, a1ChartVal_rel k hij, sub_self, mul_zero])

theorem a1ChartHom_gen (l : Fin 3) : a1ChartHom k hij (a1Gen k l) = a1ChartVal k i j l := by
  change MvPolynomial.aeval (a1ChartVal k i j) (MvPolynomial.X l) = _
  rw [MvPolynomial.aeval_X]

omit hij in
theorem a1ChartVal_self :
    a1ChartVal k i j i = algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := by
  simp [a1ChartVal]

theorem a1ChartVal_two :
    a1ChartVal k i j 2 = algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [a1ChartVal, show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide]

theorem isUnit_a1ChartHom : IsUnit (a1ChartHom k hij (a1Gen k i)) := by
  rw [a1ChartHom_gen, a1ChartVal_self k]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `R[1 / x_i] → k[u, w][1 / u]`. -/
noncomputable def a1AwayHom : Localization.Away (a1Gen k i) →ₐ[k] A1Chart k :=
  IsLocalization.Away.liftAlgHom (a1Gen k i) (isUnit_a1ChartHom k hij)

theorem a1AwayHom_algebraMap (r : A1Cone k) :
    a1AwayHom k hij (algebraMap _ _ r) = a1ChartHom k hij r :=
  IsLocalization.Away.lift_eq _ (isUnit_a1ChartHom k hij) r

omit hij in
/-- `k[u, w] → R[1 / x_i]`, `u ↦ x_i`, `w ↦ z`. -/
noncomputable def a1PolyHom (i : Fin 3) :
    MvPolynomial (Fin 2) k →ₐ[k] Localization.Away (a1Gen k i) :=
  MvPolynomial.aeval ![algebraMap _ _ (a1Gen k i), algebraMap _ _ (a1Gen k 2)]

omit hij in
theorem isUnit_a1PolyHom (i : Fin 3) : IsUnit (a1PolyHom k i (MvPolynomial.X 0)) := by
  rw [a1PolyHom, MvPolynomial.aeval_X]
  exact IsLocalization.Away.algebraMap_isUnit _

omit hij in
/-- `k[u, w][1 / u] → R[1 / x_i]`. -/
noncomputable def a1ChartInv (i : Fin 3) : A1Chart k →ₐ[k] Localization.Away (a1Gen k i) :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
    (isUnit_a1PolyHom k i)

omit hij in
theorem a1ChartInv_algebraMap (i : Fin 3) (p : MvPolynomial (Fin 2) k) :
    a1ChartInv k i (algebraMap _ _ p) = a1PolyHom k i p :=
  IsLocalization.Away.lift_eq _ (isUnit_a1PolyHom k i) p

theorem a1Gen_mul' : a1Gen k i * a1Gen k j = a1Gen k 2 ^ 2 := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact a1Gen_mul k
  · rw [mul_comm]
    exact a1Gen_mul k

theorem a1ChartInv_val (l : Fin 3) :
    a1ChartInv k i (a1ChartVal k i j l) = algebraMap _ _ (a1Gen k l) := by
  have hu : a1ChartInv k i (algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
      algebraMap _ _ (a1Gen k i) := by
    rw [a1ChartInv_algebraMap, a1PolyHom, MvPolynomial.aeval_X]
    rfl
  have hw : a1ChartInv k i (algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) =
      algebraMap _ _ (a1Gen k 2) := by
    rw [a1ChartInv_algebraMap, a1PolyHom, MvPolynomial.aeval_X]
    rfl
  have hinv : algebraMap (A1Cone k) (Localization.Away (a1Gen k i)) (a1Gen k i) *
      a1ChartInv k i (IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
      1 := by
    rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hrel : algebraMap (A1Cone k) (Localization.Away (a1Gen k i)) (a1Gen k i) *
      algebraMap _ _ (a1Gen k j) = algebraMap _ _ (a1Gen k 2) ^ 2 := by
    rw [← map_mul, a1Gen_mul' k hij, map_pow]
  by_cases hli : l = i
  · subst hli
    rw [a1ChartVal_self k, hu]
  by_cases hlj : l = j
  · subst hlj
    have hv : a1ChartVal k i l l =
        algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 *
          IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := by
      simp [a1ChartVal, hli]
    rw [hv, map_mul, map_pow, hw]
    linear_combination (algebraMap (A1Cone k) (Localization.Away (a1Gen k i)) (a1Gen k l)) * hinv
      - a1ChartInv k i
        (IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) * hrel
  · have hl2 : l = 2 := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> simp_all
    subst hl2
    rw [a1ChartVal_two k hij, hw]

/-- `R[1 / x_i] ≅ k[u, w][1 / u]`. -/
noncomputable def a1AwayEquiv : Localization.Away (a1Gen k i) ≃ₐ[k] A1Chart k :=
  AlgEquiv.ofAlgHom (a1AwayHom k hij) (a1ChartInv k i)
    (by
      refine IsLocalization.algHom_ext
        (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
        (MvPolynomial.algHom_ext fun l => ?_)
      change a1AwayHom k hij (a1ChartInv k i (algebraMap _ _ (MvPolynomial.X l))) =
        algebraMap _ _ (MvPolynomial.X l)
      rw [a1ChartInv_algebraMap, a1PolyHom, MvPolynomial.aeval_X]
      fin_cases l
      · change a1AwayHom k hij (algebraMap _ _ (a1Gen k i)) = _
        rw [a1AwayHom_algebraMap, a1ChartHom_gen, a1ChartVal_self k]
        rfl
      · change a1AwayHom k hij (algebraMap _ _ (a1Gen k 2)) = _
        rw [a1AwayHom_algebraMap, a1ChartHom_gen, a1ChartVal_two k hij]
        rfl)
    (by
      refine IsLocalization.algHom_ext (Submonoid.powers (a1Gen k i))
        (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun l => ?_))
      change a1ChartInv k i (a1AwayHom k hij (algebraMap _ _ (a1Gen k l))) =
        algebraMap _ _ (a1Gen k l)
      rw [a1AwayHom_algebraMap, a1ChartHom_gen, a1ChartInv_val k hij])

/-- The chart `R[1 / x_i]` (`i = 0, 1`) is smooth over `k`. -/
theorem smooth_away_a1Gen : Algebra.Smooth k (Localization.Away (a1Gen k i)) := by
  have h1 : Algebra.Smooth k (MvPolynomial (Fin 2) k) := inferInstance
  have h2 : Algebra.Smooth (MvPolynomial (Fin 2) k) (A1Chart k) :=
    Algebra.Smooth.of_isLocalization_Away (MvPolynomial.X 0)
  have h3 : Algebra.Smooth k (A1Chart k) := Algebra.Smooth.comp k (MvPolynomial (Fin 2) k) _
  exact Algebra.Smooth.of_equiv (a1AwayEquiv k hij).symm

end Chart

end QHKernels.Examples

end
