module

/-
OmegaDuality/ExampleQuadrics.lean — the complete intersection of the two quadrics
`x₀² + x₁² + x₂² + x₃²`, `x₀² + 2x₁² + 3x₂² + 4x₃²` (`c = 2`): `Spec.TwoQuadricsJacobian` and
`Spec.TwoQuadricsOmegaCechIff` (Spec/OmegaDualityExample.lean).

The Jacobian condition without determinants: for `i ≠ j` the Jacobian matrix `V` has an explicit
`C` with `V C = 4 (j - i) x̄_i x̄_j · 1` (the adjugate of the columns `i`, `j`), so
`x̄_i x̄_j ∈ √J` (OmegaDuality/MinorScalar.lean); and `x̄_i³ = -Σ_{l ≠ i} (x̄_i x̄_l) x̄_l` since
`Σ x̄_l² = 0`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.OmegaDualityExample
public import QHKernels.OmegaDuality.CIGraded
public import QHKernels.OmegaDuality.MinorScalar

@[expose] public section

namespace QHKernels.OmegaDuality

open MvPolynomial QHKernels.Spec

namespace Quadrics

/-- The coefficients of the second quadric. -/
def cc (l : Fin 4) : ℚ := (l : ℕ) + 1

theorem C_two : (C 2 : MvPolynomial (Fin 4) ℚ) = 2 := map_ofNat C 2

theorem C_three : (C 3 : MvPolynomial (Fin 4) ℚ) = 3 := map_ofNat C 3

theorem C_four : (C 4 : MvPolynomial (Fin 4) ℚ) = 4 := map_ofNat C 4

theorem pderiv_two (i : Fin 4) : pderiv i (2 : MvPolynomial (Fin 4) ℚ) = 0 := by
  rw [← C_two, pderiv_C]

theorem pderiv_three (i : Fin 4) : pderiv i (3 : MvPolynomial (Fin 4) ℚ) = 0 := by
  rw [← C_three, pderiv_C]

theorem pderiv_four (i : Fin 4) : pderiv i (4 : MvPolynomial (Fin 4) ℚ) = 0 := by
  rw [← C_four, pderiv_C]

theorem pderiv_zero (l : Fin 4) : pderiv l (twoQuadrics 0) = C 2 * X l := by
  fin_cases l <;> simp [twoQuadrics, pderiv_X, Derivation.leibniz_pow, C_two]

theorem pderiv_one (l : Fin 4) : pderiv l (twoQuadrics 1) = C (2 * cc l) * X l := by
  have e1 : twoQuadrics 1 = X 0 ^ 2 + (2 : ℚ) • X 1 ^ 2 + (3 : ℚ) • X 2 ^ 2 +
      (4 : ℚ) • X 3 ^ 2 := by
    simp [twoQuadrics, smul_eq_C_mul, C_two, C_three, C_four]
  rw [e1]
  fin_cases l <;>
    simp [cc, pderiv_X, Derivation.leibniz_pow, smul_eq_C_mul, C_two, C_three, C_four,
      pderiv_two, pderiv_three, pderiv_four] <;> ring

/-- The ideal of the two quadrics. -/
noncomputable abbrev QI : Ideal (MvPolynomial (Fin 4) ℚ) := Ideal.span (Set.range twoQuadrics)

/-- The class of `x_l`. -/
noncomputable abbrev xb (l : Fin 4) : MvPolynomial (Fin 4) ℚ ⧸ QI := Ideal.Quotient.mk QI (X l)

theorem gradI_q0 (l : Fin 4) : gradI QI (twoQuadrics 0) l = 2 * xb l := by
  rw [gradI, pderiv_zero, map_mul, C_two]
  rfl

theorem gradI_q1 (l : Fin 4) :
    gradI QI (twoQuadrics 1) l = algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ QI) (2 * cc l) * xb l := by
  rw [gradI, pderiv_one, map_mul]
  rfl

theorem cc_injective : Function.Injective cc := by
  intro i j h
  simp only [cc, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- `x̄_i x̄_j ∈ √J` for `i ≠ j`. -/
theorem mul_mem_radical (i j : Fin 4) (hij : i ≠ j) :
    xb i * xb j ∈ (Ideal.span (Set.range (ciMinor (Nat.le_add_left 2 2) QI twoQuadrics))).radical := by
  let a : Fin 4 → MvPolynomial (Fin 4) ℚ ⧸ QI := fun l => algebraMap ℚ _ (2 * cc l)
  let Cm : Fin 4 → Fin 2 → MvPolynomial (Fin 4) ℚ ⧸ QI := fun l j' =>
    if j' = 0 then (Pi.single i (a j * xb j) - Pi.single j (a i * xb i) :
      Fin 4 → MvPolynomial (Fin 4) ℚ ⧸ QI) l
    else (Pi.single j (2 * xb i) - Pi.single i (2 * xb j) :
      Fin 4 → MvPolynomial (Fin 4) ℚ ⧸ QI) l
  obtain ⟨m, hm⟩ := exists_pow_mem_span_bminor (ciRowEquiv (Nat.le_add_left 2 2))
    (fun j => gradI QI (twoQuadrics j)) Cm (2 * (a j - a i) * (xb i * xb j)) (by
      intro j1 j2
      fin_cases j1 <;> fin_cases j2 <;>
        simp [gradI_q0, gradI_q1, Cm, a, mul_sub, Finset.sum_sub_distrib, Pi.single_apply] <;>
        ring)
  have hg : 2 * (a j - a i) * (xb i * xb j) ∈
      (Ideal.span (Set.range (ciMinor (Nat.le_add_left 2 2) QI twoQuadrics))).radical :=
    ⟨m, hm⟩
  have hs : (4 * (cc j - cc i) : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hij (cc_injective h).symm)
  have e1 : 2 * (a j - a i) =
      algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ QI) (4 * (cc j - cc i)) := by
    simp only [a, map_mul, map_sub, map_ofNat]
    ring
  have e2 : xb i * xb j = algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ QI) (4 * (cc j - cc i))⁻¹ *
      (2 * (a j - a i) * (xb i * xb j)) := by
    rw [e1, ← mul_assoc, ← map_mul (algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ QI)), inv_mul_cancel₀ hs,
      map_one, one_mul]
  rw [e2]
  exact Ideal.mul_mem_left _ _ hg

theorem sum_sq : ∑ l, xb l ^ 2 = 0 := by
  have h : Ideal.Quotient.mk QI (twoQuadrics 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩)
  simpa [twoQuadrics, Fin.sum_univ_four] using h

theorem isWeightedHomogeneous (j : Fin 2) :
    IsWeightedHomogeneous (fun _ : Fin 4 => 1) (twoQuadrics j) ((![2, 2] : Fin 2 → ℕ) j) := by
  have hX : ∀ i : Fin 4, IsWeightedHomogeneous (fun _ : Fin 4 => 1)
      ((X i : MvPolynomial (Fin 4) ℚ) ^ 2) 2 := fun i => by
    exact (isWeightedHomogeneous_X ℚ (fun _ : Fin 4 => 1) i).pow 2
  have hC : ∀ (b : ℚ) (i : Fin 4), IsWeightedHomogeneous (fun _ : Fin 4 => 1)
      (C b * (X i : MvPolynomial (Fin 4) ℚ) ^ 2) 2 := fun b i => by
    simpa using (isWeightedHomogeneous_C (fun _ : Fin 4 => 1) b).mul (hX i)
  fin_cases j
  · exact (((hX 0).add (hX 1)).add (hX 2)).add (hX 3)
  · change IsWeightedHomogeneous (fun _ : Fin 4 => 1)
      (X 0 ^ 2 + 2 * X 1 ^ 2 + 3 * X 2 ^ 2 + 4 * X 3 ^ 2) 2
    rw [← C_two, ← C_three, ← C_four]
    exact (((hX 0).add (hC 2 1)).add (hC 3 2)).add (hC 4 3)

end Quadrics

open Quadrics in
theorem twoQuadricsJacobian : TwoQuadricsJacobian := by
  intro i
  have h3 : xb i ^ 3 ∈
      (Ideal.span (Set.range (ciMinor (Nat.le_add_left 2 2) QI twoQuadrics))).radical := by
    have h1 := sum_sq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : xb i ^ 3 = -∑ l ∈ Finset.univ.erase i, (xb i * xb l) * xb l := by
      have h0 : xb i * (xb i ^ 2 + ∑ l ∈ Finset.univ.erase i, xb l ^ 2) = 0 := by
        rw [h1, mul_zero]
      rw [mul_add, Finset.mul_sum] at h0
      rw [eq_neg_iff_add_eq_zero, ← h0]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2]
    exact neg_mem (sum_mem fun l hl =>
      Ideal.mul_mem_right _ _ (mul_mem_radical i l (Finset.ne_of_mem_erase hl).symm))
  have h4 : xb i ∈
      (Ideal.span (Set.range (ciMinor (Nat.le_add_left 2 2) QI twoQuadrics))).radical.radical :=
    ⟨3, h3⟩
  rw [Ideal.radical_idem] at h4
  exact h4

open Quadrics in
theorem twoQuadricsOmegaCechIff : TwoQuadricsOmegaCechIff := by
  intro 𝒜 _ hx n p hp
  have h := completeIntersectionOmegaCechIff ℚ 4 2 (fun _ => 1) ![2, 2] twoQuadrics
    Quadrics.isWeightedHomogeneous (Nat.le_add_left 2 2) _ rfl 𝒜 hx twoQuadricsJacobian n p hp
  have e0 : (∑ j : Fin 2, (((![2, 2] : Fin 2 → ℕ) j : ℕ) : ℤ)) -
      ∑ _i : Fin 4, ((1 : ℕ) : ℤ) = 0 := by
    simp [Fin.sum_univ_succ]
  rw [e0, add_zero] at h
  simpa only [Nat.cast_one] using h


end QHKernels.OmegaDuality

end
