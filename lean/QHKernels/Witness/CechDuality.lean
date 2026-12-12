module

/-
Witness/CechDuality.lean — non-vacuity witnesses for the statements of Spec/GradedDuality.lean.
Instance: `k = ℚ`, `N = 3`, weights `(1, 1, 1)`, `f = x y − z²` (the `A_1` cone, degree `2`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.GradedDuality
public import QHKernels.Examples.Rational.Main
public import QHKernels.Foundations.GradedDuality.PolyTop

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-- The weights `(1, 1, 1)` of the standard grading of `ℚ[x, y, z]`. -/
def cechA1W : Fin 3 → ℕ := ![1, 1, 1]

theorem cechA1W_pos (i : Fin 3) : 0 < cechA1W i := by
  fin_cases i <;> simp [cechA1W]

theorem cechA1Eq_isWeightedHomogeneous : MvPolynomial.IsWeightedHomogeneous cechA1W (a1Eq ℚ) 2 :=
  ExamplesRational.isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl

theorem cechA1Eq_ne_zero : a1Eq ℚ ≠ 0 := Examples.a1Eq_ne_zero ℚ

/-- The Laurent monomial `1 / (x y z)`, of degree `-3`. -/
theorem cechInvXYZ_mem :
    (AddMonoidAlgebra.single (fun _ => -1) 1 : Laurent ℚ 3) ∈ laurentPiece ℚ cechA1W Set.univ (-3) :=
  GradedDuality.single_mem_laurentPiece (fun i hi => absurd (Set.mem_univ i) hi)
    (by simp [laurentDeg, cechA1W, Fin.sum_univ_three]) 1

/-- Witness for `Spec.PolyTopLocalCohBasis`: `ℚ[x, y, z]`, `z = 1 / (x y z)` in degree `-3`. -/
theorem polyTopLocalCohBasis :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (n : ℤ) (z : Laurent k N)
      (_ : z ∈ laurentPiece k w Set.univ n), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, -3, _, cechInvXYZ_mem, trivial⟩⟩

/-- Witness for `Spec.PolyTopLocalCohFinrank`: `ℚ[x, y, z]`, weights `(1, 1, 1)`, degree `-3`. -/
theorem polyTopLocalCohFinrank :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i) (_ : ℤ),
      True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, -3, trivial⟩⟩

/-- Witness for `Spec.PolyTopLocalDuality`: `ℚ[x, y, z]`, weights `(1, 1, 1)`. -/
theorem polyTopLocalDuality :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, trivial⟩⟩

/-- Witness for `Spec.HypersurfaceTopLocalCohDim`: the `A_1` cone `x y = z²` over `ℚ`, degree
`n = -1 = d − Σ w`. -/
theorem hypersurfaceTopLocalCohDim :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : ℤ), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, 2, a1Eq ℚ, cechA1Eq_isWeightedHomogeneous,
    cechA1Eq_ne_zero, -1,
    trivial⟩⟩

/-- Witness for `Spec.HypersurfaceAInvariant`: the `A_1` cone `x y = z²` over `ℚ`. -/
theorem hypersurfaceAInvariant :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0),
      True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, 2, a1Eq ℚ, cechA1Eq_isWeightedHomogeneous,
    cechA1Eq_ne_zero,
    trivial⟩⟩

/-- Witness for `Spec.HypersurfaceResidueDuality`: the `A_1` cone over `ℚ`, `n = -3`, `e = 2`
(`e = d − Σ w − n = 2 − 3 + 3`). -/
theorem hypersurfaceResidueDuality :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (n : ℤ) (e : ℕ) (_ : (e : ℤ) = (d : ℤ) - ∑ i, (w i : ℤ) - n), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, 2, a1Eq ℚ, cechA1Eq_isWeightedHomogeneous,
    cechA1Eq_ne_zero, -3, 2,
    by simp [cechA1W, Fin.sum_univ_three], trivial⟩⟩

/-- Witness for `Spec.HypersurfaceTopCechVanishes`: the `A_1` cone over `ℚ`, `z = 1 / (x y z)` in
degree `-3`. -/
theorem hypersurfaceTopCechVanishes :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : ∀ i, 0 < w i) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (n : ℤ) (z : Laurent k N) (_ : z ∈ laurentPiece k w Set.univ n), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, cechA1W_pos, 2, a1Eq ℚ, cechA1Eq_isWeightedHomogeneous,
    cechA1Eq_ne_zero, -3, _,
    cechInvXYZ_mem, trivial⟩⟩

end QHKernels.Witness

end
