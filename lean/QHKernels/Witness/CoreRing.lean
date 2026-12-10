module

/-
Witness/CoreRing.lean — the concrete graded ring used by the non-vacuity witnesses of the
Witness/Core*.lean files: the polynomial ring `ℚ[x₀, x₁]` with a weighted grading
(`Mathlib`'s `MvPolynomial.weightedHomogeneousSubmodule`) by an arbitrary commutative monoid.

Weights used.
* `![1, 1] : Fin 2 → ℤ` — the standard `𝔾_m`-action; the ray subring for `χ = 2` is the `A₁` cone
  `ℚ[x₀², x₀x₁, x₁²]`.
* `![2, 1] : Fin 2 → ℤ` — the weighted plane `(2, 1)`; the points of `x₁ = 0` have stabiliser
  `μ₂`.
* `![1, 1] : Fin 2 → ZMod 2` — the action of `μ₂` by `−1`; the quotient is the `A₁` cone.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Data.Rat.Init

@[expose] public section

namespace QHKernels.Witness

/-- The polynomial ring `ℚ[x₀, x₁]`. -/
abbrev Plane : Type := MvPolynomial (Fin 2) ℚ

/-- The grading of `ℚ[x₀, x₁]` in which `x_i` has degree `w i`. -/
abbrev planeGrading {M : Type*} [AddCommMonoid M] (w : Fin 2 → M) : M → Submodule ℚ Plane :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ w

variable {M : Type*} [AddCommMonoid M] (w : Fin 2 → M)

theorem X_mem_planeGrading (i : Fin 2) : (MvPolynomial.X i : Plane) ∈ planeGrading w (w i) :=
  MvPolynomial.isWeightedHomogeneous_X ℚ w i

/-- A homogeneous polynomial of non-zero degree vanishes at the origin. -/
theorem constantCoeff_eq_zero_of_mem {m : M} (hm : m ≠ 0) {a : Plane}
    (ha : a ∈ planeGrading w m) : MvPolynomial.constantCoeff a = 0 :=
  MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero ha 0 (by rw [map_zero]; exact hm.symm)

theorem adjoin_range_X_plane :
    Algebra.adjoin ℚ (Set.range (MvPolynomial.X : Fin 2 → Plane)) = ⊤ :=
  MvPolynomial.adjoin_range_X

end QHKernels.Witness

end
