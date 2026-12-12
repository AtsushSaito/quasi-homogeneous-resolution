module

/-
Examples/Rational/Basic.lean — Fermat-type hypersurfaces `k[x] / (∑ x_i ^ a_i)`: evaluation at a
coordinate point, weighted homogeneity, existence of the grading.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.ExamplesRational
public import QHKernels.Examples.Basic.A1Grading

@[expose] public section

namespace QHKernels.ExamplesRational

open QHKernels.Spec QHKernels.Examples

universe u

variable (k : Type u) [Field k] {N : ℕ} (a : Fin N → ℕ)

/-- The coordinate point `e_j`. -/
def coordPt (j : Fin N) : Fin N → k := fun l => if l = j then 1 else 0

/-- The value of `∑ X i ^ a i` at `e_j` is `1` (all `a i ≠ 0`). -/
theorem aeval_coordPt_fermatEq (ha : ∀ i, a i ≠ 0) (j : Fin N) :
    MvPolynomial.aeval (coordPt k j) (fermatEq k a) = 1 := by
  rw [fermatEq, map_sum, Finset.sum_eq_single j]
  · simp [coordPt]
  · intro l _ hl
    simp [coordPt, hl, ha l]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem fermatEq_ne_zero (ha : ∀ i, a i ≠ 0) (j : Fin N) : fermatEq k a ≠ 0 := by
  intro h
  have := aeval_coordPt_fermatEq k a ha j
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem isWeightedHomogeneous_fermatEq (w : Fin N → ℕ) (d : ℕ) (h : ∀ i, a i * w i = d) :
    MvPolynomial.IsWeightedHomogeneous w (fermatEq k a) d := by
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  have := (MvPolynomial.isWeightedHomogeneous_X k w i).pow (a i)
  rwa [smul_eq_mul, h i] at this

/-- Target for `Spec.FermatGradingExists`. -/
theorem fermatGradingExists : Spec.FermatGradingExists.{u} := by
  intro k _ N a w d h
  have hf := isWeightedHomogeneous_fermatEq k a w d h
  refine ⟨hf, ?_⟩
  let : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule k w) :=
    MvPolynomial.weightedGradedAlgebra k w
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin N) k) ∈
      MvPolynomial.weightedHomogeneousSubmodule k w (w i) := fun i =>
    (MvPolynomial.mem_weightedHomogeneousSubmodule k w _ _).mpr
      (MvPolynomial.isWeightedHomogeneous_X k w i)
  have hI : (Ideal.span {fermatEq k a}).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule k w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨d, (MvPolynomial.mem_weightedHomogeneousSubmodule k w _ _).mpr hf⟩
  exact ⟨quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w) (Ideal.span {fermatEq k a}),
    quotientGradedAlgebra _ _ hI, fun i => mk_mem_quotientPiece (hX i)⟩

end QHKernels.ExamplesRational

end
