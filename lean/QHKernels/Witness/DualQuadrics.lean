module

/-
Witness/DualQuadrics.lean — non-vacuity witness (gate step 8 of scripts/verify.sh) for
`Spec.TwoQuadricsOmegaCechIff` (Spec/OmegaDualityExample.lean): the standard grading of
`ℚ[x₀..x₃]/(q₁, q₂)` (all `x̄_i` of degree `1`), `n = 0`, `p = 2`.  Not degenerate.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Examples.Basic.A1Grading
public import QHKernels.Bridge.ExampleQuadrics

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples

/-- Witness for `Spec.TwoQuadricsOmegaCechIff`. -/
theorem twoQuadricsOmegaCechIff :
    Nonempty (Σ' (𝒜 : ℕ → Submodule ℚ
        (MvPolynomial (Fin 4) ℚ ⧸ Ideal.span (Set.range twoQuadrics)))
      (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range twoQuadrics)) (MvPolynomial.X i) ∈ 𝒜 1)
      (_ : ℤ) (p : ℕ) (_ : 2 ≤ p), True) := by
  let w : Fin 4 → ℕ := fun _ => 1
  let : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
    MvPolynomial.weightedGradedAlgebra ℚ w
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ w 1 := fun i =>
    (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ w _ _).mpr
      (MvPolynomial.isWeightedHomogeneous_X ℚ w i)
  have hI : (Ideal.span (Set.range twoQuadrics)).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℚ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ w _ _).mpr
      (OmegaDuality.Quadrics.isWeightedHomogeneous j)⟩
  exact ⟨⟨quotientPiece (MvPolynomial.weightedHomogeneousSubmodule ℚ w)
      (Ideal.span (Set.range twoQuadrics)), quotientGradedAlgebra _ _ hI,
    fun i => mk_mem_quotientPiece (hX i), 0, 2, le_rfl, trivial⟩⟩

end QHKernels.Witness

end
