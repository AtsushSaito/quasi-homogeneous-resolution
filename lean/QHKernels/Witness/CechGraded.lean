module

/-
Witness/CechGraded.lean — non-vacuity witnesses for the statements of Spec/GradedCech.lean.
Instances: `ℚ[x, y, z]` with the standard grading, and the `A_1` cone `ℚ[x, y, z] / (x y − z²)`
with the grading in which `x, y, z` have degree `1`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.GradedCech
public import QHKernels.Witness.CechDuality

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-- The standard grading of `ℚ[x, y, z]`, as a family of additive subgroups. -/
noncomputable def cechPolyPiece (n : ℕ) : AddSubgroup (MvPolynomial (Fin 3) ℚ) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W n).toAddSubgroup

theorem cechX_mem (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ) ∈
    MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W (cechA1W i) :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ cechA1W _ _).mpr
    (MvPolynomial.isWeightedHomogeneous_X ℚ cechA1W i)

/-- The family `cechPolyPiece` is a grading of the ring `ℚ[x, y, z]` (the decomposition is the one
of Mathlib's `MvPolynomial.weightedGradedAlgebra`). -/
@[instance_reducible] noncomputable def cechPolyGradedRing : GradedRing cechPolyPiece :=
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W) :=
    MvPolynomial.weightedGradedAlgebra ℚ cechA1W
  { one_mem := SetLike.GradedOne.one_mem
      (A := MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W)
    mul_mem := fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem
      (A := MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W) ha hb
    decompose' := DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W)
    left_inv := DirectSum.Decomposition.left_inv
      (ℳ := MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W)
    right_inv := DirectSum.Decomposition.right_inv
      (ℳ := MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W) }

/-- Witness for `Spec.CechPieceFace`: `ℚ[x, y, z]` with the standard grading, `x j = X j`,
degree `n = -1`, the triple `(0, 1, 2)` and its face `(1, 2)` (omit the index `0`). -/
theorem cechPieceFace :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (𝒜 : ℕ → AddSubgroup R) (_ : GradedRing 𝒜) (J : Type)
      (x : J → R) (e : J → ℕ) (_ : ∀ j, x j ∈ 𝒜 (e j)) (_ : ℤ) (p : ℕ) (_ : Fin (p + 1) → J)
      (_ : Fin (p + 1)), True) :=
  ⟨⟨MvPolynomial (Fin 3) ℚ, inferInstance, cechPolyPiece, cechPolyGradedRing, Fin 3,
    MvPolynomial.X, cechA1W, cechX_mem, -1, 2, id, 0, trivial⟩⟩

/-- Witness for `Spec.PolynomialLocalCohomology`: `ℚ[x, y, z]` with the standard grading. -/
theorem polynomialLocalCohomology :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (_ : 1 ≤ N)
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin N) k) ∈ 𝒜 (w i)), True) :=
  ⟨⟨ℚ, inferInstance, 3, cechA1W, by norm_num,
    MvPolynomial.weightedHomogeneousSubmodule ℚ cechA1W,
    MvPolynomial.weightedGradedAlgebra ℚ cechA1W, cechX_mem, trivial⟩⟩

/-- All the hypotheses of `Spec.HypersurfaceLocalCohomology` (and of
`Spec.HypersurfaceCMAndAInvariant`, which has the same hypotheses) for the `A_1` cone
`ℚ[x, y, z] / (x y − z²)`, weights `(1, 1, 1)`, `d = 2`, with the grading of
`Examples.a1ConeGradingExists`. -/
theorem cechA1Hypersurface :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 2 ≤ N) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0), True) := by
  obtain ⟨𝒜, h𝒜, h0, h1, h2⟩ := Examples.a1ConeGradingExists ℚ 1 1 1 rfl
  refine ⟨⟨ℚ, inferInstance, 3, cechA1W, 2, a1Eq ℚ, cechA1Eq_isWeightedHomogeneous,
    cechA1Eq_ne_zero, by norm_num, by norm_num, Examples.a1ConeIsDomain ℚ, 𝒜, h𝒜, ?_,
    ExamplesRational.a1Gen_ne_zero ℚ, trivial⟩⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Witness for `Spec.HypersurfaceLocalCohomology`: the `A_1` cone over `ℚ`. -/
theorem hypersurfaceLocalCohomology :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 2 ≤ N) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0), True) :=
  cechA1Hypersurface

/-- Witness for `Spec.HypersurfaceCMAndAInvariant`: the `A_1` cone over `ℚ`. -/
theorem hypersurfaceCMAndAInvariant :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 2 ≤ N) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0), True) :=
  cechA1Hypersurface

end QHKernels.Witness

end
