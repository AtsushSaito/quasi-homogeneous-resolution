module

/-
Witness/Rationality.lean — non-vacuity witnesses (gate step 8) for the targets of
Spec/Rationality.lean.  Instance: the `A_1` cone `ℚ[x, y, z] / (x y − z²)`, weights `(1, 1, 1)`,
`d = 2 < 3 = Σ w` (as a hypersurface, and as a complete intersection with `c = 1`).
-/

public import QHKernels.Spec.Rationality
public import QHKernels.Witness.CIA1

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.CompleteIntersection

theorem hypersurfaceHasRationalResolutionWeak :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 3 ≤ N) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜) (_ : d < ∑ i, w i),
      True) := by
  obtain ⟨𝒜, i, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, ![1, 1, 1], 2, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl,
    a1Eq_ne_zero ℚ, two_pos, le_rfl, Rat.a1Weights_pos, a1ConeIsDomain ℚ, 𝒜, i, hx,
    a1Gen_ne_zero ℚ, hQ, by simp [Fin.sum_univ_three], trivial⟩⟩

theorem completeIntersectionHasRationalResolutionWeak :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c + 2 ≤ N) (_ : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ I))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜) (_ : ∑ j, d j < ∑ i, w i), True) := by
  obtain ⟨𝒜, i, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, Rat.a1CI_hd,
    Rat.a1CI_hreg, le_rfl, Rat.a1Weights_pos, _, Rat.a1CI_hI, a1ConeIsDomain ℚ, 𝒜, i, hx, hQ,
    by simp [Fin.sum_univ_three], trivial⟩⟩

end QHKernels.Witness

end
