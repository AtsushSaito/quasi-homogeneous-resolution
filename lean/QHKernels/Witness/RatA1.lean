module

/-
Witness/RatA1.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the statements of
Spec/Examples.lean, Spec/ExamplesRational.lean and for the hypersurface statements of
Spec/RationalO.lean: each theorem is one choice of all the binders of the proposition that
satisfies all its hypotheses.

Instances used: the `A_1` cone `ℚ[x, y, z] / (x y − z²)` with the standard grading `(1, 1, 1)`
(and `(1, 3, 2)` for `A1ConeWeightedNotFree`); `E_8` `x² + y³ + z⁵` over `ℚ` with the weights
`(15, 10, 6)` for the Fermat statements.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Examples.Rational.Main

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational

/-- The standard grading of the `A_1` cone over `ℚ`. -/
theorem Rat.a1Grading (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b = 2 * c) :
    ∃ (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) (_ : GradedAlgebra 𝒜), IsA1Grading 𝒜 a b c := by
  obtain ⟨𝒜, i, h0, h1, h2⟩ := a1ConeGradingExists ℚ a b c h
  exact ⟨𝒜, i, ha, hb, hc, h0, h1, h2⟩

/-- All the hypotheses of `Spec.HypersurfaceRationalO` for the `A_1` cone over `ℚ` with the
standard grading. -/
theorem Rat.a1Hypersurface :
    ∃ (𝒜 : ℕ → Submodule ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {a1Eq ℚ})) (_ : GradedAlgebra 𝒜),
      (∀ i, Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ∈
        𝒜 ((![1, 1, 1] : Fin 3 → ℕ) i)) ∧
      QHSetting ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {a1Eq ℚ}) 𝒜 := by
  obtain ⟨𝒜, i, h⟩ := Rat.a1Grading 1 1 1 one_pos one_pos one_pos rfl
  refine ⟨𝒜, i, ?_, a1ConeQHSetting ℚ 𝒜 1 1 1 h⟩
  obtain ⟨-, -, -, h0, h1, h2⟩ := h
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem Rat.a1Weights_pos : ∀ i, 0 < (![1, 1, 1] : Fin 3 → ℕ) i := by
  intro i
  fin_cases i <;> exact one_pos

theorem a1ConeGradingExists :
    Nonempty (Σ' (k : Type) (_ : Field k) (a b c : ℕ) (_ : a + b = 2 * c), True) :=
  ⟨⟨ℚ, inferInstance, 1, 1, 1, rfl, trivial⟩⟩

theorem a1ConeQHSetting :
    Nonempty (Σ' (k : Type) (_ : Field k) (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜)
      (a b c : ℕ) (_ : IsA1Grading 𝒜 a b c), True) := by
  obtain ⟨𝒜, i, h⟩ := Rat.a1Grading 1 1 1 one_pos one_pos one_pos rfl
  exact ⟨⟨ℚ, inferInstance, 𝒜, i, 1, 1, 1, h, trivial⟩⟩

theorem a1ConeResolution :
    Nonempty (Σ' (k : Type) (_ : Field k) (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜)
      (a b c : ℕ) (_ : IsA1Grading 𝒜 a b c), True) :=
  a1ConeQHSetting

theorem a1ConeRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜)
      (a b c : ℕ) (_ : IsA1Grading 𝒜 a b c), True) :=
  a1ConeQHSetting

theorem a1ConeWeightedNotFree :
    Nonempty (Σ' (k : Type) (_ : Field k) (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜)
      (_ : IsA1Grading 𝒜 1 3 2), True) := by
  obtain ⟨𝒜, i, h⟩ := Rat.a1Grading 1 3 2 one_pos (by norm_num) (by norm_num) rfl
  exact ⟨⟨ℚ, inferInstance, 𝒜, i, h, trivial⟩⟩

theorem Rat.e8_exponents : ∀ i, (((![2, 3, 5] : Fin 3 → ℕ) i : ℕ) : ℚ) ≠ 0 := by
  intro i
  fin_cases i <;> norm_num

theorem Rat.e8_weights : ∀ i, (![2, 3, 5] : Fin 3 → ℕ) i * (![15, 10, 6] : Fin 3 → ℕ) i = 30 := by
  intro i
  fin_cases i <;> rfl

theorem fermatIsDomain :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ) (_ : 3 ≤ N)
      (_ : ∀ i, (a i : k) ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, 3, ![2, 3, 5], le_rfl, Rat.e8_exponents, trivial⟩⟩

theorem fermatGenNeZero :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ) (_ : 3 ≤ N)
      (_ : ∀ i, (a i : k) ≠ 0) (_ : Fin N), True) :=
  ⟨⟨ℚ, inferInstance, 3, ![2, 3, 5], le_rfl, Rat.e8_exponents, 0, trivial⟩⟩

theorem fermatGradingExists :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a w : Fin N → ℕ) (d : ℕ)
      (_ : ∀ i, a i * w i = d), True) :=
  ⟨⟨ℚ, inferInstance, 3, ![2, 3, 5], ![15, 10, 6], 30, Rat.e8_weights, trivial⟩⟩

theorem fermatQHSetting :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ) (_ : ∀ i, (a i : k) ≠ 0)
      (𝒜 : ℕ → Submodule k (FermatRing k a)) (_ : GradedAlgebra 𝒜) (w : Fin N → ℕ)
      (_ : ∀ i, 0 < w i) (_ : ∀ i, fermatGen k a i ∈ 𝒜 (w i)), True) := by
  obtain ⟨-, 𝒜, i, h⟩ :=
    ExamplesRational.fermatGradingExists ℚ 3 ![2, 3, 5] ![15, 10, 6] 30 Rat.e8_weights
  refine ⟨⟨ℚ, inferInstance, 3, ![2, 3, 5], Rat.e8_exponents, 𝒜, i, ![15, 10, 6], ?_, h, trivial⟩⟩
  intro j
  fin_cases j <;> norm_num

theorem fermatRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a w : Fin N → ℕ) (d : ℕ) (_ : 3 ≤ N)
      (_ : ∀ i, (a i : k) ≠ 0) (_ : 0 < d) (_ : ∀ i, a i * w i = d)
      (𝒜 : ℕ → Submodule k (FermatRing k a)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, fermatGen k a i ∈ 𝒜 (w i)), True) := by
  obtain ⟨-, 𝒜, i, h⟩ :=
    ExamplesRational.fermatGradingExists ℚ 3 ![2, 3, 5] ![15, 10, 6] 30 Rat.e8_weights
  exact ⟨⟨ℚ, inferInstance, 3, ![2, 3, 5], ![15, 10, 6], 30, le_rfl, Rat.e8_exponents,
    by norm_num, Rat.e8_weights, 𝒜, i, h, trivial⟩⟩

theorem cubicConeNotRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, by norm_num, trivial⟩⟩

theorem brieskorn237NotRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0) (_ : (3 : k) ≠ 0) (_ : (7 : k) ≠ 0),
      True) :=
  ⟨⟨ℚ, inferInstance, by norm_num, by norm_num, by norm_num, trivial⟩⟩

theorem e8RationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0) (_ : (3 : k) ≠ 0) (_ : (5 : k) ≠ 0),
      True) :=
  ⟨⟨ℚ, inferInstance, by norm_num, by norm_num, by norm_num, trivial⟩⟩

theorem hypersurfaceRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 3 ≤ N) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜), True) := by
  obtain ⟨𝒜, i, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, ![1, 1, 1], 2, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl,
    a1Eq_ne_zero ℚ, two_pos, le_rfl, Rat.a1Weights_pos, a1ConeIsDomain ℚ, 𝒜, i, hx,
    a1Gen_ne_zero ℚ, hQ, trivial⟩⟩

theorem hypersurfaceLocCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 3 ≤ N) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0), True) := by
  obtain ⟨𝒜, i, hx, -⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, ![1, 1, 1], 2, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl,
    a1Eq_ne_zero ℚ, two_pos, le_rfl, Rat.a1Weights_pos, a1ConeIsDomain ℚ, 𝒜, i, hx,
    a1Gen_ne_zero ℚ, trivial⟩⟩

end QHKernels.Witness

end
