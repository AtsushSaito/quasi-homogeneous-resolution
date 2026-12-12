module

/-
Examples/Rational/Main.lean — instances of `RationalO.hypersurfaceRationalO` on both sides of
`d < Σ w_i`: Fermat-type hypersurfaces in general, the cubic cone and `x² + y³ + z⁷`
(non-vanishing), `E_8` and the `A_1` cone (vanishing).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Examples.Rational.Setting
public import QHKernels.StructureSheaf.Step

@[expose] public section

namespace QHKernels.ExamplesRational

open QHKernels.Spec QHKernels.Examples AlgebraicGeometry CategoryTheory

universe u

/-- Target for `Spec.FermatRationalO`. -/
theorem fermatRationalO : Spec.FermatRationalO.{u} := by
  intro k _ N a w d hN ha hd h 𝒜 _ hx
  have hw : ∀ i, 0 < w i := by
    intro i
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := h i
    rw [h0, mul_zero] at this
    omega
  have : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {fermatEq k a}) :=
    fermatIsDomain k N a hN ha
  exact RationalO.hypersurfaceRationalO k N w d (fermatEq k a)
    (isWeightedHomogeneous_fermatEq k a w d h) (prime_fermatEq k hN a ha).ne_zero hd hN hw 𝒜 hx
    (fermatGenNeZero k N a hN ha) (fermatQHSetting k N a ha 𝒜 w hw hx)

/-- Target for `Spec.CubicConeNotRationalO`. -/
theorem cubicConeNotRationalO : Spec.CubicConeNotRationalO.{u} := by
  intro k _ h3
  have ha : ∀ i, (((![3, 3, 3] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h3
  have h : ∀ i, (![3, 3, 3] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨-, 𝒜, _, hx⟩ := fermatGradingExists k 3 ![3, 3, 3] (fun _ => 1) 3 h
  obtain ⟨X', π, hs, hp, hb, hi, hiff⟩ :=
    fermatRationalO k 3 ![3, 3, 3] (fun _ => 1) 3 le_rfl ha (by norm_num) h 𝒜 hx
  refine ⟨𝒜, inferInstance, hx, X', π, hs, hp, hb, hi, fun hv => ?_⟩
  have := hiff.mp hv
  simp at this

/-- Target for `Spec.Brieskorn237NotRationalO`. -/
theorem brieskorn237NotRationalO : Spec.Brieskorn237NotRationalO.{u} := by
  intro k _ h2 h3 h7
  have ha : ∀ i, (((![2, 3, 7] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i
    · simpa using h2
    · simpa using h3
    · simpa using h7
  have h : ∀ i, (![2, 3, 7] : Fin 3 → ℕ) i * (![21, 14, 6] : Fin 3 → ℕ) i = 42 := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨-, 𝒜, _, hx⟩ := fermatGradingExists k 3 ![2, 3, 7] ![21, 14, 6] 42 h
  obtain ⟨X', π, hs, hp, hb, hi, hiff⟩ :=
    fermatRationalO k 3 ![2, 3, 7] ![21, 14, 6] 42 le_rfl ha (by norm_num) h 𝒜 hx
  refine ⟨𝒜, inferInstance, hx, X', π, hs, hp, hb, hi, fun hv => ?_⟩
  have := hiff.mp hv
  simp [Fin.sum_univ_three] at this

/-- Target for `Spec.E8RationalO`. -/
theorem e8RationalO : Spec.E8RationalO.{u} := by
  intro k _ h2 h3 h5
  have ha : ∀ i, (((![2, 3, 5] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i
    · simpa using h2
    · simpa using h3
    · simpa using h5
  have h : ∀ i, (![2, 3, 5] : Fin 3 → ℕ) i * (![15, 10, 6] : Fin 3 → ℕ) i = 30 := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨-, 𝒜, _, hx⟩ := fermatGradingExists k 3 ![2, 3, 5] ![15, 10, 6] 30 h
  obtain ⟨X', π, hs, hp, hb, hi, hiff⟩ :=
    fermatRationalO k 3 ![2, 3, 5] ![15, 10, 6] 30 le_rfl ha (by norm_num) h 𝒜 hx
  exact ⟨𝒜, inferInstance, hx, X', π, hs, hp, hb, hi,
    hiff.mpr (by simp [Fin.sum_univ_three])⟩

section A1

variable (k : Type u) [Field k]

/-- The point `(1, 1, 1)` of the `A_1` cone. -/
noncomputable def a1Point : A1Cone k →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (fun _ : Fin 3 => (1 : k))) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [a1Eq])

theorem a1Gen_ne_zero (i : Fin 3) : a1Gen k i ≠ 0 := by
  intro h
  have h1 : a1Point k (a1Gen k i) = 1 := by
    change MvPolynomial.aeval (fun _ : Fin 3 => (1 : k)) (MvPolynomial.X i) = 1
    simp
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- In a grading of the `A_1` cone with `x, y, z` of degrees `a, b, c`: `a + b = 2 c`. -/
theorem a1_weights_eq (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] {a b c : ℕ}
    (h𝒜 : IsA1Grading 𝒜 a b c) : a + b = 2 * c := by
  obtain ⟨-, -, -, hx, hy, hz⟩ := h𝒜
  by_contra hne
  have h1 : a1Gen k 0 * a1Gen k 1 ∈ 𝒜 (a + b) := SetLike.GradedMul.mul_mem hx hy
  have h2 : a1Gen k 2 ^ 2 ∈ 𝒜 (2 • c) := SetLike.pow_mem_graded 2 hz
  rw [← a1Gen_mul k] at h2
  have h3 := DirectSum.decompose_of_mem_ne 𝒜 h1 (show a + b ≠ 2 • c from hne)
  rw [DirectSum.decompose_of_mem_same 𝒜 h2] at h3
  rw [a1Gen_mul k] at h3
  exact a1Gen_ne_zero k 2 (pow_eq_zero_iff (two_ne_zero) |>.mp h3)

theorem isWeightedHomogeneous_a1Eq (a b c : ℕ) (h : a + b = 2 * c) :
    MvPolynomial.IsWeightedHomogeneous (![a, b, c] : Fin 3 → ℕ) (a1Eq k) (2 * c) := by
  unfold a1Eq
  refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
  · have := (MvPolynomial.isWeightedHomogeneous_X k ![a, b, c] 0).mul
      (MvPolynomial.isWeightedHomogeneous_X k ![a, b, c] 1)
    simpa [h] using this
  · have := (MvPolynomial.isWeightedHomogeneous_X k ![a, b, c] 2).pow 2
    simpa [mul_comm] using this

end A1

/-- Target for `Spec.A1ConeRationalO`. -/
theorem a1ConeRationalO : Spec.A1ConeRationalO.{u} := by
  intro k _ 𝒜 _ a b c h𝒜
  have habc := a1_weights_eq k 𝒜 h𝒜
  obtain ⟨ha, hb, hc, h0, h1, h2⟩ := h𝒜
  have hx : ∀ i : Fin 3, Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i) ∈
      𝒜 ((![a, b, c] : Fin 3 → ℕ) i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hw : ∀ i : Fin 3, 0 < (![a, b, c] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨X', π, hs, hp, hb', hi, hiff⟩ := RationalO.hypersurfaceRationalO k 3 ![a, b, c] (2 * c)
    (a1Eq k) (isWeightedHomogeneous_a1Eq k a b c habc) (a1Eq_ne_zero k) (by omega) le_rfl hw
    𝒜 hx (a1Gen_ne_zero k) (a1ConeQHSetting k 𝒜 a b c ⟨ha, hb, hc, h0, h1, h2⟩)
  refine ⟨X', π, hs, hp, hb', hi, hiff.mpr ?_⟩
  have hsum : ∑ i, (![a, b, c] : Fin 3 → ℕ) i = a + b + c := Fin.sum_univ_three _
  rw [hsum]
  omega

end QHKernels.ExamplesRational

end
