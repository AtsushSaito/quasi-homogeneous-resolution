module

/-
Examples/Tests/Instances.lean — tests T1 of Spec/Tests.lean, closed instances: `E_8` over every field, the
cubic cone, `x⁴ + y⁴ + z²`, the boundary family `x_1^a + … + x_N^a`, two threefolds, and the
non-reduced cubic cone in characteristic 3.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Examples.Tests.Fermat

@[expose] public section

namespace QHKernels.Tests

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational AlgebraicGeometry
  CategoryTheory

universe u

/-- A grading and the resolution of `fermatAlmostBoth` together. -/
theorem fermat_both_exists (k : Type u) [Field k] {N : ℕ} (a w : Fin N → ℕ) (d : ℕ) (hN : 3 ≤ N)
    (ha : ∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0) (hd : 0 < d) (h : ∀ i, a i * w i = d)
    (P : Prop) (hP : d < ∑ i, w i ↔ P) :
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k a)) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k a i ∈ 𝒜 (w i)) ∧ ResolutionBothWith k (FermatRing k a) 𝒜 (N - 1) P := by
  obtain ⟨-, 𝒜, _, hx⟩ := fermatGradingExists k N a w d h
  obtain ⟨X', π, hs, hp, hb, hi, hiff, hom⟩ := fermatAlmostBoth k N a w d hN ha hd h 𝒜 hx
  exact ⟨𝒜, inferInstance, hx, X', π, hs, hp, hb, hi, hiff.trans hP, hom⟩

/-- In any field at most one of `2, 3, 5` is zero. -/
theorem e8_almost (k : Type u) [Field k] :
    ∀ i j : Fin 3, i ≠ j → (((![2, 3, 5] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 ∨
      (((![2, 3, 5] : Fin 3 → ℕ) j : ℕ) : k) ≠ 0 := by
  have h23 : (2 : k) ≠ 0 ∨ (3 : k) ≠ 0 := by
    by_contra h
    push Not at h
    have : (1 : k) = 0 := by linear_combination h.2 - h.1
    exact one_ne_zero this
  have h25 : (2 : k) ≠ 0 ∨ (5 : k) ≠ 0 := by
    by_contra h
    push Not at h
    have : (1 : k) = 0 := by linear_combination h.2 - 2 * h.1
    exact one_ne_zero this
  have h35 : (3 : k) ≠ 0 ∨ (5 : k) ≠ 0 := by
    by_contra h
    push Not at h
    have : (1 : k) = 0 := by linear_combination 2 * h.1 - h.2
    exact one_ne_zero this
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simpa using h23
    | simpa using h25
    | simpa using h35
    | simpa using h23.symm
    | simpa using h25.symm
    | simpa using h35.symm

/-- Target for `Spec.E8AnyFieldBoth`. -/
theorem e8AnyFieldBoth : Spec.E8AnyFieldBoth.{u} := by
  intro k _
  have h : ∀ i, (![2, 3, 5] : Fin 3 → ℕ) i * (![15, 10, 6] : Fin 3 → ℕ) i = 30 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![2, 3, 5] ![15, 10, 6] 30 le_rfl (e8_almost k) (by norm_num) h True
    (by simp [Fin.sum_univ_three])

/-- Target for `Spec.E8BadCharBoth`. -/
theorem e8BadCharBoth : Spec.E8BadCharBoth.{u} := fun k _ _ => e8AnyFieldBoth k

/-- All exponents equal and non-zero in `k`. -/
theorem const_almost (k : Type u) [Field k] {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, (a i : k) ≠ 0) :
    ∀ i j : Fin N, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0 := fun i _ _ => Or.inl (ha i)

/-- Target for `Spec.CubicConeBoth`. -/
theorem cubicConeBoth : Spec.CubicConeBoth.{u} := by
  intro k _ h3
  have ha : ∀ i, (((![3, 3, 3] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h3
  have h : ∀ i, (![3, 3, 3] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![3, 3, 3] (fun _ => 1) 3 le_rfl (const_almost k _ ha) (by norm_num)
    h False (by simp)

/-- Target for `Spec.QuarticWeightedBoth`. -/
theorem quarticWeightedBoth : Spec.QuarticWeightedBoth.{u} := by
  intro k _ h2
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have ha : ∀ i, (((![4, 4, 2] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i
    · simpa using h4
    · simpa using h4
    · simpa using h2
  have h : ∀ i, (![4, 4, 2] : Fin 3 → ℕ) i * (![1, 1, 2] : Fin 3 → ℕ) i = 4 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![4, 4, 2] ![1, 1, 2] 4 le_rfl (const_almost k _ ha) (by norm_num)
    h False (by simp [Fin.sum_univ_three])

/-- Target for `Spec.FermatConeBoth`. -/
theorem fermatConeBoth : Spec.FermatConeBoth.{u} := by
  intro k _ N a hN ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => ha (by rw [h, Nat.cast_zero])
  exact fermat_both_exists k (fun _ : Fin N => a) (fun _ => 1) a hN (fun _ _ _ => Or.inl ha) ha0
    (fun _ => mul_one a) (a < N) (by simp)

/-- Target for `Spec.ConicConeBoth`. -/
theorem conicConeBoth : Spec.ConicConeBoth.{u} := by
  intro k _ h2
  have ha : ∀ i, (((![2, 2, 2] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h2
  have h : ∀ i, (![2, 2, 2] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 2 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![2, 2, 2] (fun _ => 1) 2 le_rfl (const_almost k _ ha) (by norm_num)
    h True (by simp)

/-- Target for `Spec.QuarticConeBoth`. -/
theorem quarticConeBoth : Spec.QuarticConeBoth.{u} := by
  intro k _ h2
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have ha : ∀ i, (((![4, 4, 4] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h4
  have h : ∀ i, (![4, 4, 4] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 4 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![4, 4, 4] (fun _ => 1) 4 le_rfl (const_almost k _ ha) (by norm_num)
    h False (by simp)

/-- Target for `Spec.CubicThreefoldBoth`. -/
theorem cubicThreefoldBoth : Spec.CubicThreefoldBoth.{u} := by
  intro k _ h3
  have ha : ∀ i, (((![3, 3, 3, 3] : Fin 4 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h3
  have h : ∀ i, (![3, 3, 3, 3] : Fin 4 → ℕ) i * (fun _ : Fin 4 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![3, 3, 3, 3] (fun _ => 1) 3 (by norm_num) (const_almost k _ ha)
    (by norm_num) h True (by simp)

/-- Target for `Spec.QuarticThreefoldBoth`. -/
theorem quarticThreefoldBoth : Spec.QuarticThreefoldBoth.{u} := by
  intro k _ h2
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have ha : ∀ i, (((![4, 4, 4, 4] : Fin 4 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h4
  have h : ∀ i, (![4, 4, 4, 4] : Fin 4 → ℕ) i * (fun _ : Fin 4 => 1) i = 4 := by
    intro i
    fin_cases i <;> rfl
  exact fermat_both_exists k ![4, 4, 4, 4] (fun _ => 1) 4 (by norm_num) (const_almost k _ ha)
    (by norm_num) h False (by simp)

/-- Target for `Spec.CubicConeChar3NotReduced`. -/
theorem cubicConeChar3NotReduced : Spec.CubicConeChar3NotReduced.{u} := by
  intro k _ h3 hred
  let l : MvPolynomial (Fin 3) k := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have h3' : (3 : MvPolynomial (Fin 3) k) = 0 := by
    have h := congrArg (MvPolynomial.C (σ := Fin 3)) h3
    rwa [map_ofNat, map_zero] at h
  have hcube : l ^ 3 = fermatEq k ![3, 3, 3] := by
    simp only [fermatEq, Fin.sum_univ_three, l]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) * h3'
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]}) l) :=
    ⟨3, by rw [← map_pow, hcube]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩
  have hl : fermatEq k ![3, 3, 3] ∣ l :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hred.eq_zero _ hnil))
  -- restrict to the line `y = z = 0`: `T³ ∣ T` in `k[T]`
  let ev : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval ![Polynomial.X, 0, 0]
  have h1 : ev (fermatEq k ![3, 3, 3]) = Polynomial.X ^ 3 := by
    simp [ev, fermatEq, Fin.sum_univ_three]
  have h2 : ev l = Polynomial.X := by
    simp [ev, l]
  have hdvd := map_dvd ev hl
  rw [h1, h2] at hdvd
  have := (Polynomial.X_pow_dvd_iff (f := (Polynomial.X : Polynomial k)) (n := 3)).mp hdvd 1
    (by norm_num)
  rw [Polynomial.coeff_X_one] at this
  exact one_ne_zero this

end QHKernels.Tests

end
