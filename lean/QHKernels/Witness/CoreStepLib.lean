module

/-
Witness/CoreStepLib.lean — one concrete step of route C, used by the non-vacuity witnesses of
Witness/CoreStep.lean.

Instance.  `k = ℚ`, `A = ℚ[x₀, x₁]` graded by `ℤ` with weights `(2, 1)`, `r = 2`,
`ω : ℤ → ZMod 2` the reduction.  The points of `x₁ = 0` (outside the origin) have stabiliser `μ₂`;
the step is the weighted blow-up of that locus, `A″ = ℚ[x₀, x₁t, t⁻²] ⊆ A[t, t⁻¹]`.  The model
`(B, ℬ, φ)` is the one constructed in Resolution/StepExists.lean.

Facts proved here: `B` is a domain; the elements `τ″` and `y_i`; `y₁ ∉ (τ″)` (a point of the
exceptional divisor off the strict transform of `x₁ = 0`); the ideal `P₀ = ker (x₁ ↦ 0)` has
stabiliser lattice `2ℤ = ker ω` of index 2; the lattice of the generic point is `ℤ`.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CoreRing
public import QHKernels.Resolution.StepExists
public import QHKernels.Resolution.StepBelow
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.RouteC LaurentPolynomial
open scoped LaurentPolynomial

/-- The weights `(2, 1)` in `ℤ`. -/
def stepWt : Fin 2 → ℤ := ![2, 1]

/-- The grading of `ℚ[x₀, x₁]` with weights `(2, 1)`. -/
abbrev stepA : ℤ → Submodule ℚ Plane := planeGrading stepWt

@[instance_reducible]
noncomputable def stepAGradedAlgebra : GradedAlgebra stepA :=
  MvPolynomial.weightedGradedAlgebra ℚ stepWt

attribute [local instance] stepAGradedAlgebra

/-- Reduction modulo 2. -/
def stepOmega : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

theorem stepOmega_surjective : Function.Surjective stepOmega := ZMod.intCast_surjective

theorem stepOmega_one : stepOmega 1 ≠ 0 := by decide

theorem stepWeight_one : stepWeight stepOmega 1 = 1 := by decide

/-- The model `A″` of the step. -/
abbrev StepB : Type := StepModel stepA stepOmega

/-- The grading of the model. -/
noncomputable abbrev stepBGrading : stepLattice stepOmega → Submodule ℚ StepB :=
  stepModelGrading stepA stepOmega

/-- The map `A″ → A[T;T⁻¹]`. -/
noncomputable abbrev stepPhi : StepB →ₐ[ℚ] Plane[T;T⁻¹] := stepModelHom stepA stepOmega

@[instance_reducible]
noncomputable def stepBGradedAlgebra : GradedAlgebra stepBGrading :=
  selfGradedAlgebra (stepPiece stepA stepOmega)

attribute [local instance] stepBGradedAlgebra

theorem stepB_isStep : IsStep (B := StepB) stepA stepOmega stepBGrading stepPhi :=
  stepModel_isStep stepA stepOmega

instance stepB_isDomain : IsDomain StepB :=
  Function.Injective.isDomain stepPhi.toRingHom stepB_isStep.1

/-- The element `τ″` of the model. -/
noncomputable def stepTau : StepB := stepB_isStep.exists_tau.choose

theorem stepPhi_tau : stepPhi stepTau = T (-((2 : ℕ) : ℤ)) :=
  stepB_isStep.exists_tau.choose_spec.2

/-- The elements `y_i = x_i t^{ω(x_i)}` of the model. -/
noncomputable def stepY (i : Fin 2) : StepB :=
  (stepB_isStep.exists_y (X_mem_planeGrading stepWt i)).choose

theorem stepPhi_y (i : Fin 2) :
    stepPhi (stepY i) = C (MvPolynomial.X i) * T (stepWeight stepOmega (stepWt i)) :=
  (stepB_isStep.exists_y (X_mem_planeGrading stepWt i)).choose_spec.2

theorem X_one_mem : (MvPolynomial.X 1 : Plane) ∈ stepA 1 := X_mem_planeGrading stepWt 1

theorem X_zero_mem : (MvPolynomial.X 0 : Plane) ∈ stepA 2 := X_mem_planeGrading stepWt 0

theorem stepPhi_y_one : stepPhi (stepY 1) = C (MvPolynomial.X 1) * T (stepWeight stepOmega 1) :=
  stepPhi_y 1

theorem stepTau_ne_zero : stepTau ≠ 0 := by
  intro h
  have h1 := stepPhi_tau
  rw [h, map_zero] at h1
  have h2 : (C (1 : Plane) * T (-((2 : ℕ) : ℤ)) : Plane[T;T⁻¹]) = C 0 * T (-((2 : ℕ) : ℤ)) := by
    rw [map_one, one_mul, ← h1, map_zero, zero_mul]
  exact one_ne_zero (C_mul_T_injective _ h2)

theorem stepY_one_ne_zero : stepY 1 ≠ 0 := by
  intro h
  have h1 := stepPhi_y_one
  rw [h, map_zero] at h1
  have h2 : (C (MvPolynomial.X 1 : Plane) * T (stepWeight stepOmega 1) : Plane[T;T⁻¹])
      = C 0 * T (stepWeight stepOmega 1) := by rw [← h1, map_zero, zero_mul]
  exact MvPolynomial.X_ne_zero (1 : Fin 2) (C_mul_T_injective _ h2)

/-! ### The exceptional divisor: `y₁ ∉ (τ″)` -/

/-- Restriction to the line `x₀ = 0`. -/
noncomputable def lineHom : Plane →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval ![0, Polynomial.X]

theorem X_dvd_lineHom {m : ℤ} (hm : m ≠ 0) {a : Plane} (ha : a ∈ stepA m) :
    Polynomial.X ∣ lineHom a := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have h : Polynomial.eval 0 (lineHom a) = MvPolynomial.aeval (0 : Fin 2 → ℚ) a := by
    change (Polynomial.evalRingHom (0 : ℚ)) (MvPolynomial.aeval ![0, Polynomial.X] a) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext; simp
    · ext i; fin_cases i <;> simp
  rw [h, MvPolynomial.aeval_zero, constantCoeff_eq_zero_of_mem stepWt hm ha, map_zero]

theorem pow_dvd_lineHom_of_mem {m : ℤ} {a : Plane} (ha : a ∈ stepA m) :
    ∃ N : ℕ, (N : ℤ) = stepWeight stepOmega m ∧ Polynomial.X ^ N ∣ lineHom a := by
  refine ⟨(stepOmega m).val, rfl, ?_⟩
  have hlt : (stepOmega m).val < 2 := ZMod.val_lt _
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
  · rw [Nat.lt_one_iff.1 h, pow_zero]; exact one_dvd _
  · rw [h, pow_one]
    refine X_dvd_lineHom ?_ ha
    rintro rfl
    rw [map_zero, ZMod.val_zero] at h
    exact zero_ne_one h

theorem pow_dvd_lineHom_list (l : List (ℤ × Plane)) (hl : ∀ p ∈ l, p.2 ∈ stepA p.1) :
    ∃ N : ℕ, (N : ℤ) = (l.map fun p => stepWeight stepOmega p.1).sum ∧
      Polynomial.X ^ N ∣ lineHom (l.map Prod.snd).prod := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨N, hN, hdvd⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨N', hN', hdvd'⟩ := pow_dvd_lineHom_of_mem (hl p List.mem_cons_self)
    refine ⟨N' + N, by simp [hN, hN'], ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, pow_add]
    exact mul_dvd_mul hdvd' hdvd

theorem pow_dvd_lineHom_of_mem_stepFiltration {n : ℕ} {a : Plane}
    (ha : a ∈ stepFiltration stepA stepOmega n) : Polynomial.X ^ n ∣ lineHom a := by
  have hle : stepFiltration stepA stepOmega n ≤
      ((Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n}).restrictScalars ℚ).comap
        lineHom.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, hn, rfl⟩
    obtain ⟨N, hN, hdvd⟩ := pow_dvd_lineHom_list l hl
    have hnN : n ≤ N := by rw [← hN] at hn; exact_mod_cast hn
    exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ hnN).trans hdvd)
  exact Ideal.mem_span_singleton.1 (hle ha)

/-- The coefficient of `T^n` of an element of the model lies in `I_n`. -/
theorem coeff_stepPhi_mem (b : StepB) (n : ℤ) :
    (stepPhi b).coeff n ∈ stepFiltration stepA stepOmega n := by
  induction b using DirectSum.Decomposition.inductionOn stepBGrading with
  | zero => rw [map_zero]; exact zero_mem _
  | homogeneous b =>
    rename_i p
    obtain ⟨a, -, ha, h⟩ := stepB_isStep.of_mem b.2
    rw [← h, coeff_C_mul_T]
    split_ifs with hp
    · rw [← hp]; exact ha
    · exact zero_mem _
  | add b b' hb hb' =>
    rw [map_add]
    exact add_mem hb hb'

theorem stepY_one_notMem : stepY 1 ∉ Ideal.span {stepTau} := by
  intro h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
  have h1 : stepPhi b * T (-((2 : ℕ) : ℤ)) = C (MvPolynomial.X 1) * T 1 := by
    rw [← stepPhi_tau, ← map_mul, hb, stepPhi_y_one, stepWeight_one]
  have h2 : stepPhi b = C (MvPolynomial.X 1) * T 3 := by
    have : stepPhi b = stepPhi b * T (-((2 : ℕ) : ℤ)) * T 2 := by
      rw [mul_assoc, ← T_add]; simp
    rw [this, h1, mul_assoc, ← T_add]
    rfl
  have h3 := coeff_stepPhi_mem b 3
  rw [h2, coeff_C_mul_T] at h3
  simp only [↓reduceIte] at h3
  have h4 := pow_dvd_lineHom_of_mem_stepFiltration (n := 3) h3
  have h5 : lineHom (MvPolynomial.X 1) = Polynomial.X := by simp [lineHom]
  rw [h5, Polynomial.X_pow_dvd_iff] at h4
  have := h4 1 (by norm_num)
  simp at this

/-! ### Stabiliser lattices -/

/-- Restriction to the line `x₁ = 0`. -/
noncomputable def axisHom : Plane →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval ![Polynomial.X, 0]

/-- The ideal of the line `x₁ = 0` (the locus with stabiliser `μ₂`). -/
noncomputable def stepP0 : Ideal Plane := RingHom.ker (axisHom : Plane →+* Polynomial ℚ)

theorem axisHom_eq_zero {m : ℤ} {a : Plane} (ha : a ∈ stepA m) (hm : stepOmega m ≠ 0) :
    axisHom a = 0 := by
  conv_lhs => rw [a.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hw : Finsupp.weight stepWt d = m := ha (MvPolynomial.mem_support_iff.1 hd)
  have hd1 : d 1 ≠ 0 := by
    intro h0
    apply hm
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [stepWt, h0, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    change ((d 0 • (2 : ℤ) : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨d 0, by simp [mul_comm]⟩
  rw [axisHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two]
  simp [zero_pow hd1]

theorem stabLattice_stepP0 : stabLattice stepA stepP0 = stepOmega.ker := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro m ⟨a, ha, hna⟩
    by_contra h
    exact hna (axisHom_eq_zero ha h)
  · intro m hm
    have h2 : (2 : ℤ) ∈ stabLattice stepA stepP0 := by
      refine AddSubgroup.subset_closure ⟨MvPolynomial.X 0, X_zero_mem, fun h => ?_⟩
      have h' : axisHom (MvPolynomial.X 0) = 0 := h
      simp [axisHom] at h'
    obtain ⟨j, rfl⟩ : ((2 : ℕ) : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).1 hm
    have := zsmul_mem h2 j
    rwa [smul_eq_mul, mul_comm] at this

theorem stabLattice_stepP0_le : stabLattice stepA stepP0 ≤ stepOmega.ker :=
  stabLattice_stepP0.le

theorem index_stabLattice_stepP0 : (stabLattice stepA stepP0).index = 2 := by
  rw [stabLattice_stepP0, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.2 stepOmega_surjective]
  simp

/-- The ideal of `A` below the generic point of the model. -/
noncomputable abbrev stepGeneric : Ideal Plane := stepBelow (B := StepB) stepA 2 stepPhi ⊥

theorem X_one_notMem_stepGeneric : (MvPolynomial.X 1 : Plane) ∉ stepGeneric := by
  intro h
  obtain ⟨b, hb, hφ⟩ := mem_stepPull.1
    ((mem_stepBelow_iff stepB_isStep Ideal.isPrime_bot X_one_mem).1 h)
  rw [Ideal.mem_bot.1 hb, map_zero] at hφ
  have h2 : (MvPolynomial.X 1 : Plane) ^ 2 = 0 :=
    C_mul_T_injective 0 (by rw [T_zero, mul_one, mul_one, ← hφ, map_zero])
  exact MvPolynomial.X_ne_zero (1 : Fin 2) ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem stabLattice_stepGeneric : stabLattice stepA stepGeneric = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro m
  have h1 : (1 : ℤ) ∈ stabLattice stepA stepGeneric :=
    AddSubgroup.subset_closure ⟨MvPolynomial.X 1, X_one_mem, X_one_notMem_stepGeneric⟩
  have := zsmul_mem h1 m
  rwa [smul_eq_mul, mul_one] at this

/-- The good set of the pair before the step: the line `x₁ = 0` and the generic point. -/
noncomputable def stepG : Set (Ideal Plane) := {stepP0, stepGeneric}

theorem stepG_index (P : Ideal Plane) (hP : P ∈ stepG) :
    (stabLattice stepA P).index ≠ 0 ∧ (stabLattice stepA P).index ≤ 2 := by
  rcases hP with rfl | rfl
  · rw [index_stabLattice_stepP0]; exact ⟨two_ne_zero, le_rfl⟩
  · rw [stabLattice_stepGeneric, AddSubgroup.index_top]; exact ⟨one_ne_zero, one_le_two⟩

theorem stepExtremal_finite : (stepExtremal stepA stepG 2).Finite := by
  refine Set.Finite.subset
    (((Set.finite_singleton stepGeneric).insert stepP0).image (stabLattice stepA)) ?_
  rintro N ⟨P, hP, rfl, -⟩
  exact ⟨P, hP, rfl⟩

theorem stepG''_spec (P'' : Ideal StepB) (hP : P'' ∈ ({⊥} : Set (Ideal StepB))) :
    P''.IsPrime ∧ stepBelow (B := StepB) stepA 2 stepPhi P'' ∈ stepG ∧
      ∃ m, ∃ a ∈ stepA m, ∃ y : StepB,
        stepPhi y = C a * T (stepWeight stepOmega m) ∧ stepOmega m ≠ 0 ∧ y ∉ P'' := by
  obtain rfl : P'' = ⊥ := hP
  exact ⟨Ideal.isPrime_bot, Or.inr rfl, 1, MvPolynomial.X 1, X_one_mem, stepY 1, stepPhi_y_one,
    stepOmega_one, fun h => stepY_one_ne_zero (Ideal.mem_bot.1 h)⟩

end QHKernels.Witness

end
