module

/-
Witness/ModelLib.lean — reusable instances for the non-vacuity witnesses of the statements of
Spec/RouteCModel.lean, Spec/RouteCM5.lean, Spec/RouteCM2.lean (gate step 8 of scripts/verify.sh).

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).

Content.  Over `k = ℚ`:
* `a1Std`, `a1Wt`: the gradings of the `A_1` cone `x y = z²` with weights `(1, 1, 1)` and
  `(1, 3, 2)` (chosen from `a1ConeGradingExists`), with `QHSetting`.
* `wtStart`: a starting stage (`IsStart`) for the weights `(1, 3, 2)`, valid; it is NOT free
  (`wtStart_not_free`: the point `x = z = s = 0` has stabiliser lattice inside `3ℤ`).
* `wtStep`: a step datum from `wtStart`; `wtStep.next` is a stage reached by one step.
* `wtFinal`: a valid stage reachable from `wtStart` that is free on its good set.
All names are in the namespace `QHKernels.Witness.Model`.
* General facts about valid stages (`exists_ray_ne_zero`, `bot_mem_good`, `one_lt_step_n`).
-/
public import QHKernels.Resolution.ModelMain
public import QHKernels.Examples.Basic.A1Main
public import QHKernels.Examples.Basic.A1Grading
public import QHKernels.Examples.Basic.A1Weighted
public import QHKernels.Examples.Rational.Main

@[expose] public section

namespace QHKernels.Witness.Model

open QHKernels.Spec QHKernels.Examples QHKernels.RouteC Polynomial

/-! ### The `A_1` cone over `ℚ` with weights `(1, 1, 1)` and `(1, 3, 2)` -/

/-- The grading of the `A_1` cone over `ℚ` with weights `(1, 1, 1)`. -/
noncomputable def a1Std : ℕ → Submodule ℚ (A1Cone ℚ) :=
  Classical.choose (a1ConeGradingExists ℚ 1 1 1 rfl)

noncomputable instance a1Std.gradedAlgebra : GradedAlgebra a1Std :=
  Classical.choose (Classical.choose_spec (a1ConeGradingExists ℚ 1 1 1 rfl))

theorem a1Std_isA1Grading : IsA1Grading a1Std 1 1 1 :=
  ⟨one_pos, one_pos, one_pos,
    Classical.choose_spec (Classical.choose_spec (a1ConeGradingExists ℚ 1 1 1 rfl))⟩

theorem a1Std_qhSetting : QHSetting ℚ (A1Cone ℚ) a1Std :=
  a1ConeQHSetting ℚ a1Std 1 1 1 a1Std_isA1Grading

/-- The grading of the `A_1` cone over `ℚ` with weights `(1, 3, 2)`. -/
noncomputable def a1Wt : ℕ → Submodule ℚ (A1Cone ℚ) :=
  Classical.choose (a1ConeGradingExists ℚ 1 3 2 rfl)

noncomputable instance a1Wt.gradedAlgebra : GradedAlgebra a1Wt :=
  Classical.choose (Classical.choose_spec (a1ConeGradingExists ℚ 1 3 2 rfl))

theorem a1Wt_isA1Grading : IsA1Grading a1Wt 1 3 2 :=
  ⟨one_pos, by decide, by decide,
    Classical.choose_spec (Classical.choose_spec (a1ConeGradingExists ℚ 1 3 2 rfl))⟩

theorem a1Wt_qhSetting : QHSetting ℚ (A1Cone ℚ) a1Wt :=
  a1ConeQHSetting ℚ a1Wt 1 3 2 a1Wt_isA1Grading

theorem a1Gen_ne_zero (i : Fin 3) : a1Gen ℚ i ≠ 0 := ExamplesRational.a1Gen_ne_zero ℚ i

/-- `y` is a non-zero homogeneous element of positive degree for the weights `(1, 3, 2)`. -/
theorem a1Wt_gen_one_mem :
    a1Gen ℚ 1 ∈ {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} :=
  ⟨a1Gen_ne_zero 1, 3, by decide, a1Wt_isA1Grading.2.2.2.2.1⟩

/-! ### Valid stages in general -/

section Stage

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {Ρ : Set R}
  (s : RouteCStage k R)

/-- A valid stage has a non-zero element of the degree of its ray, if `Ρ` has a non-zero
element. -/
theorem exists_ray_ne_zero (hs : s.Valid Ρ) {ρ : R} (hρ : ρ ∈ Ρ) (hρ0 : ρ ≠ 0) :
    ∃ a ∈ s.𝒜 s.χ, a ≠ 0 := by
  have := hs.1.isDomain
  obtain ⟨a, ha, c, -, N, h⟩ := hs.1.units ρ hρ s.χ
  refine ⟨a, ha, ?_⟩
  rintro rfl
  rw [zero_mul] at h
  exact pow_ne_zero N ((map_ne_zero_iff _ hs.1.base_injective).mpr hρ0) h.symm

/-- The generic point of a valid stage lies in its good set. -/
theorem bot_mem_good (hs : s.Valid Ρ) {ρ : R} (hρ : ρ ∈ Ρ) (hρ0 : ρ ≠ 0) :
    (⊥ : Ideal s.A) ∈ s.G := by
  have := hs.1.isDomain
  obtain ⟨a, ha, ha0⟩ := exists_ray_ne_zero s hs hρ hρ0
  rw [routeCStageGoodEq k R Ρ s hs]
  refine ⟨Ideal.isPrime_bot, Ideal.IsHomogeneous.bot _, fun h => ha0 ?_⟩
  have h1 : a ∈ rayIrrelevant s.𝒜 s.χ :=
    Ideal.subset_span ⟨1, one_pos, by rwa [one_smul]⟩
  exact (Ideal.mem_bot).mp (h h1)

/-- The index `n` of a step datum from a valid stage is `> 1`. -/
theorem one_lt_step_n (hs : s.Valid Ρ) (D : RouteCStep s) : 1 < D.n := by
  have h0 := hs.1.index_ne_zero D.P₀ D.P₀_mem
  rw [D.index_P₀] at h0
  have h1 : D.n ≠ 1 := by
    intro h
    have htop : stabLattice s.𝒜 D.P₀ = ⊤ := AddSubgroup.index_eq_one.mp (D.index_P₀.trans h)
    have hker : D.ω.ker = ⊤ := top_le_iff.mp (htop ▸ D.P₀_le)
    obtain ⟨m, hm⟩ := D.surjective 1
    have hz : D.ω m = 0 := AddMonoidHom.mem_ker.mp (hker ▸ AddSubgroup.mem_top m)
    have : Fact (1 < D.r) := ⟨D.one_lt⟩
    exact one_ne_zero (hm.symm.trans hz)
  omega

end Stage

/-! ### The stages of the `A_1` cone with weights `(1, 3, 2)` -/

theorem wtStart_exists : ∃ s : RouteCStage ℚ (A1Cone ℚ), s.IsStart a1Wt ∧
    s.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} :=
  routeCStageStart ℚ (A1Cone ℚ) a1Wt a1Wt_qhSetting

/-- A starting stage of the `A_1` cone with weights `(1, 3, 2)`. -/
noncomputable def wtStart : RouteCStage ℚ (A1Cone ℚ) := Classical.choose wtStart_exists

theorem wtStart_isStart : wtStart.IsStart a1Wt := (Classical.choose_spec wtStart_exists).1

theorem wtStart_valid : wtStart.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} :=
  (Classical.choose_spec wtStart_exists).2

/-- A starting stage for the weights `(1, 3, 2)` is not free on its good set: at the point
`x = z = s = 0` only the degrees divisible by `3` occur. -/
theorem not_free_of_isStart (s : RouteCStage ℚ (A1Cone ℚ)) (hs : s.IsStart a1Wt) : ¬ s.Free := by
  obtain ⟨ℬ, inst, n, f, deg, θ, hℬ, hf, hgen, hθ, rfl⟩ := hs
  intro hfree
  have key : ∀ (m : ℤ) (p : (A1Cone ℚ)[X]), p ∈ ℬ m ↔ p ∈ reesPiece a1Wt m := fun m p => by
    rw [← SetLike.mem_coe, hℬ]
  let P : Ideal (A1Cone ℚ)[X] := Ideal.span {X, C (a1Gen ℚ 0), C (a1Gen ℚ 2)}
  have hPeq : P = (a1Line ℚ).comap (constantCoeff : (A1Cone ℚ)[X] →+* A1Cone ℚ) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ (rfl | rfl | rfl)
      · simp
      · simpa using a1Gen_zero_mem ℚ
      · simpa using a1Gen_two_mem ℚ
    · intro p hp
      have hp' : p.coeff 0 ∈ a1Line ℚ := hp
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hp'
      rw [← divX_mul_X_add p, ← hab]
      refine add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) ?_
      rw [C_add, C_mul, C_mul]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hprime : P.IsPrime := by
    rw [hPeq]
    have := a1Line_isPrime ℚ
    exact Ideal.comap_isPrime _ _
  have hhom : P.IsHomogeneous ℬ := by
    refine Ideal.homogeneous_span ℬ _ ?_
    rintro _ (rfl | rfl | rfl)
    · exact ⟨-1, (key _ _).mpr (X_mem_reesSub a1Wt)⟩
    · exact ⟨((1 : ℕ) : ℤ), (key _ _).mpr (C_mem_reesSub a1Wt a1Wt_isA1Grading.2.2.2.1)⟩
    · exact ⟨((2 : ℕ) : ℤ), (key _ _).mpr (C_mem_reesSub a1Wt a1Wt_isA1Grading.2.2.2.2.2)⟩
  have hy : C (a1Gen ℚ 1) ∉ P := by
    rw [hPeq, Ideal.mem_comap]
    simpa using a1Gen_one_notMem ℚ
  have htop : stabLattice ℬ P = ⊤ :=
    hfree P ⟨hprime, hhom, 3, a1Gen ℚ 1, by decide, a1Wt_isA1Grading.2.2.2.2.1, hy⟩
  have hle : stabLattice ℬ P ≤ AddSubgroup.zmultiples (3 : ℤ) := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro m ⟨a, ha, haP⟩
    have ha' := (key m a).mp ha 0
    have haP' : a.coeff 0 ∉ a1Line ℚ := by
      rw [hPeq] at haP
      exact haP
    rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
    by_cases hm : 0 ≤ m
    · have h3 := dvd_of_mem_of_notMem a1Wt a1Wt_isA1Grading (ha'.1 (by simpa using hm)) haP'
      simp only [Nat.cast_zero, add_zero] at h3
      omega
    · exact absurd (by rw [ha'.2 (by simpa using hm)]; exact zero_mem _) haP'
  have h1 : (1 : ℤ) ∈ AddSubgroup.zmultiples (3 : ℤ) := hle (htop ▸ AddSubgroup.mem_top 1)
  rw [Int.mem_zmultiples_iff] at h1
  omega

theorem wtStart_not_free : ¬ wtStart.Free := not_free_of_isStart wtStart wtStart_isStart

/-- A step datum from the starting stage (it exists because the stage is not free). -/
noncomputable def wtStep : RouteCStep wtStart :=
  Classical.choice (routeCStepExists ℚ (A1Cone ℚ) _ wtStart wtStart_valid wtStart_not_free)

theorem wtStep_next_valid :
    wtStep.next.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} :=
  (routeCStepValid ℚ (A1Cone ℚ) _ wtStart wtStart_valid wtStep).1

theorem wtStep_next_reach : RouteCReach wtStart wtStep.next :=
  RouteCReach.step RouteCReach.refl wtStep

theorem wtFinal_exists : ∃ t : RouteCStage ℚ (A1Cone ℚ), RouteCReach wtStart t ∧
    t.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} ∧ t.Free :=
  routeCReachFinal ℚ (A1Cone ℚ) _ wtStart wtStart_valid

/-- A valid stage reachable from the starting stage that is free on its good set. -/
noncomputable def wtFinal : RouteCStage ℚ (A1Cone ℚ) := Classical.choose wtFinal_exists

theorem wtFinal_reach : RouteCReach wtStart wtFinal := (Classical.choose_spec wtFinal_exists).1

theorem wtFinal_valid : wtFinal.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n} :=
  (Classical.choose_spec wtFinal_exists).2.1

theorem wtFinal_free : wtFinal.Free := (Classical.choose_spec wtFinal_exists).2.2

end QHKernels.Witness.Model

end
