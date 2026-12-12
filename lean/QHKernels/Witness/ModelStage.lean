module

/-
Witness/ModelStage.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/StatementM.lean, Spec/RouteCModel.lean and Spec/RouteCM5.lean (except
`ProjIsoOverUnitLocusRestrict`, see Witness/ModelRees.lean).

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).

Every witness is the `A_1` cone `x y = z²` over `ℚ` with the weights `(1, 3, 2)` (`Model.a1Wt`),
for which the action is not free off the vertex, or a stage of route C built from it
(Witness/ModelLib.lean): the starting stage `Model.wtStart` (valid, not free), the step datum
`Model.wtStep`, the stage `Model.wtStep.next` after one step, the final stage `Model.wtFinal`
(valid, free).  No degenerate instance.
-/
public import QHKernels.Witness.ModelLib
public import QHKernels.Resolution.StepBasic

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples Model
open scoped LaurentPolynomial
open LaurentPolynomial

/-! ### Spec/StatementM.lean -/

theorem statementMScheme : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜)
    (_ : QHSetting k R 𝒜), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    a1Wt_qhSetting, trivial⟩⟩

theorem statementMSchemeIsoOffVertex : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type)
    (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R)
    (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    a1Wt_qhSetting, trivial⟩⟩

/-! ### Spec/RouteCModel.lean -/

theorem stepCone : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (J : Type) (x : J → A) (d : J → ι) (y : J → B) (_ : ∀ i, x i ∈ 𝒜 (d i))
    (_ : ∀ i, φ (y i) = C (x i) * T (stepWeight ω (d i)))
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (c : (ι →+ ℤ) → ℤ)
    (_ : ∀ lam ∈ Λ, ∀ i, lam (d i) ≤ c lam) (_ : RouteCCone 𝒜 G Λ)
    (P'' : Ideal B) (_ : P''.IsPrime) (_ : stepBelow 𝒜 r φ P'' ∈ G)
    (_ : ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'')
    (p : stepLattice ω) (_ : ∀ ξ ∈ stepCertificateSet Λ c, 0 ≤ ξ p.1), True) := by
  have hbot : (⊥ : Ideal wtStep.B) ∈ wtStep.next.G :=
    bot_mem_good wtStep.next wtStep_next_valid a1Wt_gen_one_mem (a1Gen_ne_zero 1)
  obtain ⟨hpr, -, hbel, hi⟩ := hbot
  have hpos := wtStep_next_valid.1.cert_pos
  exact ⟨⟨ℚ, inferInstance, wtStart.A, inferInstance, inferInstance, wtStart.ι, inferInstance,
    inferInstance, wtStart.𝒜, inferInstance, wtStep.r, ⟨by have := wtStep.one_lt; omega⟩,
    wtStep.ω, wtStep.B, inferInstance, inferInstance, wtStep.ℬ, inferInstance, wtStep.φ,
    wtStep.isStep, wtStart.J, wtStart.x, wtStart.d, wtStep.y, wtStart_valid.1.gen_mem,
    wtStep.map_y, wtStart.G, wtStart.Λ, wtStep.c, wtStep.c_bound, wtStart_valid.2, ⊥, hpr, hbel,
    hi, wtStep.χ', fun ξ hξ => (hpos _ ⟨ξ, hξ, rfl⟩).le, trivial⟩⟩

theorem coneGoodSubsetSemistable : Nonempty (Σ' (A : Type) (_ : CommRing A) (ι : Type)
    (_ : AddCommGroup ι) (σ : Type) (_ : SetLike σ A) (𝒜 : ι → σ) (G : Set (Ideal A))
    (Λ : Set (ι →+ ℤ)) (χ : ι) (_ : ∀ lam ∈ Λ, 0 < lam χ) (_ : RouteCCone 𝒜 G Λ)
    (P : Ideal A) (_ : P ∈ G), True) :=
  ⟨⟨wtStart.A, inferInstance, wtStart.ι, inferInstance, Submodule ℚ wtStart.A, inferInstance,
    wtStart.𝒜, wtStart.G, wtStart.Λ, wtStart.χ, wtStart_valid.1.cert_pos, wtStart_valid.2, ⊥,
    bot_mem_good wtStart wtStart_valid a1Wt_gen_one_mem (a1Gen_ne_zero 1), trivial⟩⟩

theorem routeCStageGoodEq : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart, wtStart_valid,
    trivial⟩⟩

theorem routeCStageStart : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜)
    (_ : QHSetting k R 𝒜), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    a1Wt_qhSetting, trivial⟩⟩

theorem routeCStepValid : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ) (_ : RouteCStep s),
    True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart, wtStart_valid, wtStep,
    trivial⟩⟩

theorem routeCStepExists : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ) (_ : ¬ s.Free), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart, wtStart_valid,
    wtStart_not_free, trivial⟩⟩

theorem routeCReachValid : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (s : RouteCStage k R) (t : RouteCStage k R) (_ : s.Valid Ρ)
    (_ : RouteCReach s t), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart, wtStep.next,
    wtStart_valid, wtStep_next_reach, trivial⟩⟩

theorem routeCReachFinal : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart, wtStart_valid,
    trivial⟩⟩

theorem routeCFinalModel : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (Ρ : Set R) (t : RouteCStage k R) (_ : t.Valid Ρ)
    (_ : t.Free) (_ : Ρ.Nonempty) (_ : ∀ ρ ∈ Ρ, ρ ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, _, wtFinal,
    wtFinal_valid, wtFinal_free, ⟨_, a1Wt_gen_one_mem⟩, fun _ h => h.1, trivial⟩⟩

theorem routeCFinalIsoOffVertex : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type)
    (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R)
    (_ : GradedAlgebra 𝒜) (t : RouteCStage k R)
    (_ : t.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}) (_ : t.Free)
    (_ : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    wtFinal, wtFinal_valid, wtFinal_free,
    ⟨3, by decide, a1Gen ℚ 1, a1Wt_isA1Grading.2.2.2.2.1, a1Gen_ne_zero 1⟩, trivial⟩⟩

theorem routeCNamedLoop : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜)
    (_ : QHSetting k R 𝒜), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    a1Wt_qhSetting, trivial⟩⟩

/-! ### Spec/RouteCM5.lean -/

theorem stepLatticeFree : Nonempty (Σ' (ι : Type) (_ : AddCommGroup ι) (r : ℕ)
    (_ : ι →+ ZMod r) (_ : Module.Free ℤ ι) (_ : Module.Finite ℤ ι), True) :=
  ⟨⟨wtStart.ι, inferInstance, wtStep.r, wtStep.ω, wtStart_valid.1.free, wtStart_valid.1.finite,
    trivial⟩⟩

theorem cyclicQuotientExists : Nonempty (Σ' (ι : Type) (_ : AddCommGroup ι)
    (N : AddSubgroup ι) (_ : N.index ≠ 0) (_ : N.index ≠ 1), True) := by
  have h := one_lt_step_n wtStart wtStart_valid wtStep
  have hi := wtStep.index_P₀
  exact ⟨⟨wtStart.ι, inferInstance, stabLattice wtStart.𝒜 wtStep.P₀, by omega, by omega,
    trivial⟩⟩

theorem subgroupsOfIndexFinite : Nonempty (Σ' (ι : Type) (_ : AddCommGroup ι)
    (_ : Module.Finite ℤ ι) (n : ℕ) (_ : n ≠ 0), True) := by
  have h := one_lt_step_n wtStart wtStart_valid wtStep
  exact ⟨⟨wtStart.ι, inferInstance, wtStart_valid.1.finite, wtStep.n, by omega, trivial⟩⟩

theorem stabDegreesGenerated : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (J : Type) (x : J → A) (d : J → ι)
    (_ : ∀ i, x i ∈ 𝒜 (d i)) (_ : Algebra.adjoin k (Set.range x) = ⊤)
    (P : Ideal A) (_ : P.IsPrime) (m : ι) (_ : ∃ a ∈ 𝒜 m, a ∉ P), True) := by
  have := wtStart_valid.1.isDomain
  obtain ⟨a, ha, ha0⟩ :=
    exists_ray_ne_zero wtStart wtStart_valid a1Wt_gen_one_mem (a1Gen_ne_zero 1)
  exact ⟨⟨ℚ, inferInstance, wtStart.A, inferInstance, inferInstance, wtStart.ι, inferInstance,
    inferInstance, wtStart.𝒜, inferInstance, wtStart.J, wtStart.x, wtStart.d,
    wtStart_valid.1.gen_mem, wtStart_valid.1.gen_top, ⊥, Ideal.isPrime_bot, wtStart.χ,
    ⟨a, ha, fun h => ha0 (Ideal.mem_bot.mp h)⟩, trivial⟩⟩

theorem semistableSubsetGood : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (J : Type) (x : J → A) (d : J → ι)
    (_ : ∀ i, x i ∈ 𝒜 (d i)) (_ : Algebra.adjoin k (Set.range x) = ⊤)
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (_ : ∀ lam ∈ Λ, 0 < lam χ)
    (_ : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → P ∉ G →
      ∃ lam ∈ Λ, ∀ i, x i ∉ P → lam (d i) ≤ 0)
    (P : Ideal A) (_ : P.IsPrime) (_ : P.IsHomogeneous 𝒜) (j : ℕ) (f : A) (_ : 0 < j)
    (_ : f ∈ 𝒜 (j • χ)) (_ : f ∉ P), True) := by
  have := wtStart_valid.1.isDomain
  obtain ⟨a, ha, ha0⟩ :=
    exists_ray_ne_zero wtStart wtStart_valid a1Wt_gen_one_mem (a1Gen_ne_zero 1)
  exact ⟨⟨ℚ, inferInstance, wtStart.A, inferInstance, inferInstance, wtStart.ι, inferInstance,
    inferInstance, wtStart.𝒜, inferInstance, wtStart.J, wtStart.x, wtStart.d,
    wtStart_valid.1.gen_mem, wtStart_valid.1.gen_top, wtStart.G, wtStart.Λ, wtStart.χ,
    wtStart_valid.1.cert_pos, wtStart_valid.1.cert, ⊥, Ideal.isPrime_bot,
    Ideal.IsHomogeneous.bot _, 1, a, one_pos, by rwa [one_smul],
    fun h => ha0 (Ideal.mem_bot.mp h), trivial⟩⟩

theorem stepAwaySmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (_ : IsNoetherianRing k)
    (A : Type) (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι)
    (_ : DecidableEq ι) (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r)
    (ω : ι →+ ZMod r) (B : Type) (_ : CommRing B) (_ : Algebra k B)
    (ℬ : stepLattice ω → Submodule k B) (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹])
    (_ : IsStep 𝒜 ω ℬ φ) (m : ι) (h : A) (h'' : B) (_ : h ∈ 𝒜 m) (_ : φ h'' = C (h ^ r))
    (_ : Algebra.Smooth k (Localization.Away h)), True) := by
  have hr : NeZero wtStep.r := ⟨by have := wtStep.one_lt; omega⟩
  obtain ⟨m, h, hh, -, hsm⟩ := wtStart_valid.1.smooth ⊥
    (bot_mem_good wtStart wtStart_valid a1Wt_gen_one_mem (a1Gen_ne_zero 1))
  have hω : wtStep.ω (wtStep.r • m) = 0 := by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hp : ((wtStep.r • m, 0) : wtStart.ι × ℤ) ∈ stepLattice wtStep.ω := by
    rw [stepLattice, AddMonoidHom.mem_ker]
    simp [hω]
  obtain ⟨b, -, hb⟩ := (RouteC.stepGradeZero ℚ wtStart.A wtStart.ι wtStart.𝒜 wtStep.r wtStep.ω
    wtStep.B wtStep.ℬ wtStep.φ wtStep.isStep ⟨_, hp⟩ rfl (C (h ^ wtStep.r))).mpr
    ⟨h ^ wtStep.r, SetLike.pow_mem_graded wtStep.r hh, rfl⟩
  exact ⟨⟨ℚ, inferInstance, inferInstance, wtStart.A, inferInstance, inferInstance, wtStart.ι,
    inferInstance, inferInstance, wtStart.𝒜, inferInstance, wtStep.r, hr, wtStep.ω, wtStep.B,
    inferInstance, inferInstance, wtStep.ℬ, inferInstance, wtStep.φ, wtStep.isStep, m, h, b, hh,
    hb, hsm, trivial⟩⟩

theorem routeCStart : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜)
    (_ : QHSetting k R 𝒜), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, a1Wt, inferInstance,
    a1Wt_qhSetting, trivial⟩⟩

theorem routeCStepInv : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : Algebra k R) (Ρ : Set R) (A : Type) (_ : CommRing A) (_ : Algebra k A) (ι : Type)
    (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜)
    (J : Type) (x : J → A) (d : J → ι) (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι)
    (θ : R →ₐ[k] A) (_ : RouteCInv Ρ 𝒜 x d G Λ χ θ) (n : ℕ) (P₀ : Ideal A) (_ : P₀ ∈ G)
    (_ : ∀ P ∈ G, (stabLattice 𝒜 P).index ≤ n) (_ : (stabLattice 𝒜 P₀).index = n)
    (_ : 1 < n), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, wtStart.A, inferInstance,
    inferInstance, wtStart.ι, inferInstance, inferInstance, wtStart.𝒜, inferInstance, wtStart.J,
    wtStart.x, wtStart.d, wtStart.G, wtStart.Λ, wtStart.χ, wtStart.θ, wtStart_valid.1, wtStep.n,
    wtStep.P₀, wtStep.P₀_mem, wtStep.index_le, wtStep.index_P₀,
    one_lt_step_n wtStart wtStart_valid wtStep, trivial⟩⟩

theorem routeCEnd : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (Ρ : Set R) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (J : Type) (x : J → A) (d : J → ι) (G : Set (Ideal A))
    (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A) (_ : RouteCInv Ρ 𝒜 x d G Λ χ θ)
    (_ : ∀ P ∈ G, stabLattice 𝒜 P = ⊤) (_ : Ρ.Nonempty) (_ : ∀ ρ ∈ Ρ, ρ ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, _, wtFinal.A,
    inferInstance, inferInstance, wtFinal.ι, inferInstance, inferInstance, wtFinal.𝒜,
    inferInstance, wtFinal.J, wtFinal.x, wtFinal.d, wtFinal.G, wtFinal.Λ, wtFinal.χ, wtFinal.θ,
    wtFinal_valid.1, wtFinal_free, ⟨_, a1Wt_gen_one_mem⟩, fun _ h => h.1, trivial⟩⟩

theorem routeCLoop : Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R)
    (_ : IsDomain R) (_ : Algebra k R) (Ρ : Set R) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (J : Type) (x : J → A) (d : J → ι) (G : Set (Ideal A))
    (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A) (_ : RouteCInv Ρ 𝒜 x d G Λ χ θ)
    (_ : Ρ.Nonempty) (_ : ∀ ρ ∈ Ρ, ρ ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, _, wtStart.A,
    inferInstance, inferInstance, wtStart.ι, inferInstance, inferInstance, wtStart.𝒜,
    inferInstance, wtStart.J, wtStart.x, wtStart.d, wtStart.G, wtStart.Λ, wtStart.χ, wtStart.θ,
    wtStart_valid.1, ⟨_, a1Wt_gen_one_mem⟩, fun _ h => h.1, trivial⟩⟩

end QHKernels.Witness

end
