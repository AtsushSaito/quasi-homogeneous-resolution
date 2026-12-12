module

/-
Witness/RatPoly.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for ring-level
statements of Spec/RationalO.lean, Spec/RationalOmega.lean, Spec/RationalOmega2.lean,
Spec/RationalOmega3Proj.lean and Spec/RationalOmega3Step.lean.

Instance used everywhere: the polynomial ring `P = ℚ[X_0, X_1]`, graded by `ℕ` or by `ℤ` with
both variables of weight `1`, and the family `X_0, X_1`.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Spec.RationalO
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.Spec.RationalOmega3Step
public import QHKernels.TopForms.Chain.PolyTop
public import QHKernels.Resolution.M2Graded

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec MvPolynomial

/-- `ℚ[X_0, X_1]`. -/
abbrev Rat.P : Type := MvPolynomial (Fin 2) ℚ

/-- The ℕ-grading of `P` with both variables of weight `1`. -/
noncomputable abbrev Rat.gN : ℕ → Submodule ℚ Rat.P :=
  weightedHomogeneousSubmodule ℚ (fun _ : Fin 2 => (1 : ℕ))

/-- The ℤ-grading of `P` with both variables of weight `1`. -/
noncomputable abbrev Rat.gZ : ℤ → Submodule ℚ Rat.P :=
  weightedHomogeneousSubmodule ℚ (fun _ : Fin 2 => (1 : ℤ))

noncomputable instance Rat.gNGraded : GradedAlgebra Rat.gN := weightedGradedAlgebra ℚ _

noncomputable instance Rat.gZGraded : GradedAlgebra Rat.gZ := weightedGradedAlgebra ℚ _

theorem Rat.X_mem_gN (i : Fin 2) : (X i : Rat.P) ∈ Rat.gN 1 :=
  (mem_weightedHomogeneousSubmodule ℚ _ _ _).mpr (isWeightedHomogeneous_X ℚ _ i)

theorem Rat.X_mem_gZ (i : Fin 2) : (X i : Rat.P) ∈ Rat.gZ 1 :=
  (mem_weightedHomogeneousSubmodule ℚ _ _ _).mpr (isWeightedHomogeneous_X ℚ _ i)

theorem Rat.X_mem_gZ_smul (i : Fin 2) : (X i : Rat.P) ∈ Rat.gZ ((1 : ℕ) • (1 : ℤ)) := by
  rw [one_smul]
  exact Rat.X_mem_gZ i

theorem Rat.X_sq_mem_gZ_smul (i : Fin 2) : (X i ^ 2 : Rat.P) ∈ Rat.gZ ((2 : ℕ) • (1 : ℤ)) :=
  SetLike.pow_mem_graded 2 (Rat.X_mem_gZ i)

/-- The ideals `(X_0, X_1)` and `(X_0², X_1²)` have the same radical. -/
theorem Rat.radical_eq :
    (Ideal.span (Set.range fun i : Fin 2 => (X i : Rat.P))).radical =
      (Ideal.span (Set.range fun i : Fin 2 => (X i ^ 2 : Rat.P))).radical := by
  refine le_antisymm (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr ?_))
    (Ideal.radical_mono (Ideal.span_le.mpr ?_))
  · rintro _ ⟨i, rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨2, Ideal.subset_span (Set.mem_range_self i)⟩
  · rintro _ ⟨i, rfl⟩
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) 2 two_pos

theorem reesStartCechDegreeZeroFinite :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (τ : Type) (_ : SetLike τ R)
      (_ : AddSubgroupClass τ R) (𝒜 : ℕ → τ) (_ : GradedRing 𝒜) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (f : J → R) (deg : J → ℕ) (_ : ∀ j, f j ∈ 𝒜 (deg j)) (_ : ℕ), True) :=
  ⟨⟨Rat.P, inferInstance, Submodule ℚ Rat.P, inferInstance, inferInstance, Rat.gN, inferInstance,
    Fin 2, inferInstance, inferInstance, fun i => X i, fun _ => 1, Rat.X_mem_gN, 2, trivial⟩⟩

theorem locCechRadicalIff :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
      (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (χ : ι) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (F : J → A) (m : J → ℕ) (J' : Type) (_ : LinearOrder J') (_ : Finite J')
      (F' : J' → A) (m' : J' → ℕ) (_ : ∀ j, F j ∈ 𝒜 (m j • χ)) (_ : ∀ j, F' j ∈ 𝒜 (m' j • χ))
      (_ : (Ideal.span (Set.range F)).radical = (Ideal.span (Set.range F')).radical) (_ : ℕ),
      True) :=
  ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, inferInstance, ℤ, inferInstance,
    inferInstance, Rat.gZ, inferInstance, 1, Fin 2, inferInstance, inferInstance, fun i => X i,
    fun _ => 1, Fin 2, inferInstance, inferInstance, fun i => X i ^ 2, fun _ => 2,
    Rat.X_mem_gZ_smul, Rat.X_sq_mem_gZ_smul, Rat.radical_eq, 2, trivial⟩⟩

theorem localCohPieceIffLocCech :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (_ : IsDomain R) (τ : Type) (_ : SetLike τ R)
      (_ : AddSubgroupClass τ R) (𝒜 : ℕ → τ) (_ : GradedRing 𝒜) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (x : J → R) (e : J → ℕ) (_ : ∀ j, x j ∈ 𝒜 (e j)) (_ : ∀ j, x j ≠ 0)
      (_ : ℕ) (_ : ℤ), True) :=
  ⟨⟨Rat.P, inferInstance, inferInstance, Submodule ℚ Rat.P, inferInstance, inferInstance, Rat.gN,
    inferInstance, Fin 2, inferInstance, inferInstance, fun i => X i, fun _ => 1, Rat.X_mem_gN,
    fun i => X_ne_zero i, 0, 0, trivial⟩⟩

/-- The trivial twist: `M = R = P`, `ρ = id`, `a = 0`, the ℤ-grading on both sides. -/
theorem locCechTwistIff :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (J : Type) (_ : LinearOrder J) (x : J → R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M) (ρ : M →ₗ[R] R)
      (𝒢 : ℤ → AddSubgroup M) (𝒜 : ℤ → AddSubgroup R) (e : J → ℤ) (a : ℤ)
      (_ : ∀ (j : J) (n : ℤ), ∀ y ∈ 𝒢 n, x j • y ∈ 𝒢 (n + e j))
      (_ : ∀ (j : J) (y : M), ρ y = 0 → ∃ m : ℕ, x j ^ m • y = 0)
      (_ : ∀ (n : ℤ), ∀ y ∈ 𝒢 n, ρ y ∈ 𝒜 (n + a))
      (_ : ∀ (j : J) (n : ℤ), ∀ r ∈ 𝒜 (n + a), ∃ m : ℕ, ∃ y ∈ 𝒢 (n + m * e j),
        ρ y = x j ^ m * r) (_ : ℤ) (p : ℕ) (_ : 2 ≤ p), True) := by
  refine ⟨⟨Rat.P, inferInstance, Fin 2, inferInstance, fun i => X i, Rat.P, inferInstance,
    inferInstance, LinearMap.id, fun n => (Rat.gZ n).toAddSubgroup,
    fun n => (Rat.gZ n).toAddSubgroup, fun _ => 1, 0, ?_, ?_, ?_, ?_, 0, 2, le_rfl, trivial⟩⟩
  · intro j n y hy
    have h := SetLike.GradedMul.mul_mem (Rat.X_mem_gZ j) (show y ∈ Rat.gZ n from hy)
    rw [add_comm] at h
    exact h
  · intro j y hy
    exact ⟨0, by simpa using hy⟩
  · intro n y hy
    rw [add_zero]
    exact hy
  · intro j n r hr
    rw [add_zero] at hr
    exact ⟨0, r, by simpa using hr, by simp⟩

theorem kaehlerTopPieceSmul :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (ι : Type) (_ : AddCommMonoid ι) (σ : Type) (_ : SetLike σ A) (_ : AddSubmonoidClass σ A)
      (𝒜 : ι → σ) (_ : SetLike.GradedMonoid 𝒜) (d : ℕ) (p m : ι) (a : A) (_ : a ∈ 𝒜 p)
      (y : ⋀[A]^d Ω[A⁄k]) (_ : y ∈ kaehlerTopPiece k 𝒜 d m), True) := by
  refine ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, ℕ, inferInstance,
    Submodule ℚ Rat.P, inferInstance, inferInstance, Rat.gN, inferInstance, 1, 1, 1, X 0,
    Rat.X_mem_gN 0,
    (1 : Rat.P) • exteriorPower.ιMulti Rat.P 1 (fun _ => KaehlerDifferential.D ℚ Rat.P (X 0)),
    ?_, trivial⟩⟩
  exact AddSubgroup.subset_closure ⟨0, 1, fun _ => 1, fun _ => X 0, SetLike.GradedOne.one_mem,
    fun _ => Rat.X_mem_gN 0, by simp, rfl⟩

theorem kaehlerTopPieceSpan :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (ι : Type) (_ : AddCommMonoid ι) (_ : DecidableEq ι) (σ : Type) (_ : SetLike σ A)
      (_ : AddSubgroupClass σ A) (𝒜 : ι → σ) (_ : GradedRing 𝒜) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, ℕ, inferInstance, inferInstance,
    Submodule ℚ Rat.P, inferInstance, inferInstance, Rat.gN, inferInstance, 2, trivial⟩⟩

/-- The isomorphism `⋀² Ω_{P/ℚ} ≅ P` of `polyTopFormEquiv`, with the gradings on both sides. -/
theorem locCechExactOfLinearEquiv :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (J : Type) (_ : LinearOrder J) (_ : J → R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M) (N : Type) (_ : AddCommGroup N)
      (_ : Module R N) (e : M ≃ₗ[R] N) (𝒢 : ℤ → AddSubgroup M) (ℋ : ℤ → AddSubgroup N)
      (_ : J → ℤ) (_ : ∀ n, ∀ y ∈ 𝒢 n, e y ∈ ℋ n) (_ : ∀ n, ∀ z ∈ ℋ n, e.symm z ∈ 𝒢 n)
      (_ : ℤ) (_ : ℕ), True) := by
  obtain ⟨Φ, -, h1, h2⟩ := RationalOmega2.polyTopFormEquiv ℚ 2 (fun _ => (1 : ℤ))
  exact ⟨⟨Rat.P, inferInstance, Fin 2, inferInstance, fun i => X i,
    ⋀[Rat.P]^2 Ω[Rat.P⁄ℚ], inferInstance, inferInstance, Rat.P, inferInstance, inferInstance, Φ,
    kaehlerTopPiece ℚ Rat.gZ 2,
    fun m => (Rat.gZ (m - ∑ _i : Fin 2, (1 : ℤ))).toAddSubgroup, fun _ => 1, h1, h2, 0, 2,
    trivial⟩⟩

theorem kOmegaMonoExact :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (n : ℕ) (wt : Fin n → ℤ) (J : Type)
      (_ : LinearOrder J) (_ : Fintype J) (ι : J → Fin n) (_ : Function.Injective ι)
      (_ : ∀ j, 0 < wt (ι j)) (_ : ∀ i, i ∉ Set.range ι → wt i ≤ 0) (m : ℤ)
      (_ : (∑ i, wt i) - (∑ j, wt (ι j)) < m) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, 2, fun _ => 1, Fin 2, inferInstance, inferInstance, id,
    Function.injective_id, fun _ => one_pos, fun i hi => (hi ⟨i, rfl⟩).elim, 1, by simp, 2,
    trivial⟩⟩

theorem kOmegaMonoDegreeZero :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (N : ℕ) (ω : Fin N → ℕ) (_ : ∃ i, ω i ≠ 0)
      (_ : ⋀[MvPolynomial (Fin (N + 1)) k]^(N + 1) Ω[MvPolynomial (Fin (N + 1)) k⁄k]), True) :=
  ⟨⟨ℚ, inferInstance, 1, fun _ => 1, ⟨0, one_ne_zero⟩,
    exteriorPower.ιMulti _ 2 (fun j => KaehlerDifferential.D ℚ _ (X j)), trivial⟩⟩

theorem rayOmegaRadicalIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (A : Type) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
      (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (χ : ι) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (F : J → A) (m : J → ℕ) (J' : Type) (_ : LinearOrder J') (_ : Finite J')
      (F' : J' → A) (m' : J' → ℕ) (_ : ∀ j, F j ∈ 𝒜 (m j • χ)) (_ : ∀ j, F' j ∈ 𝒜 (m' j • χ))
      (_ : (Ideal.span (Set.range F)).radical = (Ideal.span (Set.range F')).radical) (_ : ℕ),
      True) :=
  ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, inferInstance, ℤ, inferInstance,
    inferInstance, Rat.gZ, inferInstance, 1, Fin 2, inferInstance, inferInstance, fun i => X i,
    fun _ => 1, Fin 2, inferInstance, inferInstance, fun i => X i ^ 2, fun _ => 2,
    Rat.X_mem_gZ_smul, Rat.X_sq_mem_gZ_smul, Rat.radical_eq, 2, trivial⟩⟩

theorem kaehlerTopAwayPiece :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
      (_ : GradedAlgebra 𝒜) (x : A) (ε : ι) (_ : x ∈ 𝒜 ε) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    Rat.gZ, inferInstance, X 0, 1, Rat.X_mem_gZ 0, 2, trivial⟩⟩

theorem awayKaehlerTopPiece :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
      (_ : GradedAlgebra 𝒜) (δ : ι) (f : A) (_ : f ∈ 𝒜 δ)
      (𝒜' : ι → Submodule k (Localization.Away f))
      (_ : ∀ (m : ι) (x : Localization.Away f), x ∈ 𝒜' m ↔ ∃ n : ℕ, ∃ a ∈ 𝒜 (m + n • δ),
        x * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a)
      (_ : ℕ), True) := by
  obtain ⟨𝒢, -, h⟩ := RouteC.awayGradingExists ℚ Rat.P ℤ Rat.gZ 1 (X 0) (Rat.X_mem_gZ 0)
  exact ⟨⟨ℚ, inferInstance, Rat.P, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    Rat.gZ, inferInstance, 1, X 0, Rat.X_mem_gZ 0, 𝒢, h, 2, trivial⟩⟩

/-- `S = P[1/X_0]`, a localisation of `P = ℚ[X_0, X_1]`. -/
theorem etaleKaehlerBasis :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (κ : Type) (S : Type) (_ : CommRing S)
      (_ : Algebra k S) (_ : Algebra (MvPolynomial κ k) S)
      (_ : IsScalarTower k (MvPolynomial κ k) S)
      (_ : Algebra.FormallyEtale (MvPolynomial κ k) S), True) :=
  ⟨⟨ℚ, inferInstance, Fin 2, Localization.Away (X 0 : Rat.P), inferInstance, inferInstance,
    inferInstance, inferInstance,
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X 0 : Rat.P)), trivial⟩⟩

end QHKernels.Witness

end
