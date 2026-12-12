module

/-
Witness/Tests.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the statements
of Spec/Tests.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).

Instances: `x² + y³ + z⁵` over `ZMod 2` (bad characteristic) for the Fermat lemma with at most one
exponent zero in `k`; `ZMod 2`, `ZMod 3` or `ℚ` for the closed instances; the `A_1` cone over `ℚ`
with weights `(1, 3, 2)` and `(1, 1, 1)` (Witness/ModelLib.lean) for the chains.  No degenerate
instance.
-/
public import QHKernels.Examples.Tests.Instances
public import QHKernels.Examples.Tests.Chain
public import QHKernels.Examples.Tests.ByHandO
public import QHKernels.Witness.ModelLib
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational Model

theorem e8_mul : ∀ i, (![2, 3, 5] : Fin 3 → ℕ) i * (![15, 10, 6] : Fin 3 → ℕ) i = 30 := by
  intro i
  fin_cases i <;> rfl

theorem fermatAlmostIsDomain : Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ)
    (_ : 3 ≤ N) (_ : ∀ i, a i ≠ 0) (_ : ∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0), True) :=
  ⟨⟨ZMod 2, inferInstance, 3, ![2, 3, 5], le_rfl, by decide, Tests.e8_almost (ZMod 2), trivial⟩⟩

theorem fermatAlmostQHSetting : Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ)
    (_ : ∀ i, a i ≠ 0) (_ : ∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0)
    (𝒜 : ℕ → Submodule k (FermatRing k a)) (_ : GradedAlgebra 𝒜) (w : Fin N → ℕ)
    (_ : ∀ i, 0 < w i) (_ : ∀ i, fermatGen k a i ∈ 𝒜 (w i)), True) := by
  obtain ⟨-, 𝒜, inst, hx⟩ := fermatGradingExists (ZMod 2) 3 ![2, 3, 5] ![15, 10, 6] 30 e8_mul
  exact ⟨⟨ZMod 2, inferInstance, 3, ![2, 3, 5], by decide, Tests.e8_almost (ZMod 2), 𝒜, inst,
    ![15, 10, 6], by decide, hx, trivial⟩⟩

theorem fermatAlmostBoth : Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : Fin N → ℕ)
    (w : Fin N → ℕ) (d : ℕ) (_ : 3 ≤ N) (_ : ∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0)
    (_ : 0 < d) (_ : ∀ i, a i * w i = d) (𝒜 : ℕ → Submodule k (FermatRing k a))
    (_ : GradedAlgebra 𝒜) (_ : ∀ i, fermatGen k a i ∈ 𝒜 (w i)), True) := by
  obtain ⟨-, 𝒜, inst, hx⟩ := fermatGradingExists (ZMod 2) 3 ![2, 3, 5] ![15, 10, 6] 30 e8_mul
  exact ⟨⟨ZMod 2, inferInstance, 3, ![2, 3, 5], ![15, 10, 6], 30, le_rfl,
    Tests.e8_almost (ZMod 2), by decide, e8_mul, 𝒜, inst, hx, trivial⟩⟩

theorem e8BadCharBoth : Nonempty (Σ' (k : Type) (_ : Field k)
    (_ : (2 : k) = 0 ∨ (3 : k) = 0 ∨ (5 : k) = 0), True) :=
  ⟨⟨ZMod 2, inferInstance, Or.inl (by decide), trivial⟩⟩

theorem cubicConeBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) ≠ 0), True) :=
  ⟨⟨ZMod 2, inferInstance, by decide, trivial⟩⟩

theorem quarticWeightedBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0), True) :=
  ⟨⟨ZMod 3, inferInstance, by decide, trivial⟩⟩

theorem fermatConeBoth : Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (a : ℕ) (_ : 3 ≤ N)
    (_ : (a : k) ≠ 0), True) :=
  ⟨⟨ZMod 3, inferInstance, 4, 5, by decide, by decide, trivial⟩⟩

theorem conicConeBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0), True) :=
  ⟨⟨ZMod 3, inferInstance, by decide, trivial⟩⟩

theorem quarticConeBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0), True) :=
  ⟨⟨ZMod 3, inferInstance, by decide, trivial⟩⟩

theorem cubicThreefoldBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) ≠ 0), True) :=
  ⟨⟨ZMod 2, inferInstance, by decide, trivial⟩⟩

theorem quarticThreefoldBoth : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (2 : k) ≠ 0), True) :=
  ⟨⟨ZMod 3, inferInstance, by decide, trivial⟩⟩

theorem cubicConeChar3NotReduced : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) = 0),
    True) :=
  ⟨⟨ZMod 3, inferInstance, by decide, trivial⟩⟩

theorem a1WeightedChain : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 3 2), True) :=
  ⟨⟨ℚ, inferInstance, a1Wt, inferInstance, a1Wt_isA1Grading, trivial⟩⟩

theorem cubicConeChain : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) ≠ 0)
    (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) (_ : GradedAlgebra 𝒜)
    (_ : ∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1), True) := by
  have h : ∀ i, (![3, 3, 3] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨-, 𝒜, inst, hx⟩ := fermatGradingExists (ZMod 2) 3 ![3, 3, 3] (fun _ => 1) 3 h
  exact ⟨⟨ZMod 2, inferInstance, by decide, 𝒜, inst, hx, trivial⟩⟩

theorem a1StdCechByHand : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1) (_ : ℕ)
    (p : ℕ) (_ : 2 ≤ p), True) :=
  ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, 0, 2, le_rfl, trivial⟩⟩

theorem a1StdVanishingByHand : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1)
    (s t : RouteCStage k (A1Cone k)) (_ : s.IsStart 𝒜)
    (_ : s.Valid {ρ : A1Cone k | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}) (_ : RouteCReach s t)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] t.A) (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A)) (i : ℕ) (_ : 0 < i),
    True) := by
  obtain ⟨s, hs, hsv⟩ := RouteC.routeCStageStart ℚ (A1Cone ℚ) a1Std a1Std_qhSetting
  obtain ⟨S, i1, i2, ℬ, i3, φ, ψ, hray, -⟩ := ProjCoh.rayModelExists ℚ _ _ s hsv
  exact ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, s, s, hs, hsv,
    RouteCReach.refl, S, i1, i2, ℬ, i3, φ, hray, 1, one_pos, trivial⟩⟩

end QHKernels.Witness

end
