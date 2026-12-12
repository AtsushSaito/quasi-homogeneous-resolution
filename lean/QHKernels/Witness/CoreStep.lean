module

/-
Witness/CoreStep.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/RouteCStep.lean.

Instance (all statements except `StepUnits`): the step of Witness/CoreStepLib.lean —
`A = ℚ[x₀, x₁]` with weights `(2, 1)`, `r = 2`, `ω` the reduction modulo 2, and the model
`A″ = ℚ[x₀, x₁t, t⁻²]` of Resolution/StepExists.lean.
* primes of `A″`: the generic point `⊥` (`τ″ ∉ P″`), and for `StepIndexDrop` the ideal `(τ″)` of
  the exceptional divisor (`τ″ ∈ P″`, `y₁ ∉ P″`);
* `StepMeasure`, `StepTermination`: `G = {(x₁ = 0), generic point}`, `R = 2`, `P₀ = (x₁ = 0)`,
  `G″ = {generic point}`;
* `StepCertificates`: `G` = the ideals not containing both variables, `Λ = {id}`, `c = 2`,
  `χ = 1`, `L = 6` (the starting pair of the note).
`StepUnits` needs homogeneous units in all degrees, which a polynomial ring does not have; its
instance is the one named in the statement's own comment: `A = ℚ[x, x⁻¹]` (`AddMonoidAlgebra ℚ ℤ`
with its `ℤ`-grading), `r = 2`, `ρ = 1`.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CoreStepLib
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.RouteC LaurentPolynomial
open scoped LaurentPolynomial

attribute [local instance] stepAGradedAlgebra stepBGradedAlgebra

theorem two_zero_mem_stepLattice : ((2 : ℤ), (0 : ℤ)) ∈ stepLattice stepOmega := by
  rw [mem_stepLattice]; decide

theorem one_one_mem_stepLattice : ((1 : ℤ), (1 : ℤ)) ∈ stepLattice stepOmega := by
  rw [mem_stepLattice]; decide

theorem stepTau_notMem_bot : stepTau ∉ (⊥ : Ideal StepB) :=
  fun h => stepTau_ne_zero (Ideal.mem_bot.1 h)

/-- The good set of the starting pair: the ideals not containing both variables. -/
def certG : Set (Ideal Plane) := {P | ∃ i : Fin 2, (MvPolynomial.X i : Plane) ∉ P}

theorem certG_spec (P : Ideal Plane) (_ : P.IsPrime) (_ : P.IsHomogeneous stepA) (hP : P ∉ certG) :
    ∃ lam ∈ ({AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)),
      ∀ i : Fin 2, (MvPolynomial.X i : Plane) ∉ P → lam (stepWt i) ≤ 0 :=
  ⟨AddMonoidHom.id ℤ, rfl, fun i hi => (hP ⟨i, hi⟩).elim⟩

theorem certLam_spec (lam : ℤ →+ ℤ) (hlam : lam ∈ ({AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ))) :
    0 < lam 1 ∧ (0 : ℤ) ≤ 2 ∧ (∀ i : Fin 2, lam (stepWt i) ≤ 2) ∧
      ((2 : ℕ) : ℤ) * 2 < 6 * lam 1 := by
  obtain rfl : lam = AddMonoidHom.id ℤ := hlam
  refine ⟨one_pos, zero_le_two, fun i => ?_, by norm_num⟩
  fin_cases i <;> simp [stepWt]

/-- The index of the stabiliser lattice of the generic point of the model. -/
noncomputable def stepR'' : ℕ := (stabLattice stepBGrading (⊥ : Ideal StepB)).index

theorem stepR''_spec :
    ∃ P'' ∈ ({⊥} : Set (Ideal StepB)), (stabLattice stepBGrading P'').index = stepR'' :=
  ⟨⊥, rfl, rfl⟩

/-- The `ℤ`-grading of the Laurent polynomial ring `ℚ[x, x⁻¹]`. -/
abbrev laurentA : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ) := AddMonoidAlgebra.grade ℚ

theorem laurentA_units (m : ℤ) :
    ∃ a ∈ laurentA m, ∃ c ∈ laurentA (-m), ∃ N : ℕ, a * c = (1 : AddMonoidAlgebra ℚ ℤ) ^ N :=
  ⟨AddMonoidAlgebra.single m 1, AddMonoidAlgebra.single_mem_grade m 1,
    AddMonoidAlgebra.single (-m) 1, AddMonoidAlgebra.single_mem_grade (-m) 1, 0, by
      rw [AddMonoidAlgebra.single_mul_single, pow_zero, add_neg_cancel, mul_one]
      rfl⟩

theorem stepExists : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (_ : ι →+ ZMod r), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega, trivial⟩⟩

theorem stepAdjoin : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep, trivial⟩⟩

theorem stepGenerators : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (J : Type) (x : J → A) (d : J → ι) (_ : ∀ i, x i ∈ 𝒜 (d i))
    (_ : Algebra.adjoin k (Set.range x) = ⊤), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    Fin 2, MvPolynomial.X, stepWt, X_mem_planeGrading stepWt, adjoin_range_X_plane, trivial⟩⟩

theorem stepFiniteType : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (_ : Algebra.FiniteType k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep, inferInstance, trivial⟩⟩

theorem stepGradeZero : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (p : stepLattice ω) (_ : p.1.2 = 0) (_ : A[T;T⁻¹]), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepPhi, stepB_isStep,
    ⟨(2, 0), two_zero_mem_stepLattice⟩, rfl, C (MvPolynomial.X 0), trivial⟩⟩

theorem stepBelowHomogeneous : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (P'' : Ideal B) (_ : P''.IsPrime), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    ⊥, Ideal.isPrime_bot, trivial⟩⟩

theorem stepBelowPrime : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (κ : Type) (_ : Module.Basis κ ℤ ι) (P'' : Ideal B) (_ : P''.IsPrime), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    Unit, Module.Basis.singleton Unit ℤ, ⊥, Ideal.isPrime_bot, trivial⟩⟩

theorem stepBelowCentre : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (P'' : Ideal B) (_ : P''.IsPrime) (τ : B) (_ : φ τ = T (-(r : ℤ))) (m : ι) (a : A) (_ : a ∈ 𝒜 m)
    (y : B) (_ : φ y = C a * T (stepWeight ω m)), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    ⊥, Ideal.isPrime_bot, stepTau, stepPhi_tau, 1, MvPolynomial.X 1, X_one_mem, stepY 1,
    stepPhi_y_one, trivial⟩⟩

theorem stepOffCentre : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (P'' : Ideal B) (_ : P''.IsPrime) (τ : B) (_ : φ τ = T (-(r : ℤ))) (_ : τ ∉ P''), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    ⊥, Ideal.isPrime_bot, stepTau, stepPhi_tau, stepTau_notMem_bot, trivial⟩⟩

theorem stepOffCentreLaurent : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (p : stepLattice ω) (a : A) (_ : a ∈ 𝒜 p.1.1), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepPhi, stepB_isStep,
    ⟨(1, 1), one_one_mem_stepLattice⟩, MvPolynomial.X 1, X_one_mem, trivial⟩⟩

theorem stepIndexDrop : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (_ : Function.Surjective ω) (P'' : Ideal B) (τ : B) (_ : φ τ = T (-(r : ℤ))) (_ : τ ∈ P'')
    (m : ι) (a : A) (_ : a ∈ 𝒜 m) (y : B) (_ : φ y = C a * T (stepWeight ω m)) (_ : y ∉ P'')
    (_ : ω m ≠ 0), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepPhi, stepB_isStep,
    stepOmega_surjective, Ideal.span {stepTau}, stepTau, stepPhi_tau,
    Ideal.mem_span_singleton_self stepTau, 1, MvPolynomial.X 1, X_one_mem, stepY 1, stepPhi_y_one,
    stepY_one_notMem, stepOmega_one, trivial⟩⟩

theorem stepCertificates : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (κ : Type) (_ : Module.Basis κ ℤ ι) (J : Type) (x : J → A) (d : J → ι) (y : J → B) (τ : B)
    (_ : ∀ i, x i ∈ 𝒜 (d i)) (_ : ∀ i, φ (y i) = C (x i) * T (stepWeight ω (d i)))
    (_ : φ τ = T (-(r : ℤ)))
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (c : (ι →+ ℤ) → ℤ) (χ : ι) (L : ℤ)
    (_ : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → P ∉ G →
      ∃ lam ∈ Λ, ∀ i, x i ∉ P → lam (d i) ≤ 0)
    (_ : ∀ lam ∈ Λ, 0 < lam χ ∧ 0 ≤ c lam ∧ (∀ i, lam (d i) ≤ c lam) ∧ r * c lam < L * lam χ)
    (_ : (r : ℤ) ∣ L), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    Unit, Module.Basis.singleton Unit ℤ, Fin 2, MvPolynomial.X, stepWt, stepY, stepTau,
    X_mem_planeGrading stepWt, stepPhi_y, stepPhi_tau, certG, {AddMonoidHom.id ℤ}, fun _ => 2, 1, 6,
    certG_spec, certLam_spec, ⟨3, rfl⟩, trivial⟩⟩

theorem stepMeasure : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (_ : Function.Surjective ω) (τ : B) (_ : φ τ = T (-(r : ℤ)))
    (G : Set (Ideal A)) (G'' : Set (Ideal B)) (R : ℕ) (P₀ : Ideal A)
    (_ : ∀ P'' ∈ G'', P''.IsPrime ∧ stepBelow 𝒜 r φ P'' ∈ G ∧
      ∃ m, ∃ a ∈ 𝒜 m, ∃ y : B, φ y = C a * T (stepWeight ω m) ∧ ω m ≠ 0 ∧ y ∉ P'')
    (_ : ∀ P ∈ G, (stabLattice 𝒜 P).index ≠ 0 ∧ (stabLattice 𝒜 P).index ≤ R)
    (_ : P₀ ∈ G) (_ : (stabLattice 𝒜 P₀).index = R) (_ : stabLattice 𝒜 P₀ ≤ ω.ker), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    stepOmega_surjective, stepTau, stepPhi_tau, stepG, {⊥}, 2, stepP0, stepG''_spec, stepG_index,
    Or.inl rfl, index_stabLattice_stepP0, stabLattice_stepP0_le, trivial⟩⟩

theorem stepTermination : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (_ : GradedAlgebra ℬ) (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (_ : Function.Surjective ω) (τ : B) (_ : φ τ = T (-(r : ℤ)))
    (G : Set (Ideal A)) (G'' : Set (Ideal B)) (R : ℕ) (P₀ : Ideal A)
    (_ : ∀ P'' ∈ G'', P''.IsPrime ∧ stepBelow 𝒜 r φ P'' ∈ G ∧
      ∃ m, ∃ a ∈ 𝒜 m, ∃ y : B, φ y = C a * T (stepWeight ω m) ∧ ω m ≠ 0 ∧ y ∉ P'')
    (_ : ∀ P ∈ G, (stabLattice 𝒜 P).index ≠ 0 ∧ (stabLattice 𝒜 P).index ≤ R)
    (_ : P₀ ∈ G) (_ : (stabLattice 𝒜 P₀).index = R) (_ : stabLattice 𝒜 P₀ ≤ ω.ker)
    (_ : (stepExtremal 𝒜 G R).Finite) (R'' : ℕ)
    (_ : ∃ P'' ∈ G'', (stabLattice ℬ P'').index = R''), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, stepA,
    stepAGradedAlgebra, 2, inferInstance, stepOmega,
    StepB, inferInstance, inferInstance, stepBGrading, stepBGradedAlgebra, stepPhi, stepB_isStep,
    stepOmega_surjective, stepTau, stepPhi_tau, stepG, {⊥}, 2, stepP0, stepG''_spec, stepG_index,
    Or.inl rfl, index_stabLattice_stepP0, stabLattice_stepP0_le,
    stepExtremal_finite, stepR'', stepR''_spec, trivial⟩⟩

theorem stepUnits : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (r : ℕ) (_ : NeZero r) (ω : ι →+ ZMod r)
    (B : Type) (_ : CommRing B) (_ : Algebra k B) (ℬ : stepLattice ω → Submodule k B)
    (φ : B →ₐ[k] A[T;T⁻¹]) (_ : IsStep 𝒜 ω ℬ φ)
    (_ : 1 < r) (_ : Function.Surjective ω) (ρ : A) (ρ'' : B) (_ : φ ρ'' = C ρ)
    (_ : ∀ m : ι, ∃ a ∈ 𝒜 m, ∃ c ∈ 𝒜 (-m), ∃ N : ℕ, a * c = ρ ^ N) (_ : stepLattice ω), True) :=
  ⟨⟨ℚ, inferInstance, AddMonoidAlgebra ℚ ℤ, inferInstance, inferInstance, ℤ, inferInstance,
    inferInstance, laurentA, inferInstance, 2, inferInstance, stepOmega,
    StepModel laurentA stepOmega, inferInstance, inferInstance,
    stepModelGrading laurentA stepOmega, stepModelHom laurentA stepOmega,
    stepModel_isStep laurentA stepOmega, one_lt_two, stepOmega_surjective, 1, 1,
    by rw [map_one, map_one], laurentA_units, 0, trivial⟩⟩

end QHKernels.Witness

end
