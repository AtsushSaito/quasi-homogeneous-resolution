module

/-
Resolution/StepExists.lean — proof of `Spec.StepExists` (task T055, milestone M4 of
lean/PLAN-scheme-M.md): a graded model of the step `A ↦ A″`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Construction.  For `p = (m, n) ∈ stepLattice ω` let `stepPiece 𝒜 ω p ⊆ A[T;T⁻¹]` be the set of
`C a * T n`, `a ∈ 𝒜 m ⊓ I_n`.  These submodules form a graded monoid, so their abstract direct sum
`⨁ p, stepPiece 𝒜 ω p` is a commutative `k`-algebra; it is graded by the images of the summands
(`selfGradedAlgebra`), and the canonical map to `A[T;T⁻¹]` is injective because a Laurent
polynomial determines its coefficients and an element of `A` its homogeneous components.
-/
public import QHKernels.Resolution.StepBasic
public import Mathlib.Algebra.DirectSum.Internal

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v

section SelfGraded

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
  {J : Type*} [DecidableEq J] [AddCommMonoid J] (F : J → Submodule k S) [SetLike.GradedMonoid F]

/-- The abstract direct sum of a graded-monoid family of submodules is graded by the images of
its summands. -/
@[instance_reducible]
noncomputable def selfGradedAlgebra :
    GradedAlgebra (fun i => LinearMap.range (DirectSum.lof k J (fun i => F i) i)) where
  one_mem := ⟨⟨1, SetLike.GradedOne.one_mem⟩, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨⟨(a : S) * (b : S), SetLike.mul_mem_graded a.2 b.2⟩, ?_⟩
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
    rfl
  __ := Decomposition.ofAddHom _
    (DirectSum.toAddMonoid fun i =>
      (DirectSum.of (fun i => LinearMap.range (DirectSum.lof k J (fun i => F i) i)) i).comp
        (DirectSum.lof k J (fun i => F i) i).rangeRestrict.toAddMonoidHom)
    (by
      refine DirectSum.addHom_ext fun i y => ?_
      simp [DirectSum.lof_eq_of])
    (by
      refine DirectSum.addHom_ext fun i y => ?_
      obtain ⟨_, a, rfl⟩ := y
      simp [DirectSum.lof_eq_of]
      rfl)

end SelfGraded

section Model

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] (𝒜 : ι → Submodule k A) {r : ℕ} (ω : ι →+ ZMod r)

/-- The piece of degree `p = (m, n)` of the step, inside `A[T;T⁻¹]`. -/
noncomputable def stepPiece (p : stepLattice ω) : Submodule k A[T;T⁻¹] :=
  (𝒜 p.1.1 ⊓ stepFiltration 𝒜 ω p.1.2).map (monoL p.1.2)

variable [DecidableEq ι] [GradedAlgebra 𝒜]

instance stepPiece_gradedMonoid : SetLike.GradedMonoid (stepPiece 𝒜 ω) where
  one_mem := by
    refine ⟨1, ⟨SetLike.GradedOne.one_mem, one_mem_stepFiltration 𝒜 ω le_rfl⟩, ?_⟩
    change (C (1 : A) * T (0 : ℤ) : A[T;T⁻¹]) = 1
    rw [map_one, T_zero, one_mul]
  mul_mem := by
    rintro p q _ _ ⟨a, ⟨ha, ha'⟩, rfl⟩ ⟨b, ⟨hb, hb'⟩, rfl⟩
    refine ⟨a * b, ⟨SetLike.mul_mem_graded ha hb, mul_mem_stepFiltration 𝒜 ω ha' hb'⟩, ?_⟩
    change C (a * b) * T (p.1.2 + q.1.2) = C a * T p.1.2 * (C b * T q.1.2)
    rw [map_mul, T_add]
    ring

/-- The model of the step: the abstract direct sum of the pieces. -/
abbrev StepModel : Type (max u v) := ⨁ p : stepLattice ω, stepPiece 𝒜 ω p

/-- The grading of the model. -/
noncomputable abbrev stepModelGrading (p : stepLattice ω) : Submodule k (StepModel 𝒜 ω) :=
  LinearMap.range (DirectSum.lof k (stepLattice ω) (fun p => stepPiece 𝒜 ω p) p)

/-- The map of the model to the Laurent polynomial ring. -/
noncomputable abbrev stepModelHom : StepModel 𝒜 ω →ₐ[k] A[T;T⁻¹] :=
  DirectSum.coeAlgHom (stepPiece 𝒜 ω)

theorem stepModel_component (x : StepModel 𝒜 ω) (p : stepLattice ω) :
    ((x p : stepPiece 𝒜 ω p) : A[T;T⁻¹])
      = C ((decompose 𝒜 ((stepModelHom 𝒜 ω x).coeff p.1.2) p.1.1 : A)) * T p.1.2 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [DirectSum.add_apply, Submodule.coe_add, hx, hy, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, add_mul]
  | of q y =>
    obtain ⟨_, a, ⟨ha, -⟩, rfl⟩ := y
    rw [DirectSum.coeAlgHom_of]
    change _ = C ((decompose 𝒜 ((C a * T q.1.2 : A[T;T⁻¹]).coeff p.1.2) p.1.1 : A)) * T p.1.2
    rw [coeff_C_mul_T]
    by_cases hqp : q = p
    · subst hqp
      rw [DirectSum.of_eq_same]
      simp only [↓reduceIte]
      rw [decompose_of_mem_same 𝒜 ha]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp), Submodule.coe_zero]
      by_cases hn : q.1.2 = p.1.2
      · have hm : q.1.1 ≠ p.1.1 := fun hm => hqp (Subtype.ext (Prod.ext hm hn))
        simp only [hn, ↓reduceIte]
        rw [decompose_of_mem_ne 𝒜 ha hm, map_zero, zero_mul]
      · simp only [hn, ↓reduceIte]
        rw [decompose_zero, DirectSum.zero_apply, Submodule.coe_zero, map_zero, zero_mul]

theorem stepModelHom_injective : Function.Injective (stepModelHom 𝒜 ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun p => Subtype.ext ?_
  rw [stepModel_component, hx]
  simp

theorem stepModel_isStep :
    IsStep (B := StepModel 𝒜 ω) 𝒜 ω (stepModelGrading 𝒜 ω) (stepModelHom 𝒜 ω) := by
  refine ⟨stepModelHom_injective 𝒜 ω, fun p y => ?_⟩
  constructor
  · rintro ⟨_, ⟨⟨_, a, ⟨ha, ha'⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, ha', (DirectSum.coeAlgHom_of (stepPiece 𝒜 ω) p ⟨_, a, ⟨ha, ha'⟩, rfl⟩).symm⟩
  · rintro ⟨a, ha, ha', rfl⟩
    exact ⟨_, ⟨⟨_, a, ⟨ha, ha'⟩, rfl⟩, rfl⟩,
      DirectSum.coeAlgHom_of (stepPiece 𝒜 ω) p ⟨_, a, ⟨ha, ha'⟩, rfl⟩⟩

end Model

/-- A graded model of the step exists. -/
theorem stepExists : Spec.StepExists.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω
  exact ⟨StepModel 𝒜 ω, inferInstance, inferInstance, stepModelGrading 𝒜 ω,
    selfGradedAlgebra (stepPiece 𝒜 ω), stepModelHom 𝒜 ω, stepModel_isStep 𝒜 ω⟩

end QHKernels.RouteC

end
