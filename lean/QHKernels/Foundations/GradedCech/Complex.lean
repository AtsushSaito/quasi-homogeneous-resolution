module

/-
Foundations/GradedCech/Complex.lean — package G1 of PLAN-rationality.md: the cochains with values in
the pieces `Spec.cechPiece` form a complex.

STATUS: drafted by an AI assistant; compiles locally (draft).

* `cechDSq : Spec.CechDSq`, `cechPieceFace : Spec.CechPieceFace`.
-/
public import QHKernels.Foundations.GradedCech.Abstract
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

universe u

/-- Draft proof of `Spec.CechDSq`. -/
theorem cechDSq : CechDSq.{u} := fun _ _ _ _ c => cechD_cechD c

/-- Draft proof of `Spec.CechPieceFace`. -/
theorem cechPieceFace : CechPieceFace.{u} := by
  intro R _ 𝒜 _ J x e hx n p t i
  rw [cechPiece, AddSubgroup.closure_le]
  rintro z ⟨m, j, a, ha, hj, hz⟩
  refine AddSubgroup.subset_closure ⟨m, j + m • e (t i), a * x (t i) ^ m,
    SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m (hx _)), ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ i]
    simp only [Function.comp_apply] at hj
    push_cast [smul_eq_mul]
    rw [hj]
    ring
  · rw [Fin.prod_univ_succAbove _ i, mul_pow, map_mul, map_mul, ← hz]
    simp only [Function.comp_apply]
    ring

end QHKernels.GradedCech
