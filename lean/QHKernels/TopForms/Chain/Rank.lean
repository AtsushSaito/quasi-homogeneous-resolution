module

/-
TopForms/Chain/Rank.lean — `Spec.RouteCReachInRank`: the grading group of a stage reached from
a starting stage in `e` steps is free of rank `e + 1`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/

public import QHKernels.Spec.RationalOmega2
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec

universe u

/-- The lattice of a step is free of rank one more. -/
theorem stepLattice_free_finrank {ι : Type} [AddCommGroup ι] (hfree : Module.Free ℤ ι) (e : ℕ)
    (hrk : Module.finrank ℤ ι = e + 1) {r : ℕ} (hr : 1 < r) (ω : ι →+ ZMod r) :
    Module.Free ℤ (stepLattice ω) ∧ Module.finrank ℤ (stepLattice ω) = e + 2 := by
  have hfin : Module.Finite ℤ ι := Module.finite_of_finrank_pos (by rw [hrk]; omega)
  let N : Submodule ℤ (ι × ℤ) := AddSubgroup.toIntSubmodule (stepLattice ω)
  let eqv : N ≃ₗ[ℤ] stepLattice ω := (AddEquiv.refl (stepLattice ω)).toIntLinearEquiv
  have hNfree : Module.Free ℤ N := inferInstance
  have htors : Module.IsTorsion ℤ ((ι × ℤ) ⧸ N) := by
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.Quotient.mk_surjective N x
    refine ⟨⟨(r : ℤ), ?_⟩, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero]
      exact_mod_cast (by omega : r ≠ 0)
    · change (r : ℤ) • (Submodule.Quotient.mk (a, b) : (ι × ℤ) ⧸ N) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      change (r : ℤ) • (a, b) ∈ stepLattice ω
      rw [stepLattice, AddMonoidHom.mem_ker]
      simp
  have h0 : Module.finrank ℤ ((ι × ℤ) ⧸ N) = 0 := Module.finrank_eq_zero_iff_isTorsion.mpr htors
  have h1 := Submodule.finrank_quotient_add_finrank N
  rw [h0, zero_add, Module.finrank_prod, hrk, Module.finrank_self] at h1
  exact ⟨Module.Free.of_equiv eqv, by rw [← eqv.finrank_eq, h1]⟩

theorem routeCReachInRank : RouteCReachInRank.{u} := by
  intro k _ R _ _ 𝒜 s t e hst h
  induction h with
  | refl =>
    obtain ⟨ℬ', _, n₀, g, dg, θ, -, -, -, -, rfl⟩ := hst
    exact ⟨(inferInstance : Module.Free ℤ ℤ), Module.finrank_self ℤ⟩
  | @step t e h D ih =>
    obtain ⟨hf, hr⟩ := ih
    exact stepLattice_free_finrank hf e hr D.one_lt D.ω

end QHKernels.RationalOmega2

end
