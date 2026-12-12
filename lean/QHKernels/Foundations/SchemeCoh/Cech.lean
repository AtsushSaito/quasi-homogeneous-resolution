module

/-
Foundations/SchemeCoh/Cech.lean — work package A3 (+A6 for the structure sheaf) of lean/PLAN-rationality.md,
vanishing form: theorems of types `Spec.CechVanishingIff` and `Spec.CechVanishingIffStructure`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

NOT done here: the isomorphism form of the comparison (the plan's `CechComparison`), the
alternating Čech complex, and quasi-coherent modules beyond what `Spec.SectionsExtend` covers.
-/
public import QHKernels.Foundations.SchemeCoh.Leray
public import QHKernels.Foundations.SchemeCoh.Affine

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Abelian

universe u w

variable {X : Scheme.{u}}

theorem ext_of_cohomologyVanishesOn (M : X.Modules) (i : ℕ) (U : X.Opens)
    (h : CohomologyVanishesOn M i U)
    (ξ : Ext.{u} (freeSheaf (X := X.carrier) U) (abSheaf M) i) : ξ = 0 := by
  have := AddCommGrpCat.subsingleton_of_isZero h
  let ξ' : Sheaf.H'.{u} (abSheaf M) i U := ξ
  exact Subsingleton.elim ξ' 0

/-- Vanishing form of Leray's theorem for modules on a scheme. -/
theorem cechVanishingIff : CechVanishingIff.{u, w} := by
  intro X M ι _ U hcov hac n
  have hA : Acyc (abSheaf M) U := fun p s i ξ =>
    ext_of_cohomologyVanishesOn M (i + 1) _ (hac p s (i + 1) (Nat.succ_pos i)) ξ
  have h := cech_iff (X := X.carrier) U hcov.ge n (abSheaf M) hA
  exact h.trans ⟨cohomologyVanishesOn_of_ext M (n + 1) ⊤, ext_of_cohomologyVanishesOn M (n + 1) ⊤⟩

/-- The structure sheaf, for a finite cover with affine finite intersections. -/
theorem cechVanishingIffStructure : CechVanishingIffStructure.{u, w} :=
  fun X ι _ U hcov haff n => cechVanishingIff X (structureModule X) ι U hcov
    (fun p s i hi => affineVanishingStructure X _ (haff p s) i hi) n

end QHKernels.SchemeCoh
