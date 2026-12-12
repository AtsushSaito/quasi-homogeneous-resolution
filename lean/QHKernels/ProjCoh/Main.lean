module

/-
ProjCoh/Main.lean — package P1 of lean/PLAN-rationality.md §7, sheaf side: the target
`Spec.ProjCohVanishingIffAway`, from ProjCoh/SheafSide.lean and ProjCoh/CechCompare.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.ProjCoh.SheafSide
public import QHKernels.ProjCoh.CechCompare

@[expose] public section

namespace QHKernels.ProjCoh

open QHKernels.Spec

universe u

/-- Target for `Spec.ProjCohVanishingIffAway`. -/
theorem projCohVanishingIffAway : Spec.ProjCohVanishingIffAway.{u} :=
  projCohVanishingIffAway_of cechTupleIffAlternating

end QHKernels.ProjCoh

end
