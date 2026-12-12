module

/-
TopForms/ProjStart/ProjFreeMain.lean — `Spec.FreeTopForm` (Spec/RationalOmega3Proj.lean) and the
algebra side of `Spec.RayProjOmegaPieceIso` without hypotheses on the other Props, by combining
ProjUnits.lean, ProjFree.lean, ProjFreeNatural.lean and ProjAwayFamily.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjUnits
public import QHKernels.TopForms.ProjStart.ProjFree
public import QHKernels.TopForms.ProjStart.ProjAwayFamily

@[expose] public section

namespace QHKernels.RationalOmega3

universe u v

theorem freeTopForm : Spec.FreeTopForm.{u, v} :=
  freeTopForm_assuming_units gradedUnitsTopForm

end QHKernels.RationalOmega3

end
