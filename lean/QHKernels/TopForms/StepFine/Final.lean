module

/-
TopForms/StepFine/Final.lean — the ω side of the hypersurface theorem, CONDITIONAL on the two
statements `StepKOver`, `StepHIff` of TopForms/StepFine/CoreDefs.lean (hypotheses `hK`, `hH`):
`Spec.RouteCTheoremOmegaHypersurface`, `Spec.HypersurfaceRationalOmega`,
`Spec.HypersurfaceRationalBoth`.  These are reductions to `StepKOver` and `StepHIff`, not
proofs of the Spec statements.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.AsmStep
public import QHKernels.TopForms.Chain.Assemble
public import QHKernels.TopForms.ProjStart.ProjPiece
public import QHKernels.TopForms.ProjStart.RadicalIff
public import QHKernels.TopForms.ProjStart.Start
public import QHKernels.TopForms.Hypersurface.Conditional

@[expose] public section

namespace QHKernels.RationalOmega5

universe u

/-- Theorem ω for the named `X′`, from `StepKOver` and `StepHIff`. -/
theorem routeCTheoremOmegaHypersurface_of (hK : StepKOver.{u}) (hH : StepHIff.{u}) :
    Spec.RouteCTheoremOmegaHypersurface.{u} :=
  RationalOmega2.routeCTheoremOmegaHypersurface_assuming RationalOmega3.rayProjOmegaCechIff.{u}
    (routeCStepOmegaCechIff_of hK hH) RationalOmega3.rayOmegaRadicalIff.{u}
    RationalOmega3.reesStartOmegaCech.{u}

/-- The hypersurface theorem, ω side, from `StepKOver` and `StepHIff`. -/
theorem hypersurfaceRationalOmega_of (hK : StepKOver.{u}) (hH : StepHIff.{u}) :
    Spec.HypersurfaceRationalOmega.{u} :=
  RationalOmega.hypersurfaceRationalOmega_assuming_theoremOmega
    (routeCTheoremOmegaHypersurface_of hK hH)

/-- The hypersurface theorem, both sides, from `StepKOver` and `StepHIff`. -/
theorem hypersurfaceRationalBoth_of (hK : StepKOver.{u}) (hH : StepHIff.{u}) :
    Spec.HypersurfaceRationalBoth.{u} :=
  RationalOmega.hypersurfaceRationalBoth_assuming_theoremOmega
    (routeCTheoremOmegaHypersurface_of hK hH)

end QHKernels.RationalOmega5

end
