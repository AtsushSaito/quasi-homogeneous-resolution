module

/-
RationalOmega5/Final.lean — the ω side of the hypersurface theorem, CONDITIONAL on the two
statements `StepKOver`, `StepHIff` of RationalOmega5/CoreDefs.lean (hypotheses `hK`, `hH`):
`Spec.RouteCTheoremOmegaHypersurface`, `Spec.HypersurfaceRationalOmega`,
`Spec.HypersurfaceRationalBoth`.  These are reductions to `StepKOver` and `StepHIff`, not
proofs of the Spec statements.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.RationalOmega5.AsmStep
public import QHKernels.RationalOmega2.Assemble
public import QHKernels.RationalOmega3.ProjPiece
public import QHKernels.RationalOmega3.RadicalIff
public import QHKernels.RationalOmega3.Start
public import QHKernels.RationalOmega.Conditional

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
