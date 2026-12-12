module

/-
TopForms/StepFine/FinalMain.lean — the step of Theorem ω (Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md) and its consequences, without hypotheses:
targets `routeCStepOmegaCechIff` (`Spec.RouteCStepOmegaCechIff`),
`routeCTheoremOmegaHypersurface` (`Spec.RouteCTheoremOmegaHypersurface`),
`hypersurfaceRationalOmega` (`Spec.HypersurfaceRationalOmega`) and
`hypersurfaceRationalBoth` (`Spec.HypersurfaceRationalBoth`), exactly as stated in the spec files.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Assembly only: `stepKOver` (KOverMain.lean) from `reesOmegaCechFineZero`; `stepHIff` from
`stepHIff_of_divisible` (HIffMain.lean), `reesOmegaPsiFineZero` and `reesOmegaPsiDivisible`
(PsiDiv.lean); then AsmStep.lean and Final.lean.
-/
public import QHKernels.TopForms.StepFine.Final
public import QHKernels.TopForms.StepFine.KOverMain
public import QHKernels.TopForms.StepFine.HIffMain
public import QHKernels.TopForms.StepFine.FineKPsi
public import QHKernels.TopForms.StepFine.PsiDiv

@[expose] public section

namespace QHKernels.RationalOmega5

universe u

/-- Hypothesis `hK` of the chain lemma. -/
theorem stepKOver_main : StepKOver.{u} := stepKOver reesOmegaCechFineZero.{u, 0}

/-- The termwise identification on the `h`'s. -/
theorem stepHIff : StepHIff.{u} :=
  stepHIff_of_divisible reesOmegaPsiFineZero.{u, 0} reesOmegaPsiDivisible.{u, 0}

/-- Proposition 5.5: the step of Theorem ω. -/
theorem routeCStepOmegaCechIff : Spec.RouteCStepOmegaCechIff.{u} :=
  routeCStepOmegaCechIff_of stepKOver_main stepHIff

/-- Theorem ω for hypersurfaces. -/
theorem routeCTheoremOmegaHypersurface : Spec.RouteCTheoremOmegaHypersurface.{u} :=
  routeCTheoremOmegaHypersurface_of stepKOver_main stepHIff

theorem hypersurfaceRationalOmega : Spec.HypersurfaceRationalOmega.{u} :=
  hypersurfaceRationalOmega_of stepKOver_main stepHIff

theorem hypersurfaceRationalBoth : Spec.HypersurfaceRationalBoth.{u} :=
  hypersurfaceRationalBoth_of stepKOver_main stepHIff

end QHKernels.RationalOmega5

end
