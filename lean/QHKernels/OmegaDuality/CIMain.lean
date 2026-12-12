module

/-
OmegaDuality/CIMain.lean — `Spec.CompleteIntersectionRationalBoth` and
`Spec.CompleteIntersectionRationalOmega` (Spec/CompleteIntersection.lean): the ω side of the
rationality criterion for weighted homogeneous complete intersections, from
`completeIntersectionRationalBothOfJacobian` and the Jacobian criterion
`completeIntersectionJacobianOfSmooth`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.CIRational
public import QHKernels.OmegaDuality.CIJacobian

@[expose] public section

namespace QHKernels.OmegaDuality

open QHKernels.Spec

universe u

theorem completeIntersectionRationalBoth : CompleteIntersectionRationalBoth.{u} :=
  completeIntersectionRationalBoth_assuming_jacobian completeIntersectionJacobianOfSmooth

theorem completeIntersectionRationalOmega : CompleteIntersectionRationalOmega.{u} :=
  completeIntersectionRationalOmega_assuming_jacobian completeIntersectionJacobianOfSmooth

end QHKernels.OmegaDuality

end
