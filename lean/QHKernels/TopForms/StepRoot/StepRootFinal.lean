module

/-
TopForms/StepRoot/StepRootFinal.lean — Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md: target `reesRootTopForm`
(`Spec.ReesRootTopForm` of Spec/RationalOmega3Step.lean, exactly as stated there), from the
conditional form (StepRootMain.lean) and formal smoothness over the parameter (StepTau*.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootMain
public import QHKernels.TopForms.StepRoot.StepTauRoot
public import QHKernels.Spec.RationalOmega4Step

@[expose] public section

namespace QHKernels.RationalOmega4

universe u

theorem reesFormallySmoothOverTau' : Spec.ReesFormallySmoothOverTau.{u} :=
  fun k _ A _ _ r _ 𝒜 _ hA τ hτ => reesFormallySmoothOverTau k A r 𝒜 hA τ hτ

theorem reesRootFormallySmoothOverTau' : Spec.ReesRootFormallySmoothOverTau.{u} :=
  fun k _ A _ _ r _ 𝒜 _ hA τ hτ => reesRootFormallySmoothOverTau k A r 𝒜 hA τ hτ

/-- Lemma 5.4. -/
theorem reesRootTopForm : Spec.ReesRootTopForm.{u} :=
  reesRootTopForm_of_smoothOverTau
    (fun k _ A _ _ r _ 𝒜 _ hA τ hτ => reesFormallySmoothOverTau k A r 𝒜 hA τ hτ)
    (fun k _ A _ _ r _ 𝒜 _ hA τ hτ => reesRootFormallySmoothOverTau k A r 𝒜 hA τ hτ)

end QHKernels.RationalOmega4

end
