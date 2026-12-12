module

/-
TopForms/ProjStart/ProjUnits.lean — `Spec.GradedUnitsTopForm`: for a graded `k`-algebra `B` with
homogeneous units `u_i` in the degrees of a ℤ-basis of the grading group, the map
`Θ : ⋀^D Ω_{C/k} → ⋀^{D+n} Ω_{B/k}`, `η ↦ η ∧ dlog u_1 ∧ … ∧ dlog u_n` (`C = B_0`) is injective,
and its image is the degree-`0` part when `⋀^{D+n+1} Ω_{B/k} = 0`.
(Assembly of ProjUnitsExt / ProjUnitsDefs / ProjUnitsImage.)

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.TopForms.ProjStart.ProjUnitsImage

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.RouteC

universe u v

theorem gradedUnitsTopForm : Spec.GradedUnitsTopForm.{u, v} := by
  intro k _ B _ _ ι _ _ ℬ _ n b u hu D
  have hU := unitsHomOfBasis_mem ℬ b u hu
  have hl : (fun i => dlogHom (k := k) (unitsHomOfBasis b u) (b i)) =
      fun i => (((u i)⁻¹ : Bˣ) : B) • KaehlerDifferential.D k B (u i : B) :=
    funext fun i => by rw [dlogHom_apply, unitsHomOfBasis_basis b u i]
  refine ⟨theta ℬ b (unitsHomOfBasis b u) D, ?_, theta_injective ℬ b _ hU D, ?_⟩
  · intro γ c
    rw [theta_smul_ιMulti, hl]
  · intro hB y
    refine ⟨exists_theta_eq ℬ b _ hU D hB y, ?_⟩
    rintro ⟨η, rfl⟩
    exact theta_mem_piece ℬ b _ hU D η

end QHKernels.RationalOmega3

end
