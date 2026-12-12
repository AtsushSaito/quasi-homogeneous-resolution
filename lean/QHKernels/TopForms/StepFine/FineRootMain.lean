module

/-
TopForms/StepFine/FineRootMain.lean — Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md with the degrees in `ι × ℤ`: target
`reesRootTopFormFine` (`Spec.ReesRootTopFormFine` of Spec/RationalOmega5Step.lean, exactly as
stated there).  The map `Ψ`, its semilinearity, the formula and the injectivity are those of
TopForms/StepRoot/StepRootMain.lean for the coarse grading `stepCoarse 𝒜 ω`; the derivation of `A″`
is chosen homogeneous for the fine grading (FineRootDeg.lean) and the two degree clauses are
FineRootDeg.lean and FineRootSurj.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.FineRootSurj
public import QHKernels.TopForms.StepRoot.StepRootFinal

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

universe u v

attribute [local instance] stepCoarseGradedAlgebra reesIncAlgebra reesInc_tower

/-- Lemma 5.4 with the degrees in `ι × ℤ`. -/
theorem reesRootTopFormFine : Spec.ReesRootTopFormFine.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω hA inc τ'' τ hinc hτ'' hτ d hsub
  have hτ1 : ((reesTau (stepCoarse 𝒜 ω) : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) : A[T;T⁻¹]) =
      T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain rfl : τ'' = reesTauR (stepCoarse 𝒜 ω) := Subtype.ext hτ''
  obtain rfl : τ = reesTau (stepCoarse 𝒜 ω) := Subtype.ext (hτ.trans hτ1.symm)
  obtain rfl : inc = reesInc (stepCoarse 𝒜 ω) := AlgHom.ext fun z => Subtype.ext (hinc z)
  obtain ⟨ddC, hC1, hddC⟩ := exists_fineHomDer 𝒜 ω r (reesTauR (stepCoarse 𝒜 ω)) rfl
    (reesRootFormallySmoothOverTau k A r (stepCoarse 𝒜 ω) hA _ hτ'')
  obtain ⟨ddB, hB1, hddB⟩ := exists_fineHomDer 𝒜 ω 1 (reesTau (stepCoarse 𝒜 ω)) rfl
    (reesFormallySmoothOverTau k A r (stepCoarse 𝒜 ω) hA _ hτ1)
  have hB : Algebra.Smooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) :=
    extendedWeightedReesSmooth k A r (stepCoarse 𝒜 ω) hA
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) := hB.1
  have hsC : ddC.liftKaehlerDifferential (D k _ (reesTauR (stepCoarse 𝒜 ω))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hC1]
  have hsB : ddB.liftKaehlerDifferential (D k _ (reesTau (stepCoarse 𝒜 ω))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hB1]
  have hrk := rees_rank_zero (stepCoarse 𝒜 ω) ddB.liftKaehlerDifferential hsB (d + 1)
  obtain ⟨ρ₀, hρ⟩ := exists_rees_retraction (k := k) (stepCoarse 𝒜 ω)
  have hinj := psi0_injective k ddC.liftKaehlerDifferential ddB.liftKaehlerDifferential
    (reesTauR (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω)) r hsC hsB
    (algebraMap_reesTauR (stepCoarse 𝒜 ω)) (rees_aeval_surjective (stepCoarse 𝒜 ω))
    (rees_aeval_ker (stepCoarse 𝒜 ω)) ρ₀ hρ d hrk
  refine ⟨rootPsi k ddC.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d,
    fun b η => rootPsi_smul k _ _ r d b η, fun b => ?_, ?_,
    fun p η hη => rootPsi_mem_finePiece 𝒜 ω ddC hddC d p η hη,
    fun p hp y hy => rootPsi_surj_fine 𝒜 ω ddC hC1 ddB hB1 hddB d hrk p hp y hy⟩
  · rw [rootPsi_apply, psi0_lastCases k _ (reesTauR (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω)) r
      hsC (algebraMap_reesTauR (stepCoarse 𝒜 ω))]
    rfl
  · refine (injective_iff_map_eq_zero _).mpr fun η h => ?_
    rw [rootPsi_apply] at h
    exact (injective_iff_map_eq_zero _).mp hinj η
      (reesTau_pow_smul_eq_zero (stepCoarse 𝒜 ω) (d + 1) (r - 1) _ h)

end QHKernels.RationalOmega5

end
