module

/-
TopForms/StepRoot/StepRootMain.lean — Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md
(`Spec.ReesRootTopForm`), CONDITIONAL on two hypotheses: `A′ = weightedReesAdjoin 𝒜 1` is
formally smooth over `k[τ]` and `A″ = weightedReesAdjoin 𝒜 r` is formally smooth over `k[τ″]`
(`hS1`, `hS2`).  They are used only to get derivations `∂′`, `∂″` with `∂′ τ = 1`, `∂″ τ″ = 1`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootSurj
public import QHKernels.TopForms.StepRoot.StepRootRank
public import QHKernels.TopForms.StepRoot.StepRootInj
public import QHKernels.Resolution.ReesSmooth

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

universe u

attribute [local instance] reesIncAlgebra reesInc_tower

/-- Lemma 5.4, conditional on smoothness over `k[τ]` and `k[τ″]`. -/
theorem reesRootTopForm_of_smoothOverTau
    (hS1 : ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (r : ℕ) [NeZero r]
      (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜], Algebra.Smooth k A →
      ∀ τ : weightedReesAdjoin 𝒜 1, (τ : A[T;T⁻¹]) = T (-1) →
        (Polynomial.aeval τ : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 1).toRingHom.FormallySmooth)
    (hS2 : ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (r : ℕ) [NeZero r]
      (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜], Algebra.Smooth k A →
      ∀ τ'' : weightedReesAdjoin 𝒜 r, (τ'' : A[T;T⁻¹]) = T (-(r : ℤ)) →
        (Polynomial.aeval τ'' :
          Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 r).toRingHom.FormallySmooth) :
    Spec.ReesRootTopForm.{u} := by
  intro k _ A _ _ r _ 𝒜 _ hA inc τ'' τ hinc hτ'' hτ d hsub
  have hτ1 : ((reesTau 𝒜 : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain rfl : τ'' = reesTauR 𝒜 := Subtype.ext hτ''
  obtain rfl : τ = reesTau 𝒜 := Subtype.ext (hτ.trans hτ1.symm)
  obtain rfl : inc = reesInc 𝒜 := AlgHom.ext fun z => Subtype.ext (hinc z)
  obtain ⟨ddC, hC1, hddC⟩ := exists_homDer 𝒜 r (reesTauR 𝒜) rfl (hS2 k A r 𝒜 hA _ hτ'')
  obtain ⟨ddB, hB1, hddB⟩ := exists_homDer 𝒜 1 (reesTau 𝒜) rfl (hS1 k A r 𝒜 hA _ hτ1)
  have hB : Algebra.Smooth k (weightedReesAdjoin 𝒜 1) := extendedWeightedReesSmooth k A r 𝒜 hA
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin 𝒜 1) := hB.1
  have hsC : ddC.liftKaehlerDifferential (D k _ (reesTauR 𝒜)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hC1]
  have hsB : ddB.liftKaehlerDifferential (D k _ (reesTau 𝒜)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hB1]
  have hrk := rees_rank_zero 𝒜 ddB.liftKaehlerDifferential hsB (d + 1)
  obtain ⟨ρ₀, hρ⟩ := exists_rees_retraction (k := k) 𝒜
  have hinj := psi0_injective k ddC.liftKaehlerDifferential ddB.liftKaehlerDifferential
    (reesTauR 𝒜) (reesTau 𝒜) r hsC hsB (algebraMap_reesTauR 𝒜) (rees_aeval_surjective 𝒜)
    (rees_aeval_ker 𝒜) ρ₀ hρ d hrk
  refine ⟨rootPsi k ddC.liftKaehlerDifferential (reesTau 𝒜) r d,
    fun b η => rootPsi_smul k _ _ r d b η, fun b => ?_, ?_,
    fun p η hη => rootPsi_mem_piece 𝒜 ddC hddC d p η hη,
    fun p hp y hy => rootPsi_surj 𝒜 ddC hC1 ddB hB1 hddB d hrk p hp y hy⟩
  · rw [rootPsi_apply, psi0_lastCases k _ (reesTauR 𝒜) (reesTau 𝒜) r hsC (algebraMap_reesTauR 𝒜)]
    rfl
  · refine (injective_iff_map_eq_zero _).mpr fun η h => ?_
    rw [rootPsi_apply] at h
    exact (injective_iff_map_eq_zero _).mp hinj η (reesTau_pow_smul_eq_zero 𝒜 (d + 1) (r - 1) _ h)

end QHKernels.RationalOmega4

end
