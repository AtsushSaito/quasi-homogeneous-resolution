module

/-
RationalOmega5/HIffMain.lean — the termwise identification on the `h_α` of Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md: `StepHIff` (RationalOmega5/CoreDefs.lean) from
`Spec.ReesOmegaPsiFineZero` and `ReesOmegaPsiDivisible` (HIffFine.lean; the divisibility of the
forms `ψτ η` by `τ`, which is not part of `Spec.ReesOmegaPsiFineZero`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  For every non-empty `σ` the chart `h_σ = ∏_{α ∈ σ} h α` (`chart_equiv`, HIffRel.lean)
gives an additive bijection between the multidegree-`0` pieces of `(⋀^{dd+1} Ω_B)[1/hB_σ]` and of
`(⋀^{dd} Ω_A)[1/h_σ]`, whose graph is `HRel`; `HRel` is compatible with the restriction maps
(`hrel_natural`); conclude with `locCechExactAt_iff_of_pieceEquiv` (HIffTransfer.lean).
-/
public import QHKernels.RationalOmega5.HIffRel
public import QHKernels.RationalOmega5.HIffTransfer
public import QHKernels.RationalOmega5.CoreDefs
public import QHKernels.RationalOmega5.GCompat
public import QHKernels.RationalO.StepH

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalO
  QHKernels.RationalOmega4 QHKernels.RationalOmega5.HIffAway

universe u

/-- `StepHIff` from Lemma K-ω (`ψ`) and the divisibility of `ψτ η` by `τ`. -/
theorem stepHIff_of_divisible (hpsi : Spec.ReesOmegaPsiFineZero.{u, 0})
    (hdivP : ReesOmegaPsiDivisible.{u, 0}) : StepHIff.{u} := by
  classical
  intro k _ A _ _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ hstep hr hnz a h mh hh hω h0 hsm hB δH hBδ hδ hφ
    dd htor p hp
  -- the data of the chart `σ`
  have hhσ : ∀ σ : Finset (Fin a), ∏ i ∈ σ, h i ∈ 𝒜 (∑ i ∈ σ, mh i) := fun σ =>
    prod_mem_graded 𝒜 h mh hh σ
  have hωσ : ∀ σ : Finset (Fin a), ω (∑ i ∈ σ, mh i) = 0 := fun σ => by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hω i
  have hφσ : ∀ σ : Finset (Fin a), φ (∏ i ∈ σ, hB i) = C (∏ i ∈ σ, h i) := fun σ => by
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => hφ i
  have h0σ : ∀ σ : Finset (Fin a), ∏ i ∈ σ, h i ≠ 0 := fun σ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => h0 i
  have hsmσ : ∀ σ : Finset (Fin a), σ.Nonempty →
      Algebra.Smooth k (Localization.Away (∏ i ∈ σ, h i)) := fun σ hσ =>
    smooth_away_prod h hsm σ hσ
  have htorσ : ∀ σ : Finset (Fin a), σ.Nonempty → ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k],
      ∃ N : ℕ, (∏ i ∈ σ, h i) ^ N • η = 0 := by
    rintro σ ⟨α, hα⟩ η
    obtain ⟨N, hN⟩ := htor α η
    refine ⟨N, ?_⟩
    rw [← Finset.mul_prod_erase σ h hα, mul_pow, mul_comm, mul_smul, hN, smul_zero]
  have hδσ : ∀ σ : Finset (Fin a),
      ((∑ i ∈ σ, δH i : stepLattice ω) : ι × ℤ) = (∑ i ∈ σ, mh i, 0) := fun σ => by
    have e1 : ((∑ i ∈ σ, δH i : stepLattice ω) : ι × ℤ) = ∑ i ∈ σ, ((δH i : stepLattice ω) : ι × ℤ) :=
      map_sum (stepLattice ω).subtype δH σ
    rw [e1, Finset.sum_congr rfl fun i _ => hδ i]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; exact Finset.sum_const_zero
  have hBδσ : ∀ σ : Finset (Fin a), ∏ i ∈ σ, hB i ∈ ℬ (∑ i ∈ σ, δH i) := fun σ =>
    prod_mem_graded ℬ hB δH hBδ σ
  -- restriction maps preserve the pieces
  have hCB : GCompat (fun μ : stepLattice ω => (ℬ μ).toAddSubgroup)
      (fun μ : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) μ) hB δH :=
    ⟨SetLike.GradedOne.one_mem (A := ℬ),
      fun _ _ _ _ ha hb' => SetLike.mul_mem_graded (A := ℬ) ha hb',
      fun p' n' z η hz hη => RationalOmega2.kaehlerTopPieceSmul k B (stepLattice ω)
        (Submodule k B) ℬ (dd + 1) p' n' z hz η hη, hBδ⟩
  have hCA : GCompat (fun μ : ι => (𝒜 μ).toAddSubgroup) (kaehlerTopPiece k 𝒜 dd) h mh :=
    ⟨SetLike.GradedOne.one_mem (A := 𝒜),
      fun _ _ _ _ ha hb' => SetLike.mul_mem_graded (A := 𝒜) ha hb',
      fun p' n' z η hz hη => RationalOmega2.kaehlerTopPieceSmul k A ι
        (Submodule k A) 𝒜 dd p' n' z hz η hη, hh⟩
  have hresB : ∀ σ τ : Finset (Fin a), σ ⊆ τ → ∀ z ∈ locCechPieceG hB (⋀[B]^(dd + 1) Ω[B⁄k])
      (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p) δH 0 σ,
      locCechRes hB (⋀[B]^(dd + 1) Ω[B⁄k]) σ τ z ∈ locCechPieceG hB (⋀[B]^(dd + 1) Ω[B⁄k])
        (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p) δH 0 τ :=
    fun σ τ hστ z hz => gRes_mem_piece hCB hστ hz
  have hresA : ∀ σ τ : Finset (Fin a), σ ⊆ τ → ∀ z ∈ locCechPieceG h (⋀[A]^dd Ω[A⁄k])
      (kaehlerTopPiece k 𝒜 dd) mh 0 σ,
      locCechRes h (⋀[A]^dd Ω[A⁄k]) σ τ z ∈ locCechPieceG h (⋀[A]^dd Ω[A⁄k])
        (kaehlerTopPiece k 𝒜 dd) mh 0 τ :=
    fun σ τ hστ z hz => gRes_mem_piece hCA hστ hz
  -- the charts
  have chart : ∀ (σ : Finset (Fin a)) (hσ : σ.Nonempty),
      ∃ F : locCechPieceG hB (⋀[B]^(dd + 1) Ω[B⁄k])
          (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p) δH 0 σ ≃+
        locCechPieceG h (⋀[A]^dd Ω[A⁄k]) (kaehlerTopPiece k 𝒜 dd) mh 0 σ,
        ∀ z z', F z = z' ↔ HRel 𝒜 ω (hhσ σ) hstep (hωσ σ) (hφσ σ) dd z z' := fun σ hσ =>
    chart_equiv 𝒜 ω (hhσ σ) hstep (hωσ σ) (hφσ σ) hpsi hdivP hr (h0σ σ) (hsmσ σ hσ) hnz dd
      (htorσ σ hσ) (hδσ σ) (hBδσ σ)
  choose F hF using chart
  refine locCechExactAt_iff_of_pieceEquiv hresB hresA F ?_ hp
  intro σ τ hσ hτ hστ z
  have hnat := hrel_natural 𝒜 ω (hhσ σ) (hhσ τ)
    (prod_mem_graded 𝒜 h mh hh (τ \ σ))
    (by rw [mul_comm]; exact (Finset.prod_sdiff hστ).symm)
    (by rw [add_comm]; exact (Finset.sum_sdiff hστ).symm) hstep (hωσ σ) (hωσ τ) (hφσ σ) (hφσ τ)
    (hsmσ σ hσ) dd (away_subsingleton dd (htorσ σ hσ))
    (exists_isPsiPair 𝒜 ω (hhσ τ) hpsi hdivP hr (h0σ τ) (hsmσ τ hτ) hnz dd (htorσ τ hτ))
    (locCechRes hB (⋀[B]^(dd + 1) Ω[B⁄k]) σ τ).toAddMonoidHom
    (fun b w => map_smul (locCechRes hB (⋀[B]^(dd + 1) Ω[B⁄k]) σ τ) b w)
    (fun m => locCechRes_mk hB (⋀[B]^(dd + 1) Ω[B⁄k]) hστ m)
    (locCechRes h (⋀[A]^dd Ω[A⁄k]) σ τ).toAddMonoidHom
    (fun b w => map_smul (locCechRes h (⋀[A]^dd Ω[A⁄k]) σ τ) b w)
    (fun m => locCechRes_mk h (⋀[A]^dd Ω[A⁄k]) hστ m)
    ((hF σ hσ z (F σ hσ z)).mp rfl)
  have key := (hF τ hτ ⟨locCechRes hB (⋀[B]^(dd + 1) Ω[B⁄k]) σ τ z, hresB σ τ hστ z z.2⟩
    ⟨locCechRes h (⋀[A]^dd Ω[A⁄k]) σ τ (F σ hσ z), hresA σ τ hστ _ (F σ hσ z).2⟩).mpr hnat
  exact congrArg Subtype.val key

end QHKernels.RationalOmega5

end
