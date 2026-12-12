module

/-
TopForms/StepFine/KOverMain.lean — hypothesis `hK` of the product cover in Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md §5.3–5.5 ("Lemma K-ω + Lemma 5.4 for the
localisation `A[1/h_σ]`"): target `stepKOver` (`StepKOver` of TopForms/StepFine/CoreDefs.lean,
exactly as stated there), CONDITIONAL on `Spec.ReesOmegaCechFineZero` (Lemma K-ω in the degrees
`(m, 0)`, taken as a hypothesis).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Proof.  `σ₀` non-empty, `hσ = ∏_{α ∈ σ₀} h α`, `A₁ = A[1/hσ]` (smooth, `⋀^{dd+1} Ω_{A₁/k} = 0`),
`A₁″ ⊆ A₁′` its weighted Rees algebras.  `Θ : ⋀^{dd+1} Ω_{B/k} → ⋀^{dd+1} Ω_{A₁′/k}`
(`exists_kOverTheta`, KOverAlg.lean) is semilinear over `gΘ : B → A₁′`, its kernel is
`hBσ`-power torsion and it is onto the pieces of degree in `stepLattice ω` up to powers of `hBσ`;
`gΘ hBσ` is a homogeneous unit.  The complex of `⋀^{dd+1} Ω_{A₁′/k}` on the images of the `y β`
is exact in the degree `(0, 0)` (`kOver_fine_exact`: the hypothesis for `A₁`), and
`locExactOver_of_semilinear` (KOverAsm.lean) transfers this to the complex over the base.
-/
public import QHKernels.TopForms.StepFine.CoreDefs
public import QHKernels.TopForms.StepFine.KOverAlg
public import QHKernels.TopForms.StepFine.KOverAsm
public import QHKernels.TopForms.StepFine.GReindex
public import QHKernels.StructureSheaf.StepH

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalO
  QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u

/-- Hypothesis `hK` of the product cover, from Lemma K-ω in the degrees `(m, 0)`. -/
theorem stepKOver (hfine : Spec.ReesOmegaCechFineZero.{u, 0}) : StepKOver.{u} := by
  classical
  intro k _ A _ _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ hstep hr a c h mh hh hω h0 hsm x d hx hd hx0
    hgen hc hB δH hhB hδH hφH y dy hy hdy hφy dd htors J _ _ X Δ gH gY hgH hgY hlt hXH hΔH hXY
    hΔY σ₀ hne q
  -- the product of the `h α`, `α ∈ σ₀`
  obtain ⟨hσ, hhσ⟩ : ∃ hσ : A, hσ = ∏ α ∈ σ₀, h α := ⟨_, rfl⟩
  obtain ⟨mσ, hmσ⟩ : ∃ mσ : ι, mσ = ∑ α ∈ σ₀, mh α := ⟨_, rfl⟩
  have hhm : hσ ∈ 𝒜 mσ := by
    rw [hhσ, hmσ]
    exact prod_mem_graded 𝒜 h mh hh σ₀
  have hωσ : ω mσ = 0 := by
    rw [hmσ, map_sum]
    exact Finset.sum_eq_zero fun α _ => hω α
  have hσ0 : hσ ≠ 0 := by
    rw [hhσ]
    exact Finset.prod_ne_zero_iff.mpr fun α _ => h0 α
  have hsmσ : Algebra.Smooth k (Localization.Away hσ) := by
    rw [hhσ]
    exact smooth_away_prod h hsm σ₀ hne
  have htorsσ : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, hσ ^ N • η = 0 := by
    intro η
    obtain ⟨α, hα⟩ := hne
    obtain ⟨N, hN⟩ := htors α η
    refine ⟨N, ?_⟩
    rw [hhσ, ← Finset.mul_prod_erase σ₀ h hα, mul_pow, mul_comm, mul_smul, hN, smul_zero]
  -- the base and the family on it
  obtain ⟨σ, hσdef⟩ : ∃ σ : Finset J, σ = σ₀.image gH := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Finset J, U = Finset.univ.image gY := ⟨_, rfl⟩
  rw [← hσdef, ← hUdef]
  have hprodX : ∏ i ∈ σ, X i = ∏ α ∈ σ₀, hB α := by
    rw [hσdef, Finset.prod_image fun _ _ _ _ e => hgH.injective e]
    exact Finset.prod_congr rfl fun α _ => hXH α
  have hsumΔ : ∑ i ∈ σ, Δ i = ∑ α ∈ σ₀, δH α := by
    rw [hσdef, Finset.sum_image fun _ _ _ _ e => hgH.injective e]
    exact Finset.sum_congr rfl fun α _ => hΔH α
  have hφσ : φ (∏ i ∈ σ, X i) = C hσ := by
    rw [hprodX, map_prod, hhσ, map_prod]
    exact Finset.prod_congr rfl fun α _ => hφH α
  have hδσ : ((∑ i ∈ σ, Δ i : stepLattice ω) : ι × ℤ) = (mσ, 0) := by
    change (stepLattice ω).subtype (∑ i ∈ σ, Δ i) = _
    rw [hsumΔ, map_sum, hmσ]
    refine (Finset.sum_congr rfl fun α _ => hδH α).trans ?_
    exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum, Finset.sum_const_zero])
  have hlt' : ∀ i ∈ σ, ∀ j ∈ U, i < j := by
    intro i hi j hj
    rw [hσdef] at hi
    rw [hUdef] at hj
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hj
    exact hlt α β
  have hXmem : ∀ j ∈ U, X j ∈ ℬ (Δ j) := by
    intro j hj
    rw [hUdef] at hj
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hj
    rw [hXY, hΔY]
    exact hy β
  -- the map `Θ`
  obtain ⟨gΘ, Θ, hgΘ, hΘsmul, hΘker, hΘdeg, hΘlift⟩ := exists_kOverTheta 𝒜 ω hhm hstep hωσ hsmσ
    hφσ dd htorsσ (∑ i ∈ σ, Δ i) hδσ
  have hcoe : ((gΘ (∏ i ∈ σ, X i) : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hhm) ω) 1) :
      (Localization.Away hσ)[T;T⁻¹]) = C (algebraMap A (Localization.Away hσ) hσ) := by
    rw [hgΘ, hφσ, laurentAway_C]
  have hu := kOver_unit_mem 𝒜 ω hhm hcoe
  rw [← hδσ] at hu
  obtain ⟨v, hvm, hv⟩ := kOver_inv_mem 𝒜 ω hhm hωσ hcoe
  have hneg : -((stepLattice ω).subtype (∑ i ∈ σ, Δ i)) = (-mσ, (0 : ℤ)) := by
    change -((∑ i ∈ σ, Δ i : stepLattice ω) : ι × ℤ) = _
    rw [hδσ, Prod.neg_mk, neg_zero]
  have hy'' : ∀ β, ((gΘ (X (gY β)) : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hhm) ω) 1) :
      (Localization.Away hσ)[T;T⁻¹]) =
      C (algebraMap A (Localization.Away hσ) (x β)) * T (stepWeight ω (d β)) := fun β => by
    rw [hgΘ, hXY, hφy, laurentAway_C_mul_T]
  have he : (fun β => (stepLattice ω).subtype (Δ (gY β))) =
      fun β => (d β, stepWeight ω (d β)) := funext fun β => by
    rw [hΔY]
    exact hdy β
  refine locExactOver_of_semilinear gΘ X Θ hΘsmul (stepLattice ω).subtype
    (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p)
    (kaehlerTopPiece k (reesFinePiece (awayPiece 𝒜 hhm) ω 1) (dd + 1)) Δ
    (reesFinePiece (awayPiece 𝒜 hhm) ω 1) σ U hlt' (fun n m hm => hΘdeg n m hm) hΘker
    (fun n m' hm' => hΘlift n m' hm') (fun ρ hρ N n m hm => ?_)
    (fun p n a y ha hy => kOver_smul_mem (awayPiece 𝒜 hhm) ω 1 (dd + 1) p n a y ha hy) hu v hv
    (by rw [hneg]; exact hvm) (fun p => ?_) q
  · exact RationalOmega2.kaehlerTopPieceSmul k B (stepLattice ω) (Submodule k B) ℬ (dd + 1)
      (N • ∑ i ∈ ρ, Δ i) n ((∏ i ∈ ρ, X i) ^ N)
      (SetLike.pow_mem_graded N (SetLike.prod_mem_graded _ _ _ fun j hj => hXmem j (hρ hj))) m hm
  · rw [hUdef]
    refine (gLocCechExactAt_iff_locExactOn hgY _ _ _ p).mp ?_
    have H := kOver_fine_exact 𝒜 ω hhm hfine hr hωσ hσ0 hsmσ dd htorsσ x d hx hd hx0 hgen hc
      (fun β => gΘ (X (gY β))) hy'' p
    rw [← he] at H
    exact H

end QHKernels.RationalOmega5

end
