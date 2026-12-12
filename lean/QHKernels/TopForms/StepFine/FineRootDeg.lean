module

/-
TopForms/StepFine/FineRootDeg.lean — Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md with
the degrees in `ι × ℤ`: a derivation of a weighted Rees algebra homogeneous for the fine grading
with value `1` at `T^{-s}` (`exists_fineHomDer`), and `Ψ` preserves the fine degrees
(`rootPsi_mem_finePiece`).  Generalisation of TopForms/StepRoot/StepRootDeg.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.FineRootGraded
public import QHKernels.TopForms.StepRoot.StepRootDeg

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

attribute [local instance] stepCoarseGradedAlgebra reesIncAlgebra reesInc_tower

omit [NeZero r] [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem algebraMap_mem_finePiece {g : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) r}
    (hz : z ∈ reesFinePiece 𝒜 ω r g) :
    algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) z ∈ reesFinePiece 𝒜 ω 1 g := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω r).mp hz
  exact (mem_reesFinePiece 𝒜 ω 1).mpr ⟨a, ha, e⟩

omit [NeZero r] in
theorem reesTau_pow_mem_fine (m : ℕ) : reesTau (stepCoarse 𝒜 ω) ^ m ∈ reesFinePiece 𝒜 ω 1 (0, -(m : ℤ)) :=
  (mem_reesFinePiece 𝒜 ω 1).mpr ⟨1, SetLike.GradedOne.one_mem, by
    rw [reesTau_pow_coe, map_one, one_mul]⟩

omit [NeZero r] in
/-- A derivation of `weightedReesAdjoin (stepCoarse 𝒜 ω) s` of fine degree `(0, s)` with value `1`
at `T^{-s}`. -/
theorem exists_fineHomDer (s : ℕ) (τs : weightedReesAdjoin (stepCoarse 𝒜 ω) s) (hτ : (τs : A[T;T⁻¹]) = T (-(s : ℤ)))
    (hsm : (Polynomial.aeval τs : Polynomial k →ₐ[k] weightedReesAdjoin (stepCoarse 𝒜 ω) s).toRingHom.FormallySmooth) :
    ∃ dd : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) s) (weightedReesAdjoin (stepCoarse 𝒜 ω) s), dd τs = 1 ∧
      ∀ (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s), z ∈ reesFinePiece 𝒜 ω s g →
        dd z ∈ reesFinePiece 𝒜 ω s (g + (0, (s : ℤ))) := by
  obtain ⟨s₀, hs₀⟩ := exists_form_of_formallySmooth τs hsm
  let dd₀ : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) s) (weightedReesAdjoin (stepCoarse 𝒜 ω) s) :=
    s₀.compDer (D k (weightedReesAdjoin (stepCoarse 𝒜 ω) s))
  have hτm : τs ∈ reesFinePiece 𝒜 ω s (0, -(s : ℤ)) :=
    (mem_reesFinePiece 𝒜 ω s).mpr ⟨1, SetLike.GradedOne.one_mem, by rw [hτ, map_one, one_mul]⟩
  refine ⟨fineHomDer 𝒜 ω s dd₀ (0, (s : ℤ)), ?_, fun g z hz => fineHomDer_mem 𝒜 ω s dd₀ _ hz⟩
  rw [fineHomDer_of_mem 𝒜 ω s dd₀ _ hτm]
  have e : dd₀ τs = 1 := hs₀
  rw [e, fineComp_of_mem 𝒜 ω s (one_mem_reesFinePiece 𝒜 ω s)]
  simp

/-- `Ψ` preserves the degrees. -/
theorem rootPsi_mem_finePiece
    (dd : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) r))
    (hdd : ∀ (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) r), z ∈ reesFinePiece 𝒜 ω r g →
      dd z ∈ reesFinePiece 𝒜 ω r (g + (0, (r : ℤ))))
    (d : ℕ) (p : ι × ℤ) (η : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) r]^(d + 1) Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) r⁄k])
    (hη : η ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) p) :
    rootPsi k dd.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d η ∈
      kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) p := by
  refine AddSubgroup.closure_induction (p := fun η _ =>
    rootPsi k dd.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d η ∈
      kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) p) ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨q, a, e, b, ha, hb, hsum, rfl⟩
    rw [rootPsi_smul, rootPsi_apply, psi0_ιMulti_D, Finset.smul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_comm (reesTau (stepCoarse 𝒜 ω) ^ (r - 1)), smul_comm _ ((-1 : ℤ) ^ (i : ℕ))]
    refine zsmul_mem ?_ _
    rw [Derivation.liftKaehlerDifferential_comp_D, smul_smul, smul_smul]
    refine AddSubgroup.subset_closure ⟨q + (0, -((r - 1 : ℕ) : ℤ)) + (e i + (0, (r : ℤ))),
      algebraMap _ _ a * reesTau (stepCoarse 𝒜 ω) ^ (r - 1) * algebraMap _ _ (dd (b i)),
      Fin.cons (0, -1) (fun l => e (i.succAbove l)),
      Fin.cons (reesTau (stepCoarse 𝒜 ω)) (fun l => algebraMap _ _ (b (i.succAbove l))), ?_, ?_, ?_, ?_⟩
    · exact mul_mem_reesFinePiece 𝒜 ω 1 (mul_mem_reesFinePiece 𝒜 ω 1 (algebraMap_mem_finePiece 𝒜 ω ha)
        (reesTau_pow_mem_fine 𝒜 ω (r - 1))) (algebraMap_mem_finePiece 𝒜 ω (hdd _ _ (hb i)))
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using reesTau_pow_mem_fine 𝒜 ω 1
      · simpa using algebraMap_mem_finePiece 𝒜 ω (hb (i.succAbove l))
    · rw [Fin.sum_univ_succ, ← hsum, Fin.sum_univ_succAbove e i]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]
      rw [h1]
      ext
      · simp
        abel
      · simp
        ring
    · congr 2
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp
      · simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]
    exact neg_mem hx

end

end QHKernels.RationalOmega5

end
