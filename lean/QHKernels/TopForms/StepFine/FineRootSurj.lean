module

/-
TopForms/StepFine/FineRootSurj.lean — the surjectivity of `Ψ` onto the parts of degree `(m, n)`,
`n ≡ ω m` modulo `r`, for the fine grading.  Generalisation of TopForms/StepRoot/StepRootSurj.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.FineRootDec
public import QHKernels.TopForms.StepRoot.StepRootSurj

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

attribute [local instance] stepCoarseGradedAlgebra reesIncAlgebra reesInc_tower

/-- One term: `g · dτ ∧ db′_1 ∧ … ∧ db′_d` with homogeneous `g`, `b′_l` of total degree `p`,
`p.2 ≡ p.1`, is in the image of the part of degree `p`. -/
theorem rootPsi_term_fine
    (ddC : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) r))
    (hC1 : ddC (reesTauR (stepCoarse 𝒜 ω)) = 1) (d : ℕ) (p : ι × ℤ) (hp : ((p.2 : ℤ) : ZMod r) = ω p.1)
    (γ0 : ι × ℤ) (g : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (hg : g ∈ reesFinePiece 𝒜 ω 1 γ0)
    (e' : Fin d → ι × ℤ) (b' : Fin d → weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
    (hb' : ∀ l, b' l ∈ reesFinePiece 𝒜 ω 1 (e' l)) (hsum : γ0 + (0, -1) + ∑ l, e' l = p) :
    ∃ η ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) p,
      rootPsi k ddC.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d η =
        g • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
          (Fin.cons (D k _ (reesTau (stepCoarse 𝒜 ω))) (fun l => D k _ (b' l))) := by
  let m : Fin d → ℕ := fun l => (ω (e' l).1 - (((e' l).2 : ℤ) : ZMod r)).val
  have hbl : ∀ l, ∃ β ∈ reesFinePiece 𝒜 ω r ((e' l).1, (e' l).2 + m l),
      b' l = reesTau (stepCoarse 𝒜 ω) ^ m l * algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) β :=
    fun l => rees_dec_fine 𝒜 ω (hb' l) (m l) (ZMod.val_lt _) (by rw [ZMod.natCast_zmod_val])
  choose β hβ hbβ using hbl
  have h1 : p.1 = γ0.1 + ∑ l, (e' l).1 := by
    rw [← hsum]; simp [Prod.fst_sum]
  have h2 : p.2 = γ0.2 - 1 + ∑ l, (e' l).2 := by
    rw [← hsum]; simp [Prod.snd_sum]; ring
  have hM : ∑ l, ((m l : ℕ) : ZMod r) = ∑ l, (ω (e' l).1 - (((e' l).2 : ℤ) : ZMod r)) :=
    Finset.sum_congr rfl fun l _ => ZMod.natCast_zmod_val _
  have hr1 : ((r - 1 : ℕ) : ZMod r) = -1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]; simp
  have hGmem : g * reesTau (stepCoarse 𝒜 ω) ^ (∑ l, m l) ∈
      reesFinePiece 𝒜 ω 1 (γ0.1, γ0.2 - ((∑ l, m l : ℕ) : ℤ)) :=
    cast_mem_reesFinePiece 𝒜 ω 1 (mul_mem_reesFinePiece 𝒜 ω 1 hg (reesTau_pow_mem_fine 𝒜 ω _))
      (Prod.ext (by simp) (by simp; ring))
  obtain ⟨γ', hγ', hG⟩ := rees_dec_fine 𝒜 ω hGmem (r - 1) (Nat.sub_lt (NeZero.pos r) one_pos) (by
    have hp' := hp
    rw [h1, h2] at hp'
    simp only [map_add, map_sum] at hp'
    push_cast at hp'
    rw [hr1]
    push_cast
    rw [hM, Finset.sum_sub_distrib]
    linear_combination -hp')
  obtain ⟨bb, hbb⟩ : ∃ bb : Fin (d + 1) → weightedReesAdjoin (stepCoarse 𝒜 ω) r,
      bb = Fin.lastCases (reesTauR (stepCoarse 𝒜 ω)) β := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ ee : Fin (d + 1) → ι × ℤ,
      ee = Fin.lastCases (0, -(r : ℤ)) (fun l => ((e' l).1, (e' l).2 + m l)) := ⟨_, rfl⟩
  have hmem : γ' • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (d + 1)
      (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (bb j)) ∈
      kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) p := by
    refine AddSubgroup.subset_closure
      ⟨(γ0.1, γ0.2 - ((∑ l, m l : ℕ) : ℤ) + ((r - 1 : ℕ) : ℤ)), γ', ee, bb,
        hγ', fun j => ?_, ?_, rfl⟩
    · rw [hbb, hee]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa using reesTauR_pow_mem_fine 𝒜 ω 1
      · simpa using hβ l
    · rw [hee, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, h1]
      · simp only [Prod.snd_add, Prod.snd_sum, h2, Finset.sum_add_distrib]
        rw [Nat.cast_sub NeZero.one_le]
        push_cast
        ring
  subst hbb
  refine ⟨(-1 : ℤ) ^ d • (γ' • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (d + 1)
    (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (Fin.lastCases (reesTauR (stepCoarse 𝒜 ω)) β j))),
    zsmul_mem hmem _, ?_⟩
  · have hsnoc : (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (Fin.lastCases (reesTau (stepCoarse 𝒜 ω))
        (fun i => algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (β i)) j)) =
        Fin.snoc (fun l => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
          (algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (β l)))
          (D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (reesTau (stepCoarse 𝒜 ω))) := by
      funext j
      refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
    have hcons : exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
        (Fin.cons (D k _ (reesTau (stepCoarse 𝒜 ω))) (fun l => D k _ (b' l))) =
        reesTau (stepCoarse 𝒜 ω) ^ (∑ l, m l) • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
          (Fin.cons (D k _ (reesTau (stepCoarse 𝒜 ω))) (fun l => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
            (algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (β l)))) := by
      have e1 : (fun l => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (b' l)) =
          fun l => reesTau (stepCoarse 𝒜 ω) ^ m l • D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
            (algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (β l)) -
            (-(algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (β l) *
              ((m l : ℕ) : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) * reesTau (stepCoarse 𝒜 ω) ^ (m l - 1))) •
              D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (reesTau (stepCoarse 𝒜 ω)) := by
        funext l
        rw [hbβ l, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul
          (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)]
        module
      rw [e1, alt_cons_sub, ← Finset.prod_pow_eq_pow_sum]
      exact ((exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)).curryLeft
        (D k _ (reesTau (stepCoarse 𝒜 ω)))).toMultilinearMap.map_smul_univ (fun l => reesTau (stepCoarse 𝒜 ω) ^ m l) _
    rw [map_zsmul, rootPsi_smul, rootPsi_apply, psi0_lastCases k _ (reesTauR (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω)) r
      (by rw [Derivation.liftKaehlerDifferential_comp_D, hC1]) (algebraMap_reesTauR (stepCoarse 𝒜 ω)), hsnoc,
      alt_snoc, hcons]
    simp only [← Int.cast_smul_eq_zsmul (weightedReesAdjoin (stepCoarse 𝒜 ω) 1), smul_smul]
    congr 1
    have hs : (-1 : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) ^ d * (-1) ^ d = 1 := by
      have h11 : (-1 : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) * (-1) = 1 := by ring
      rw [← mul_pow, h11, one_pow]
    push_cast
    linear_combination (reesTau (stepCoarse 𝒜 ω) ^ (r - 1) *
      algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) γ') * hs - hG

/-- `Ψ` is onto the parts of degree `p`, `p.2 ≡ p.1`. -/
theorem rootPsi_surj_fine
    (ddC : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) r))
    (hC1 : ddC (reesTauR (stepCoarse 𝒜 ω)) = 1)
    (ddB : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1))
    (hB1 : ddB (reesTau (stepCoarse 𝒜 ω)) = 1)
    (hddB : ∀ (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) 1), z ∈ reesFinePiece 𝒜 ω 1 g →
      ddB z ∈ reesFinePiece 𝒜 ω 1 (g + (0, ((1 : ℕ) : ℤ))))
    (d : ℕ)
    (hrk : exteriorPower.map (d + 1)
      (projU ddB.liftKaehlerDifferential (D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (reesTau (stepCoarse 𝒜 ω)))) = 0)
    (p : ι × ℤ) (hp : ((p.2 : ℤ) : ZMod r) = ω p.1)
    (y : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1) Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k])
    (hy : y ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) p) :
    ∃ η ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) p,
      rootPsi k ddC.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d η = y := by
  have hsB : ddB.liftKaehlerDifferential (D k _ (reesTau (stepCoarse 𝒜 ω))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hB1]
  suffices h : y ∈ (kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) p).map
      (rootPsi k ddC.liftKaehlerDifferential (reesTau (stepCoarse 𝒜 ω)) r d) from AddSubgroup.mem_map.mp h
  refine (AddSubgroup.closure_le _).mpr ?_ hy
  rintro _ ⟨q, a, e, b, ha, hb, hsum, rfl⟩
  have hexp : a • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1) (fun j => D k _ (b j)) =
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • ((a * ddB (b i)) •
        exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
          (Fin.cons (D k _ (reesTau (stepCoarse 𝒜 ω))) (fun l => D k _ (b (i.succAbove l))))) := by
    conv_lhs => rw [eq_wedgeL_contr _ _ hsB d (exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
      (d + 1) (fun j => D k _ (b j))) (by rw [hrk]; rfl), contr_ιMulti, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_smul, wedgeL_ιMulti, smul_comm a, smul_smul,
      Derivation.liftKaehlerDifferential_comp_D]
    rfl
  change a • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1) (fun j => D k _ (b j)) ∈ _
  rw [hexp]
  refine sum_mem fun i _ => zsmul_mem (AddSubgroup.mem_map.mpr ?_) _
  refine rootPsi_term_fine 𝒜 ω ddC hC1 d p hp (q + (e i + (0, ((1 : ℕ) : ℤ)))) _
    (mul_mem_reesFinePiece 𝒜 ω 1 ha (hddB _ _ (hb i))) (fun l => e (i.succAbove l)) _
    (fun l => hb _) ?_
  rw [← hsum, Fin.sum_univ_succAbove e i]
  refine Prod.ext ?_ ?_
  · simp
    abel
  · simp
    ring

end

end QHKernels.RationalOmega5

end
