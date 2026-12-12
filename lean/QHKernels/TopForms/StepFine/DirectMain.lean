module

/-
TopForms/StepFine/DirectMain.lean — `Spec.KaehlerTopPieceDirect`: for a graded algebra the pieces
`kaehlerTopPiece` of `⋀^d Ω_{A/k}` form a direct sum decomposition (projections `kaehlerProj`
of DirectProj.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.DirectProj
public import QHKernels.TopForms.Chain.TopPiece

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec

universe u v w

section

variable (k : Type u) [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {ι : Type w} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  (d : ℕ)

/-- On the piece of degree `m'` the projection `kaehlerProj k 𝒜 d m` is the identity if
`m' = m` and zero otherwise. -/
theorem kaehlerProj_of_mem (m m' : ι) {η : ⋀[A]^d Ω[A⁄k]} (hη : η ∈ kaehlerTopPiece k 𝒜 d m') :
    kaehlerProj k 𝒜 d m η = if m' = m then η else 0 := by
  refine AddSubgroup.closure_induction
    (p := fun η _ => kaehlerProj k 𝒜 d m η = if m' = m then η else 0) ?_ ?_ ?_ ?_ hη
  · rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
    rw [kaehlerProj_generator k 𝒜 d m ha hb, hq]
  · simp
  · intro y y' _ _ h h'
    rw [map_add, h, h']; split_ifs <;> simp
  · intro y _ h
    rw [map_neg, h]; split_ifs <;> simp

theorem mem_iSup_kaehlerTopPiece (η : ⋀[A]^d Ω[A⁄k]) : η ∈ ⨆ m, kaehlerTopPiece k 𝒜 d m := by
  rw [RationalOmega2.kaehlerTopPieceSpan k A ι (Submodule k A) 𝒜 d]
  exact AddSubgroup.mem_top η

theorem kaehlerProj_mem (m : ι) (η : ⋀[A]^d Ω[A⁄k]) :
    kaehlerProj k 𝒜 d m η ∈ kaehlerTopPiece k 𝒜 d m := by
  refine AddSubgroup.iSup_induction (C := fun η => kaehlerProj k 𝒜 d m η ∈ kaehlerTopPiece k 𝒜 d m)
    _ (mem_iSup_kaehlerTopPiece k 𝒜 d η) ?_ ?_ ?_
  · intro m' y hy
    rw [kaehlerProj_of_mem k 𝒜 d m m' hy]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  · rw [map_zero]; exact zero_mem _
  · intro y y' h h'
    rw [map_add]; exact add_mem h h'

theorem kaehlerProj_smul (q : ι) {a : A} (ha : a ∈ 𝒜 q) (m : ι) (η : ⋀[A]^d Ω[A⁄k]) :
    kaehlerProj k 𝒜 d (q + m) (a • η) = a • kaehlerProj k 𝒜 d m η := by
  refine AddSubgroup.iSup_induction
    (C := fun η => kaehlerProj k 𝒜 d (q + m) (a • η) = a • kaehlerProj k 𝒜 d m η)
    _ (mem_iSup_kaehlerTopPiece k 𝒜 d η) ?_ ?_ ?_
  · intro m' y hy
    rw [kaehlerProj_of_mem k 𝒜 d (q + m) (q + m')
      (RationalOmega2.kaehlerTopPieceSmul k A ι (Submodule k A) 𝒜 d q m' a ha y hy),
      kaehlerProj_of_mem k 𝒜 d m m' hy]
    by_cases h : m' = m
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (add_left_cancel h')), smul_zero]
  · simp
  · intro y y' h h'
    rw [smul_add, map_add, h, h', map_add, smul_add]

theorem kaehlerProj_sum (η : ⋀[A]^d Ω[A⁄k]) :
    ∃ F : Finset ι, (∀ m, m ∉ F → kaehlerProj k 𝒜 d m η = 0) ∧
      η = ∑ m ∈ F, kaehlerProj k 𝒜 d m η := by
  refine AddSubgroup.iSup_induction
    (C := fun η => ∃ F : Finset ι, (∀ m, m ∉ F → kaehlerProj k 𝒜 d m η = 0) ∧
      η = ∑ m ∈ F, kaehlerProj k 𝒜 d m η)
    _ (mem_iSup_kaehlerTopPiece k 𝒜 d η) ?_ ?_ ?_
  · intro m' y hy
    refine ⟨{m'}, fun m hm => ?_, ?_⟩
    · rw [kaehlerProj_of_mem k 𝒜 d m m' hy, ite_eq_right]
      exact fun h => hm (by rw [h]; exact Finset.mem_singleton_self _)
    · rw [Finset.sum_singleton, kaehlerProj_of_mem k 𝒜 d m' m' hy, ite_eq_left rfl]
  · exact ⟨∅, fun m _ => map_zero _, by simp⟩
  · rintro y y' ⟨F, hF, hy⟩ ⟨F', hF', hy'⟩
    refine ⟨F ∪ F', fun m hm => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hm
      rw [map_add, hF m hm.1, hF' m hm.2, add_zero]
    · have h1 : ∑ m ∈ F ∪ F', kaehlerProj k 𝒜 d m y = ∑ m ∈ F, kaehlerProj k 𝒜 d m y :=
        (Finset.sum_subset Finset.subset_union_left fun m _ hm => hF m hm).symm
      have h2 : ∑ m ∈ F ∪ F', kaehlerProj k 𝒜 d m y' = ∑ m ∈ F', kaehlerProj k 𝒜 d m y' :=
        (Finset.sum_subset Finset.subset_union_right fun m _ hm => hF' m hm).symm
      simp only [map_add]
      rw [Finset.sum_add_distrib, h1, h2, ← hy, ← hy']

end

theorem kaehlerTopPieceDirect : KaehlerTopPieceDirect.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ d
  refine ⟨kaehlerProj k 𝒜 d, kaehlerProj_mem k 𝒜 d, fun m η hη => ?_, fun m m' hm η hη => ?_,
    fun q a ha m η => kaehlerProj_smul k 𝒜 d q ha m η, kaehlerProj_sum k 𝒜 d⟩
  · rw [kaehlerProj_of_mem k 𝒜 d m m hη, ite_eq_left rfl]
  · rw [kaehlerProj_of_mem k 𝒜 d m m' hη, ite_eq_right (Ne.symm hm)]

end QHKernels.RationalOmega5

end
