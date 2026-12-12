module

/-
TopForms/Chain/TopPiece.lean — the graded pieces `Spec.kaehlerTopPiece` of the top Kähler
differentials of a graded algebra: stability under multiplication by homogeneous elements
(`Spec.KaehlerTopPieceSmul`) and generation (`Spec.KaehlerTopPieceSpan`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec

universe u v w

theorem kaehlerTopPieceSmul : KaehlerTopPieceSmul.{u, v, w} := by
  intro k _ A _ _ ι _ σ _ _ 𝒜 _ d p m a ha y hy
  refine AddSubgroup.closure_induction
    (p := fun y _ => a • y ∈ kaehlerTopPiece k 𝒜 d (p + m)) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, a', e, b, ha', hb, hq, rfl⟩
    refine AddSubgroup.subset_closure ⟨p + q, a * a', e, b, SetLike.mul_mem_graded ha ha', hb, ?_,
      (mul_smul _ _ _).symm⟩
    rw [add_assoc, hq]
  · rw [smul_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [smul_add]; exact add_mem h h'
  · intro y _ h
    rw [smul_neg]; exact neg_mem h

/-- A generator is in its piece. -/
theorem smul_ιMulti_mem (k : Type u) [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
    {ι : Type w} [AddCommMonoid ι] {σ : Type*} [SetLike σ A] (𝒜 : ι → σ) (d : ℕ)
    {q : ι} {a : A} (ha : a ∈ 𝒜 q) {e : Fin d → ι} {b : Fin d → A} (hb : ∀ j, b j ∈ 𝒜 (e j)) :
    a • exteriorPower.ιMulti A d (fun j => KaehlerDifferential.D k A (b j)) ∈
      kaehlerTopPiece k 𝒜 d (q + ∑ j, e j) :=
  AddSubgroup.subset_closure ⟨q, a, e, b, ha, hb, rfl, rfl⟩

theorem kaehlerTopPieceSpan : KaehlerTopPieceSpan.{u, v, w} := by
  intro k _ A _ _ ι _ _ σ _ _ 𝒜 _ d
  classical
  set S : AddSubgroup (⋀[A]^d Ω[A⁄k]) := ⨆ m, kaehlerTopPiece k 𝒜 d m with hS
  have hhom : ∀ (p : ι) (a : A), a ∈ 𝒜 p → ∀ y ∈ S, a • y ∈ S := by
    intro p a ha y hy
    refine AddSubgroup.iSup_induction (C := fun y => a • y ∈ S) _ hy ?_ ?_ ?_
    · intro m y hy
      exact AddSubgroup.mem_iSup_of_mem (p + m)
        (kaehlerTopPieceSmul k A ι σ 𝒜 d p m a ha y hy)
    · rw [smul_zero]; exact zero_mem _
    · intro y y' h h'
      rw [smul_add]; exact add_mem h h'
  have hsmul : ∀ (a : A), ∀ y ∈ S, a • y ∈ S := by
    intro a y hy
    rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul]
    exact sum_mem fun i _ => hhom i _ (SetLike.coe_mem _) y hy
  let N : Submodule A (⋀[A]^d Ω[A⁄k]) :=
    { carrier := S
      add_mem' := fun h h' => add_mem h h'
      zero_mem' := zero_mem S
      smul_mem' := fun a y hy => hsmul a y hy }
  have hspan : Submodule.span A
      (KaehlerDifferential.D k A '' {b : A | ∃ i, b ∈ 𝒜 i}) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [← DirectSum.sum_support_decompose 𝒜 b, map_sum]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, ⟨i, SetLike.coe_mem _⟩, rfl⟩
  have hN : N = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span A d _ hspan, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    choose b hb hbv using fun j : Fin d => hv ⟨j, rfl⟩
    choose e he using hb
    have h1 := smul_ιMulti_mem k 𝒜 d (SetLike.GradedOne.one_mem (A := 𝒜)) he
    rw [one_smul] at h1
    have hv' : v = fun j => KaehlerDifferential.D k A (b j) := funext fun j => (hbv j).symm
    rw [hv']
    exact AddSubgroup.mem_iSup_of_mem _ h1
  rw [eq_top_iff]
  intro y _
  have : y ∈ N := by rw [hN]; trivial
  exact this

end QHKernels.RationalOmega2

end
