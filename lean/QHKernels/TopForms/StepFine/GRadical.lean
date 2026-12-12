module

/-
TopForms/StepFine/GRadical.lean — (T1-b) for a module with a family of subgroups indexed by a
commutative group: `Spec.LocCechPieceGRadicalIff` of Spec/RationalOmega5Step.lean, exactly as
stated there.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Proof: as the last part of `rayOmegaRadicalIff` (TopForms/ProjStart/RadicalIff.lean): both families
are subfamilies of the family indexed by `J ⊕ₗ J'` (GReindex.lean), and exactness on the two
images agrees by `gLocExactOn_piece_radical_iff` (GUnit.lean).
-/
public import QHKernels.TopForms.StepFine.GUnit
public import QHKernels.TopForms.StepFine.GReindex

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v w

/-- ((T1-b) for pieces indexed by a commutative group.)  See `Spec.LocCechPieceGRadicalIff`. -/
theorem locCechPieceGRadicalIff : Spec.LocCechPieceGRadicalIff.{u, v, w} := by
  classical
  intro R _ M _ _ 𝔐 _ 𝒜' 𝒢 h1 hmul hsmul J _ _ x e J' _ _ x' e' hx hx' hrad hrad' n p
  have : Fintype (J ⊕ₗ J') := Fintype.ofEquiv (J ⊕ J') toLex
  let inl' : J → J ⊕ₗ J' := fun j => toLex (Sum.inl j)
  let inr' : J' → J ⊕ₗ J' := fun j => toLex (Sum.inr j)
  have hinl : StrictMono inl' := Sum.Lex.inl_strictMono
  have hinr : StrictMono inr' := Sum.Lex.inr_strictMono
  let X : J ⊕ₗ J' → R := fun z => Sum.elim x x' (ofLex z)
  let e₀ : J ⊕ₗ J' → 𝔐 := fun z => Sum.elim e e' (ofLex z)
  have hC : GCompat 𝒜' 𝒢 X e₀ := by
    refine ⟨h1, hmul, hsmul, ?_⟩
    intro z
    rcases z with j | j
    · exact hx j
    · exact hx' j
  have h1 := gLocCechExactAt_iff_locExactOn (X := X) (M := M) hinl 𝒢 e₀ n p
  have h2 := gLocCechExactAt_iff_locExactOn (X := X) (M := M) hinr 𝒢 e₀ n p
  refine h1.trans ((gLocExactOn_piece_radical_iff hC _ _ ?_ ?_ n p).trans h2.symm)
  · intro z hz
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨N, t, ht, hsum⟩ := hrad j'
    refine ⟨N, fun i => Sum.elim t (fun _ => 0) (ofLex i), fun i => ?_, ?_⟩
    · rcases i with j | j
      · exact ht j
      · exact zero_mem _
    · refine hsum.trans (Eq.symm ?_)
      apply Finset.sum_image
      exact fun _ _ _ _ h => hinl.injective h
  · intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨N, t, ht, hsum⟩ := hrad' j
    refine ⟨N, fun i => Sum.elim (fun _ => 0) t (ofLex i), fun i => ?_, ?_⟩
    · rcases i with j | j
      · exact zero_mem _
      · exact ht j
    · refine hsum.trans (Eq.symm ?_)
      apply Finset.sum_image
      exact fun _ _ _ _ h => hinr.injective h

end QHKernels.RationalOmega5

end
