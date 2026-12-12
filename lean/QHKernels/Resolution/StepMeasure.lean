module

/-
Resolution/StepMeasure.lean — proofs of `Spec.StepMeasure` and `Spec.StepTermination` ((f) of
docs/notes-ja/route-c-proof-2026-12-10.md §5.3); task T055, milestone M4 of
lean/PLAN-scheme-M.md.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Resolution.StepIndex
public import Mathlib.Data.Set.Card

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w

/-- (f): (I2) and the measure. -/
theorem stepMeasure : Spec.StepMeasure.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h hsurj τ hτ G G'' R P₀ hG'' hI2 hP₀ hP₀R hP₀ker
  -- on `G″`: the index is finite, at most `R`, and equal to `R` only off the centre
  have hA : ∀ P'' ∈ G'', ((stabLattice ℬ P'').index ≠ 0 ∧ (stabLattice ℬ P'').index ≤ R) ∧
      ((stabLattice ℬ P'').index = R → τ ∉ P'') := by
    intro P'' hP''
    obtain ⟨hP, hPG, m, a, ha, y, hy, hω, hyP⟩ := hG'' P'' hP''
    obtain ⟨hfin, hle⟩ := hI2 _ hPG
    by_cases hτP : τ ∈ P''
    · obtain ⟨-, -, hdrop⟩ := stepIndexDrop k A ι 𝒜 r ω B ℬ φ h hsurj P'' τ hτ hτP m a ha y hy
        hyP hω
      obtain ⟨h1, h2⟩ := hdrop hfin
      exact ⟨⟨h1, (h2.trans_le hle).le⟩, fun heq => absurd heq (h2.trans_le hle).ne⟩
    · obtain ⟨-, hidx, -⟩ := stepOffCentre k A ι 𝒜 r ω B ℬ φ h P'' hP τ hτ hτP
      rw [hidx]
      exact ⟨⟨hfin, hle⟩, fun _ => hτP⟩
  have hB : stepExtremal ℬ G'' R ⊆
      (fun N => N.comap ((AddMonoidHom.fst ι ℤ).comp (stepLattice ω).subtype)) ''
        (stepExtremal 𝒜 G R \ {stabLattice 𝒜 P₀}) := by
    rintro N'' ⟨P'', hP'', rfl, hidx⟩
    obtain ⟨hP, hPG, m, a, ha, y, hy, hω, hyP⟩ := hG'' P'' hP''
    have hτP := (hA P'' hP'').2 hidx
    obtain ⟨hkey, hidx', hnot⟩ := stepOffCentre k A ι 𝒜 r ω B ℬ φ h P'' hP τ hτ hτP
    refine ⟨stabLattice 𝒜 (stepBelow 𝒜 r φ P''), ⟨⟨_, hPG, rfl, ?_⟩, ?_⟩, hkey.symm⟩
    · rw [← hidx', hidx]
    · intro heq
      rw [Set.mem_singleton_iff] at heq
      exact hnot m a ha y hy hyP hω (heq ▸ hP₀ker)
  refine ⟨fun P'' hP'' => (hA P'' hP'').1, hB, fun hfin => ?_⟩
  have hfin' : (stepExtremal 𝒜 G R \ {stabLattice 𝒜 P₀}).Finite := hfin.subset Set.sdiff_subset
  refine ⟨(hfin'.image _).subset hB, ?_⟩
  calc (stepExtremal ℬ G'' R).ncard
      ≤ ((fun N => N.comap ((AddMonoidHom.fst ι ℤ).comp (stepLattice ω).subtype)) ''
          (stepExtremal 𝒜 G R \ {stabLattice 𝒜 P₀})).ncard :=
        Set.ncard_le_ncard hB (hfin'.image _)
    _ ≤ (stepExtremal 𝒜 G R \ {stabLattice 𝒜 P₀}).ncard := Set.ncard_image_le hfin'
    _ < (stepExtremal 𝒜 G R).ncard :=
        Set.ncard_sdiff_singleton_lt_of_mem ⟨P₀, hP₀, rfl, hP₀R⟩ hfin

/-- (f) as a decrease in the lexicographic order. -/
theorem stepTermination : Spec.StepTermination.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h hsurj τ hτ G G'' R P₀ hG'' hI2 hP₀ hP₀R hP₀ker
    hfin R'' hR''
  obtain ⟨hA, -, hC⟩ := stepMeasure k A ι 𝒜 r ω B ℬ φ h hsurj τ hτ G G'' R P₀ hG'' hI2 hP₀ hP₀R
    hP₀ker
  obtain ⟨P'', hP'', rfl⟩ := hR''
  rcases lt_or_eq_of_le (hA P'' hP'').2 with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    exact Prod.Lex.right _ (hC hfin).2

end QHKernels.RouteC

end
