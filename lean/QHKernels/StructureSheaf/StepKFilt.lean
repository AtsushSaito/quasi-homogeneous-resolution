module

/-
StructureSheaf/StepKFilt.lean — the ideals `I_n = stepFiltration 𝒜 ω n` of a multigraded algebra are
the ideals `reesI` of the induced `ZMod r`-grading `coarsePiece 𝒜 ω`; first facts for lemma K in
ambient form (docs/notes-ja/rationality-route-c-2026-12-10.md §4.3).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.CechRees.ReesDegreeZero
public import QHKernels.Resolution.M5Bridge

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RationalO

open LaurentPolynomial DirectSum
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees

universe u v

section Filt

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

theorem coarsePiece_le_stepFiltration (c : ZMod r) :
    coarsePiece 𝒜 ω c ≤ stepFiltration 𝒜 ω (c.val : ℤ) := by
  refine iSup_le fun m => ?_
  intro a ha
  have h1 := mem_stepFiltration_of_mem 𝒜 ω ha
  rwa [stepWeight, m.2] at h1

/-- `reesI` of the coarse grading is contained in `I_n`. -/
theorem mem_stepFiltration_of_mem_reesI {n : ℤ} {a : A}
    (ha : a ∈ reesI (coarsePiece 𝒜 ω) n) : a ∈ stepFiltration 𝒜 ω n := by
  have key : ∀ z ∈ weightedReesAdjoin (coarsePiece 𝒜 ω) 1,
      z ∈ gradSub (fun n => (stepFiltration 𝒜 ω n).toAddSubgroup) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨c, a, ha, rfl⟩
      · exact AddSubgroup.subset_closure ⟨-1, 1,
          one_mem_stepFiltration 𝒜 ω (by norm_num), by simp⟩
      · exact AddSubgroup.subset_closure ⟨_, a, coarsePiece_le_stepFiltration 𝒜 ω c ha, rfl⟩
    | algebraMap c =>
      refine AddSubgroup.subset_closure ⟨0, algebraMap k A c, ?_, ?_⟩
      · change algebraMap k A c ∈ stepFiltration 𝒜 ω 0
        rw [stepFiltration_eq_top 𝒜 ω le_rfl]
        exact Submodule.mem_top
      · rw [T_zero, mul_one]
        rfl
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz =>
      exact gradSub_mul _ (fun m m' x x' hx hx' => mul_mem_stepFiltration 𝒜 ω hx hx') hy hz
  have h1 := coeff_mem_of_mem_gradSub _ (key _ ha) n
  have h2 : (C a * T n : A[T;T⁻¹]).coeff n = a := by simp [coeff_C_mul_T]
  rwa [h2] at h1

/-- `I_n` is contained in `reesI` of the coarse grading. -/
theorem mem_reesI_of_mem_stepFiltration {n : ℤ} {a : A} (ha : a ∈ stepFiltration 𝒜 ω n) :
    a ∈ reesI (coarsePiece 𝒜 ω) n := by
  have hl : ∀ l : List (ι × A), LHom 𝒜 l → lprod l ∈ reesI (coarsePiece 𝒜 ω) (lwt ω l) := by
    intro l
    induction l with
    | nil =>
      intro _
      simpa using one_mem_reesI (coarsePiece 𝒜 ω)
    | cons p l ih =>
      intro hl
      rw [lprod_cons, lwt_cons]
      refine reesI_mul_mem _ ?_ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact C_mul_T_mem_rees (coarsePiece 𝒜 ω) 1
        (le_coarsePiece 𝒜 ω p.1 (hl p List.mem_cons_self))
  rw [stepFiltration_eq] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl', hn, rfl⟩ := hx
    exact reesI_anti _ hn (hl l hl')
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]
    exact reesI_smul_mem _ _ hx

/-- `I_n` contains the homogeneous components of its elements. -/
theorem decompose_mem_stepFiltration {n : ℤ} {a : A} (ha : a ∈ stepFiltration 𝒜 ω n) (m : ι) :
    (decompose 𝒜 a m : A) ∈ stepFiltration 𝒜 ω n := by
  have key : stepFiltration 𝒜 ω n ≤ (stepFiltration 𝒜 ω n).comap (GradedAlgebra.proj 𝒜 m) := by
    rw [stepFiltration_eq]
    refine Submodule.span_le.2 ?_
    rintro x ⟨l, hl, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GradedAlgebra.proj_apply]
    by_cases hm : ldeg l = m
    · subst hm
      rw [DirectSum.decompose_of_mem_same 𝒜 (lprod_mem 𝒜 hl)]
      exact Submodule.subset_span ⟨l, hl, hn, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (lprod_mem 𝒜 hl) hm]
      exact zero_mem _
  have h1 := key ha
  rwa [Submodule.mem_comap, GradedAlgebra.proj_apply] at h1

theorem prod_mem_stepFiltration {J : Type} (x : J → A) (d : J → ι) (hx : ∀ j, x j ∈ 𝒜 (d j))
    (τ : Finset J) : ∏ i ∈ τ, x i ∈ stepFiltration 𝒜 ω (∑ i ∈ τ, stepWeight ω (d i)) := by
  classical
  induction τ using Finset.induction_on with
  | empty => simpa using one_mem_stepFiltration 𝒜 ω le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_stepFiltration 𝒜 ω (mem_stepFiltration_of_mem 𝒜 ω (hx j)) ih

theorem prod_mem_graded {J : Type} (x : J → A) (d : J → ι) (hx : ∀ j, x j ∈ 𝒜 (d j))
    (τ : Finset J) : ∏ i ∈ τ, x i ∈ 𝒜 (∑ i ∈ τ, d i) := by
  classical
  induction τ using Finset.induction_on with
  | empty => simpa using SetLike.GradedOne.one_mem (A := 𝒜)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact SetLike.mul_mem_graded (hx j) ih

/-- The ideal of the fixed locus of the coarse grading is generated by the `x j`. -/
theorem span_range_eq_fixedIdeal_coarse {J : Type} (x : J → A) (d : J → ι)
    (hx : ∀ j, x j ∈ 𝒜 (d j)) (hd : ∀ j, ω (d j) ≠ 0)
    (hgen : ∀ (m : ι) (a : A), a ∈ 𝒜 m → ω m ≠ 0 → a ∈ Ideal.span (Set.range x)) :
    Ideal.span (Set.range x) = fixedIdeal (coarsePiece 𝒜 ω) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact mem_fixedIdeal_of_mem _ (hd j) (le_coarsePiece 𝒜 ω (d j) (hx j))
  · refine Ideal.span_le.mpr ?_
    rintro a ⟨c, hc, ha⟩
    refine Submodule.iSup_induction (motive := fun a => a ∈ Ideal.span (Set.range x)) _ ha
      (fun m a ha => ?_) (zero_mem _) (fun a b h h' => add_mem h h')
    exact hgen m.1 a ha (by rw [m.2]; exact hc)

end Filt

end QHKernels.RationalO

end
