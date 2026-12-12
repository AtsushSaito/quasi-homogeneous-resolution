module

/-
Resolution/StepIndex.lean — proof of `Spec.StepIndexDrop` ((d) of
docs/notes-ja/route-c-proof-2026-12-10.md §5.1); task T055, milestone M4 of
lean/PLAN-scheme-M.md.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

The lattice computation (`index_mul_dvd`) does not use the exact sequence of the note; it uses
`[G : L] = [π G : π L] · [ker π : L ∩ ker π]` for the second projection `π : M″ → ℤ`, applied to
`L = M″_{P″}` and to `L = Φ(M_P)`.
-/
public import QHKernels.Resolution.StepOffCentre
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w

section Lattice

variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι] {r : ℕ} [NeZero r] {ω : ι →+ ZMod r}

/-- The lattice computation of (d). -/
theorem index_mul_dvd (hsurj : Function.Surjective ω) {N : AddSubgroup ι} (hN : N ≤ ω.ker)
    {H : AddSubgroup (stepLattice ω)}
    (h0 : ∀ m ∈ N, ∀ hm : (m, (0 : ℤ)) ∈ stepLattice ω, (⟨(m, 0), hm⟩ : stepLattice ω) ∈ H)
    {m : ι} {w : ℤ} (hγ : (m, w) ∈ stepLattice ω) (hγH : (⟨(m, w), hγ⟩ : stepLattice ω) ∈ H) :
    H.index * r ∣ N.index * w.natAbs := by
  let π : stepLattice ω →+ ℤ := (AddMonoidHom.snd ι ℤ).comp (stepLattice ω).subtype
  have hπsurj : Function.Surjective π := by
    intro n
    obtain ⟨m', hm'⟩ := hsurj (n : ZMod r)
    exact ⟨⟨(m', n), (mem_stepLattice ω).2 hm'.symm⟩, rfl⟩
  have hrange : π.range.index = 1 := by
    rw [AddMonoidHom.range_eq_top.2 hπsurj, AddSubgroup.index_top]
  have hsup : ∀ L : AddSubgroup (stepLattice ω),
      L.index = (L.map π).index * L.relIndex π.ker := by
    intro L
    have := AddSubgroup.relIndex_mul_index (le_sup_left : L ≤ L ⊔ π.ker)
    rw [AddSubgroup.relIndex_sup_left] at this
    rw [AddSubgroup.index_map, hrange, mul_one, ← this, mul_comm]
  have hΦmap : ((N.comap (stepProj ω)).map π) = AddSubgroup.zmultiples (r : ℤ) := by
    ext n
    rw [AddSubgroup.mem_map, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hω : ω p.1.1 = 0 := hN hp
      have := (mem_stepLattice' ω).1 p.2
      rw [hω] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    · intro hn
      have hmem : ((0 : ι), n) ∈ stepLattice ω := by
        rw [mem_stepLattice, map_zero]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
      exact ⟨⟨(0, n), hmem⟩, N.zero_mem, rfl⟩
  have hΦ : (N.comap (stepProj ω)).relIndex π.ker * r = N.index := by
    have h1 := hsup (N.comap (stepProj ω))
    rw [AddSubgroup.index_comap_of_surjective _ (stepProj_surjective ω), hΦmap,
      Int.index_zmultiples, Int.natAbs_natCast] at h1
    rw [h1, mul_comm]
  have h4 : (H.map π).index ∣ w.natAbs := by
    rw [← Int.index_zmultiples]
    exact AddSubgroup.index_dvd_of_le
      (AddSubgroup.zmultiples_le_of_mem ⟨_, hγH, rfl⟩)
  have h5 : H.relIndex π.ker ∣ (N.comap (stepProj ω)).relIndex π.ker := by
    rw [← AddSubgroup.inf_relIndex_right (N.comap (stepProj ω))]
    refine AddSubgroup.relIndex_dvd_of_le_left _ ?_
    rintro p ⟨hp1, hp2⟩
    have hp0 : p.1.2 = 0 := hp2
    have hmem : (p.1.1, (0 : ℤ)) ∈ stepLattice ω := by
      rw [← hp0]; exact p.2
    have := h0 p.1.1 hp1 hmem
    convert this using 1
    exact Subtype.ext (Prod.ext rfl hp0)
  rw [hsup H, ← hΦ]
  have := mul_dvd_mul (mul_dvd_mul h4 h5) (dvd_refl r)
  rwa [show (N.comap (stepProj ω)).relIndex π.ker * r * w.natAbs
    = w.natAbs * (N.comap (stepProj ω)).relIndex π.ker * r by ring]

end Lattice

/-- (d): over the centre the index drops. -/
theorem stepIndexDrop : Spec.StepIndexDrop.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ φ h hsurj P'' τ hτ hτP m a ha y hy hyP hω
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  -- homogeneous elements outside `P` have `ω = 0`
  have hgen : ∀ m' : ι, ∀ a' ∈ 𝒜 m', a' ∉ stepBelow 𝒜 r φ P'' → ω m' = 0 := by
    intro m' a' ha' haP
    by_contra hne
    have hpos : (ω m').val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).1 h0)
    obtain ⟨y', -, hy'⟩ := h.exists_y ha'
    exact haP (mem_stepBelow_of_pow ha' ⟨_, P''.mul_mem_left _
      (Ideal.pow_mem_of_mem _ hτP _ (Nat.pos_of_ne_zero hpos)), map_y_pow_mul_tau_pow hy' hτ⟩)
  have hker : stabLattice 𝒜 (stepBelow 𝒜 r φ P'') ≤ ω.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro m' ⟨a', ha', haP⟩
    exact hgen m' a' ha' haP
  have h0 : ∀ m' ∈ stabLattice 𝒜 (stepBelow 𝒜 r φ P''), ∀ hm : (m', (0 : ℤ)) ∈ stepLattice ω,
      (⟨(m', 0), hm⟩ : stepLattice ω) ∈ stabLattice ℬ P'' := by
    have hz : ∀ m' : ι, ω m' = 0 → (m', (0 : ℤ)) ∈ stepLattice ω := fun m' hm' => by
      rw [mem_stepLattice, hm']; simp
    intro m' hm'
    induction hm' using AddSubgroup.closure_induction with
    | mem m' hm' =>
      obtain ⟨a', ha', haP⟩ := hm'
      intro hm
      obtain ⟨b, hb, hφb⟩ := h.exists_mem hm ha'
        (by rw [stepFiltration_eq_top 𝒜 ω le_rfl]; exact Submodule.mem_top)
      refine AddSubgroup.subset_closure ⟨b, hb, fun hbP => haP ?_⟩
      refine mem_stepBelow_of_pow ha' ⟨b ^ r,
        Ideal.pow_mem_of_mem _ hbP _ hr, ?_⟩
      rw [map_pow, hφb, T_zero, mul_one, map_pow]
    | zero => intro hm; exact zero_mem _
    | add m₁ m₂ hm₁ hm₂ ih₁ ih₂ =>
      intro hm
      have := add_mem (ih₁ (hz _ (hker hm₁))) (ih₂ (hz _ (hker hm₂)))
      convert this using 1
      exact Subtype.ext (Prod.ext rfl (by simp))
    | neg m₁ hm₁ ih =>
      intro hm
      have := neg_mem (ih (hz _ (hker hm₁)))
      convert this using 1
      exact Subtype.ext (Prod.ext rfl (by simp))
  have hγH : (⟨(m, stepWeight ω m), stepWeight_mem ω m⟩ : stepLattice ω) ∈ stabLattice ℬ P'' := by
    obtain ⟨y', hy'ℬ, hy'⟩ := h.exists_y ha
    obtain rfl : y' = y := h.1 (hy'.trans hy.symm)
    exact AddSubgroup.subset_closure ⟨y', hy'ℬ, hyP⟩
  have hdvd := index_mul_dvd hsurj hker h0 (stepWeight_mem ω m) hγH
  rw [stepWeight, Int.natAbs_natCast] at hdvd
  refine ⟨hker, hdvd, fun hfin => ?_⟩
  have hv0 : 0 < (ω m).val := Nat.pos_of_ne_zero fun h0 => hω ((ZMod.val_eq_zero _).1 h0)
  have hvr : (ω m).val < r := ZMod.val_lt _
  have hpos : 0 < (stabLattice 𝒜 (stepBelow 𝒜 r φ P'')).index * (ω m).val :=
    Nat.mul_pos (Nat.pos_of_ne_zero hfin) hv0
  have hle := Nat.le_of_dvd hpos hdvd
  constructor
  · intro hzero
    rw [hzero, zero_mul] at hdvd
    exact hpos.ne' (zero_dvd_iff.1 hdvd)
  · have hlt : (stabLattice 𝒜 (stepBelow 𝒜 r φ P'')).index * (ω m).val
        < (stabLattice 𝒜 (stepBelow 𝒜 r φ P'')).index * r :=
      Nat.mul_lt_mul_of_pos_left hvr (Nat.pos_of_ne_zero hfin)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hle hlt)

end QHKernels.RouteC

end
