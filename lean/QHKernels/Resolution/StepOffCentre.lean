module

/-
Resolution/StepOffCentre.lean — proofs of `Spec.StepOffCentre` ((e) of
docs/notes-ja/route-c-proof-2026-12-10.md §5.2) and `Spec.StepUnits` ((h), §5.5); task T055,
milestone M4 of lean/PLAN-scheme-M.md.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Resolution.StepBelow

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w

section Lattice

variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι] {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

/-- The first projection `M″ → M`. -/
abbrev stepProj : stepLattice ω →+ ι := (AddMonoidHom.fst ι ℤ).comp (stepLattice ω).subtype

theorem stepProj_surjective : Function.Surjective (stepProj ω) :=
  fun m => ⟨⟨(m, stepWeight ω m), stepWeight_mem ω m⟩, rfl⟩

variable {ω}

/-- A subgroup of `M″` containing `(0, -r)` and `(m, n)` contains every `(m, n')` of `M″`. -/
theorem mem_of_mem_of_neg_r {H : AddSubgroup (stepLattice ω)}
    (hτ : (⟨(0, -(r : ℤ)), neg_r_mem⟩ : stepLattice ω) ∈ H) {m : ι} {n n' : ℤ}
    {hmn : (m, n) ∈ stepLattice ω} (hmem : (⟨(m, n), hmn⟩ : stepLattice ω) ∈ H)
    (hmn' : (m, n') ∈ stepLattice ω) : (⟨(m, n'), hmn'⟩ : stepLattice ω) ∈ H := by
  have h0 : ((n' - n : ℤ) : ZMod r) = 0 := by
    rw [Int.cast_sub, (mem_stepLattice ω).1 hmn, (mem_stepLattice ω).1 hmn', sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have : (⟨(m, n'), hmn'⟩ : stepLattice ω)
      = ⟨(m, n), hmn⟩ + (-q) • (⟨(0, -(r : ℤ)), neg_r_mem⟩ : stepLattice ω) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp
    · simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul]
      linarith
  rw [this]
  exact add_mem hmem (H.zsmul_mem hτ _)

end Lattice

/-- (e): off the centre the stabiliser lattice is unchanged. -/
theorem stepOffCentre : Spec.StepOffCentre.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h P'' hP τ hτ hτP
  have centre := stepBelowCentre k A ι 𝒜 r ω B ℬ φ h P'' hP τ hτ
  have hτmem : (⟨(0, -(r : ℤ)), neg_r_mem⟩ : stepLattice ω) ∈ stabLattice ℬ P'' := by
    obtain ⟨τ', hτ', hφ⟩ := h.exists_tau
    obtain rfl : τ' = τ := h.1 (hφ.trans hτ.symm)
    exact AddSubgroup.subset_closure ⟨τ', hτ', hτP⟩
  have hτpow : ∀ j : ℕ, τ ^ j ∉ P'' := fun j hj => hτP (hP.mem_of_pow_mem _ hj)
  have key : stabLattice ℬ P'' = (stabLattice 𝒜 (stepBelow 𝒜 r φ P'')).comap (stepProj ω) := by
    apply le_antisymm
    · refine (AddSubgroup.closure_le _).2 ?_
      rintro p ⟨b, hb, hbP⟩
      obtain ⟨a, ha, -, hφ⟩ := h.of_mem hb
      refine AddSubgroup.subset_closure ⟨a, ha, fun haP => hbP ?_⟩
      obtain ⟨y, -, hy⟩ := h.exists_y ha
      have hyP : y ∈ P'' := ((centre p.1.1 a ha y hy).2 hτP).2 haP
      have hcast : ((p.1.2 : ℤ) : ZMod r) = ((stepWeight ω p.1.1 : ℤ) : ZMod r) := by
        rw [(mem_stepLattice' ω).1 p.2, stepWeight_cast]
      rcases le_total p.1.2 (stepWeight ω p.1.1) with hle | hle
      · obtain ⟨j, hj⟩ := exists_nat_of_cast_eq hcast hle
        have : b = y * τ ^ j := by
          apply h.1
          rw [map_mul, map_pow, hy, hτ, ← hφ, hj, T_pow, mul_assoc, ← T_add]
          congr 2
          ring
        rw [this]
        exact P''.mul_mem_right _ hyP
      · obtain ⟨j, hj⟩ := exists_nat_of_cast_eq hcast.symm hle
        have : b * τ ^ j = y := by
          apply h.1
          rw [map_mul, map_pow, hy, hτ, ← hφ, hj, T_pow, mul_assoc, ← T_add]
          congr 2
          ring
        rw [← this] at hyP
        exact (hP.mem_or_mem hyP).resolve_right (hτpow j)
    · intro p hp
      rw [AddSubgroup.mem_comap] at hp
      have main : ∀ m ∈ stabLattice 𝒜 (stepBelow 𝒜 r φ P''), ∀ (n : ℤ)
          (hmn : (m, n) ∈ stepLattice ω), (⟨(m, n), hmn⟩ : stepLattice ω) ∈ stabLattice ℬ P'' := by
        intro m hm
        induction hm using AddSubgroup.closure_induction with
        | mem m hm =>
          obtain ⟨a, ha, haP⟩ := hm
          intro n hmn
          obtain ⟨y, hyℬ, hy⟩ := h.exists_y ha
          have hyP : y ∉ P'' := fun hyP => haP (((centre m a ha y hy).2 hτP).1 hyP)
          exact mem_of_mem_of_neg_r hτmem (AddSubgroup.subset_closure ⟨y, hyℬ, hyP⟩) hmn
        | zero =>
          intro n hmn
          exact mem_of_mem_of_neg_r hτmem (hmn := (stepLattice ω).zero_mem)
            (zero_mem (stabLattice ℬ P'')) hmn
        | add m₁ m₂ _ _ ih₁ ih₂ =>
          intro n hmn
          have h₂ : (m₂, n - stepWeight ω m₁) ∈ stepLattice ω := by
            rw [mem_stepLattice, Int.cast_sub, (mem_stepLattice ω).1 hmn, stepWeight_cast,
              map_add]
            abel
          have := add_mem (ih₁ _ (stepWeight_mem ω m₁)) (ih₂ _ h₂)
          convert this using 1
          refine Subtype.ext (Prod.ext rfl ?_)
          simp
        | neg m _ ih =>
          intro n hmn
          have h₁ : (m, -n) ∈ stepLattice ω := by
            rw [mem_stepLattice, Int.cast_neg, (mem_stepLattice ω).1 hmn, map_neg, neg_neg]
          have := neg_mem (ih _ h₁)
          convert this using 1
          refine Subtype.ext (Prod.ext rfl ?_)
          simp
      exact main p.1.1 hp p.1.2 p.2
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    exact AddSubgroup.index_comap_of_surjective _ (stepProj_surjective ω)
  · intro m a ha y hy hyP hω hle
    have haP : a ∉ stepBelow 𝒜 r φ P'' := fun haP => hyP (((centre m a ha y hy).2 hτP).2 haP)
    exact hω (hle (AddSubgroup.subset_closure ⟨a, ha, haP⟩))

/-- (h): homogeneous units in every degree are preserved. -/
theorem stepUnits : Spec.StepUnits.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ φ h hr hsurj ρ ρ'' hρ hunits p
  have hr0 : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  -- an element `w = ρ^N₁` of `A_0 ∩ I_r`
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, ω m₁ ≠ 0 := by
    have : Fact (1 < r) := ⟨hr⟩
    obtain ⟨m₁, hm₁⟩ := hsurj 1
    exact ⟨m₁, by rw [hm₁]; exact one_ne_zero⟩
  obtain ⟨u₁, hu₁, u₁', hu₁', N₁, hN₁⟩ := hunits m₁
  have hw0 : u₁ * u₁' ∈ 𝒜 0 := by
    have := SetLike.mul_mem_graded hu₁ hu₁'
    rwa [add_neg_cancel] at this
  have hwr : u₁ * u₁' ∈ stepFiltration 𝒜 ω r := by
    have h1 := mul_mem_stepFiltration 𝒜 ω (mem_stepFiltration_of_mem 𝒜 ω hu₁)
      (mem_stepFiltration_of_mem 𝒜 ω hu₁')
    refine stepFiltration_antitone 𝒜 ω ?_ h1
    have hcast : (((0 : ℤ)) : ZMod r)
        = ((stepWeight ω m₁ + stepWeight ω (-m₁) : ℤ) : ZMod r) := by
      rw [Int.cast_add, stepWeight_cast, stepWeight_cast, map_neg]; simp
    obtain ⟨j, hj⟩ := exists_nat_of_cast_eq hcast
      (add_nonneg (stepWeight_nonneg ω _) (stepWeight_nonneg ω _))
    have hpos : 0 < stepWeight ω m₁ :=
      lt_of_le_of_ne (stepWeight_nonneg ω _) (fun h0 => hm₁ ((stepWeight_eq_zero ω).1 h0.symm))
    have hneg := stepWeight_nonneg ω (-m₁)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; simp at hj; omega
    · have : (r : ℤ) * 1 ≤ r * j := mul_le_mul_of_nonneg_left (by exact_mod_cast hj0) hr0.le
      omega
  have hwpow : ∀ j : ℕ, (u₁ * u₁') ^ j ∈ 𝒜 0 ⊓ stepFiltration 𝒜 ω (j * r) := fun j =>
    ⟨by simpa using SetLike.pow_mem_graded j hw0, pow_mem_stepFiltration 𝒜 ω hwr j⟩
  -- the degree `p = (m, n)`, `n = ω(m) + r q`
  obtain ⟨u, hu, u', hu', N, hN⟩ := hunits p.1.1
  have h0 : ((p.1.2 - stepWeight ω p.1.1 : ℤ) : ZMod r) = 0 := by
    rw [Int.cast_sub, (mem_stepLattice' ω).1 p.2, stepWeight_cast, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have hq1 : (r : ℤ) * q ≤ r * (q.toNat : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat q) hr0.le
  have hq2 : (r : ℤ) * (-q) ≤ r * ((-q).toNat : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat (-q)) hr0.le
  have hsw := stepWeight_nonneg ω p.1.1
  have hsw' := stepWeight_nonneg ω (-p.1.1)
  have hb1 : u * (u₁ * u₁') ^ q.toNat ∈ 𝒜 p.1.1 := by
    have := SetLike.mul_mem_graded hu (hwpow q.toNat).1
    rwa [add_zero] at this
  have hb2 : u * (u₁ * u₁') ^ q.toNat ∈ stepFiltration 𝒜 ω p.1.2 := by
    refine stepFiltration_antitone 𝒜 ω ?_ (mul_mem_stepFiltration 𝒜 ω
      (mem_stepFiltration_of_mem 𝒜 ω hu) (hwpow q.toNat).2)
    nlinarith
  have hc1 : u' * (u₁ * u₁') ^ (-q).toNat ∈ 𝒜 (-p.1.1) := by
    have := SetLike.mul_mem_graded hu' (hwpow (-q).toNat).1
    rwa [add_zero] at this
  have hc2 : u' * (u₁ * u₁') ^ (-q).toNat ∈ stepFiltration 𝒜 ω (-p.1.2) := by
    refine stepFiltration_antitone 𝒜 ω ?_ (mul_mem_stepFiltration 𝒜 ω
      (mem_stepFiltration_of_mem 𝒜 ω hu') (hwpow (-q).toNat).2)
    nlinarith
  obtain ⟨b, hb, hφb⟩ := (h.2 p _).2 ⟨_, hb1, hb2, rfl⟩
  obtain ⟨c, hc, hφc⟩ := (h.2 (-p) _).2 ⟨_, hc1, hc2, rfl⟩
  refine ⟨b, hb, c, hc, N + N₁ * (q.toNat + (-q).toNat), h.1 ?_⟩
  rw [map_mul, hφb, hφc, map_pow, hρ, ← map_pow]
  have hT : (T p.1.2 * T (-p).1.2 : A[T;T⁻¹]) = 1 := by
    rw [← T_add, ← T_zero]
    congr 1
    simp
  calc C (u * (u₁ * u₁') ^ q.toNat) * T p.1.2 * (C (u' * (u₁ * u₁') ^ (-q).toNat) * T (-p).1.2)
      = C (u * (u₁ * u₁') ^ q.toNat * (u' * (u₁ * u₁') ^ (-q).toNat))
          * (T p.1.2 * T (-p).1.2 : A[T;T⁻¹]) := by
        rw [map_mul C (u * (u₁ * u₁') ^ q.toNat)]; ring
    _ = C (ρ ^ (N + N₁ * (q.toNat + (-q).toNat))) := by
      rw [hT, mul_one]
      congr 1
      rw [pow_add, pow_mul, ← hN, ← hN₁, pow_add]
      ring

end QHKernels.RouteC

end
