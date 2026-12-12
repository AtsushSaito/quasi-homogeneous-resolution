module

/-
Early/StackyFan/AlgA.lean — task T046: for a well-formed stacky fan with a set `D` of distinguished
rays there is a finite sequence of `DistStep`s after which every distinguished ray is independent
in every cone containing it (Spec.StackyFanAlgA, existence only).

The argument follows Bergh, arXiv:1409.5713v1, Algorithm A (pp. 14-15), without the ordering of
the rays (no functoriality).  One round:
* take a face `σ₀` carrying a lattice point `x` in the relative interior of its parallelotope and
  containing a distinguished ray; write `N x = Σ_{δ ∈ σ₀ ∩ D} s_δ δ + Σ_{ρ ∈ σ₀ ∖ D} s_ρ ρ`;
* step A3: root the distinguished rays `δ` of `σ₀` by `s_δ` (`reach_scale_dist`);
* steps A4-A5 (`inner_loop`): star subdivisions at `E ∪ R`, where `E` is the set of distinguished
  rays of the current support (`E = {ε}` after the first subdivision) and `R` the set of
  non-distinguished rays whose coefficient is still positive; the invariant is
  `N x = Σ_{δ ∈ E} δ + Σ_{ρ ∈ R} e_ρ ρ`.  At the end every generating cone is either an untouched
  old cone, or has fewer non-distinguished rays than the old cone `c ⊇ σ₀` it comes from, or is
  `(c ∖ {δ}) ∪ {N x}` with `δ` distinguished, of smaller multiplicity than `c`.
The measure is the vector `a ↦ Σ_{c, nd c ≥ a} (#c + 1) ^ mult c` (`nd` = number of
non-distinguished rays), compared lexicographically from the top index down
(`Pi.Lex.wellFounded`); no multiset order is needed.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Early.StackyFan.AlgB
public import Mathlib.Data.DFinsupp.WellFounded

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

/-! ### Multiplicity drops when a ray is replaced by a ray through an interior lattice point -/

/-- `star_mult_lt` without reference to a star subdivision: if `x` is a lattice point in the
relative interior of the parallelotope of `σ ⊆ c` and `ρ ∈ σ`, then `(c ∖ {ρ}) ∪ {N x}` has
smaller multiplicity than `c`. -/
theorem insert_mult_lt {c σ : Finset (Lat n)} (hc : LI c) (hσ : σ ⊆ c) {ρ : Lat n} (hρ : ρ ∈ σ)
    {x : Lat n} {N : ℕ} (hN : 0 < N) {a : Lat n → ℚ}
    (ha : ∀ u ∈ σ.image primPart, 0 < a u ∧ a u < 1)
    (hx : toQ x = ∑ u ∈ σ.image primPart, a u • toQ u) :
    mult (insert (N • x) (c.erase ρ)) < mult c := by
  classical
  have hU : LI (c.image primPart) := resc_li hc (prim_q hc) (prim_pos hc)
  have hinj := resc_injOn hc (prim_q hc) (prim_pos hc)
  have hσU : σ.image primPart ⊆ c.image primPart := Finset.image_subset_image hσ
  have hu₀σ : primPart ρ ∈ σ.image primPart := Finset.mem_image_of_mem _ hρ
  have hu₀ : primPart ρ ∈ c.image primPart := hσU hu₀σ
  have hW : (c.erase ρ).image primPart ⊆ (c.image primPart).erase (primPart ρ) := by
    intro w hw
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hτ)⟩
    exact Finset.ne_of_mem_erase hτ
      (hinj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hτ)) (Finset.mem_coe.mpr (hσ hρ)) h)
  have hx' : toQ x = ∑ u ∈ c.image primPart,
      (if u ∈ σ.image primPart then a u else 0) • toQ u := by
    rw [hx, sum_extend hσU a]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, toQ_zero] at hx'
    have := hU _ hx'.symm _ hu₀
    rw [ite_eq_left hu₀σ] at this
    exact (ha _ hu₀σ).1.ne' this
  have hk : (0 : ℚ) < content x := Nat.cast_pos.mpr (content_pos hx0)
  have hk1 : (1 : ℚ) ≤ content x := by exact_mod_cast content_pos hx0
  have hp : toQ (primPart x) = ∑ u ∈ c.image primPart,
      (1 / (content x : ℚ) * if u ∈ σ.image primPart then a u else 0) • toQ u := by
    have h1 : toQ (primPart x) = (1 / (content x : ℚ)) • toQ x := by
      conv_rhs => rw [toQ_primPart x]
      rw [smul_smul, one_div, inv_mul_cancel₀ hk.ne', one_smul]
    rw [h1, hx', Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [smul_smul]
  have key := box_card_lt hU hu₀ hW hp (by
      rw [ite_eq_left hu₀σ]
      exact mul_pos (one_div_pos.mpr hk) (ha _ hu₀σ).1) hx' (fun u _ => by
      split_ifs with h
      · exact ⟨(ha u h).1.le, (ha u h).2⟩
      · exact ⟨le_refl _, one_pos⟩) (by
      rw [ite_eq_left hu₀σ, one_div]
      exact mul_le_of_le_one_left (ha _ hu₀σ).1.le (inv_le_one_of_one_le₀ hk1))
  rw [mult_eq_ncard, mult_eq_ncard, Finset.image_insert, primPart_nsmul hN]
  exact key

/-! ### The new vector of a star subdivision is new -/

/-- In a well-formed fan, if the sum of the vectors of a face `σ` is a vector of the fan, then
`σ` consists of that vector only. -/
theorem star_new {F : StackyFan n} (hF : F.IsStackyFan) {c c' σ : Finset (Lat n)}
    (hc : c ∈ F.cones) (hσ : σ ⊆ c) (hc' : c' ∈ F.cones) (hv : (∑ τ ∈ σ, τ) ∈ c') :
    ∀ τ ∈ σ, τ = ∑ τ ∈ σ, τ := by
  classical
  intro τ hτ
  have e : ∑ τ' ∈ c, (if τ' ∈ σ then (1 : ℚ) else 0) • toQ τ' =
      ∑ τ' ∈ c', (if τ' = ∑ τ ∈ σ, τ then (1 : ℚ) else 0) • toQ τ' := by
    rw [sum_single_coef hv, one_smul, toQ_sum, ← sum_extend hσ fun _ => (1 : ℚ)]
    exact Finset.sum_congr rfl fun τ' _ => one_smul _ _
  obtain ⟨hz, hab⟩ := wf_agree hF hc hc' (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => by split_ifs <;> norm_num) e
  by_cases hτ' : τ ∈ c'
  · have h1 := hab τ (hσ hτ) hτ'
    rw [ite_eq_left hτ] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    norm_num at h1
  · have h1 := hz τ (hσ hτ) hτ'
    rw [ite_eq_left hτ] at h1
    norm_num at h1

/-! ### The number of non-distinguished vectors of a cone -/

/-- The number of vectors of `c` that are not in `D`. -/
def nd (D c : Finset (Lat n)) : ℕ := (c \ D).card

theorem nd_le_card (D c : Finset (Lat n)) : nd D c ≤ c.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem nd_mono {D D' : Finset (Lat n)} (h : D ⊆ D') (c : Finset (Lat n)) : nd D' c ≤ nd D c :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl c) h)

theorem nd_insert_erase_le {D D' : Finset (Lat n)} (h : D ⊆ D') {v : Lat n} (hv : v ∈ D')
    (c : Finset (Lat n)) (τ : Lat n) : nd D' (insert v (c.erase τ)) ≤ nd D c := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
  rcases Finset.mem_insert.mp h1 with rfl | h1
  · exact absurd hv h2
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase h1, fun hD => h2 (h hD)⟩

theorem nd_insert_erase_lt {D D' : Finset (Lat n)} (h : D ⊆ D') {v : Lat n} (hv : v ∈ D')
    {c : Finset (Lat n)} {τ : Lat n} (hτ : τ ∈ c) (hτD : τ ∉ D) :
    nd D' (insert v (c.erase τ)) < nd D c := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨τ, Finset.mem_sdiff.mpr ⟨hτ, hτD⟩, fun ht => ?_⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_insert.mp h1 with rfl | h1
    · exact absurd hv h2
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase h1, fun hD => h2 (h hD)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_insert.mp h1 with rfl | h1
    · exact h2 hv
    · exact Finset.notMem_erase τ c h1

theorem nd_image_le (f : Lat n → Lat n) (D c : Finset (Lat n)) :
    nd (D.image f) (c.image f) ≤ nd D c := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := c \ D) (f := f))
  intro t ht
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  exact Finset.mem_image_of_mem f
    (Finset.mem_sdiff.mpr ⟨hτ, fun hD => h2 (Finset.mem_image_of_mem f hD)⟩)

/-! ### The inner loop (steps A4-A5) -/

/-- The last star subdivision of the inner loop: the support consists of distinguished rays
only. -/
theorem inner_base {F : StackyFan n} {D E : Finset (Lat n)} (hF : F.IsStackyFan) (hED : E ⊆ D)
    (hE : E.Nonempty) (hc : ∃ c ∈ F.cones, E ⊆ c) :
    ∃ (F' : StackyFan n) (D' : Finset (Lat n)),
      Relation.ReflTransGen StackyFan.DistStep (F, D) (F', D') ∧ F'.IsStackyFan ∧ D ⊆ D' ∧
      (∑ δ ∈ E, δ) ∈ D' ∧
      ∀ c' ∈ F'.cones, (c' ∈ F.cones ∧ ¬ E ⊆ c') ∨
        ∃ c ∈ F.cones, E ⊆ c ∧ ((∃ δ ∈ E, c' = insert (∑ δ ∈ E, δ) (c.erase δ)) ∨
          nd D' c' < nd D c) := by
  classical
  obtain ⟨δ₀, hδ₀⟩ := hE
  refine ⟨F.star E, insert (∑ δ ∈ E, δ) D, Relation.ReflTransGen.single (Or.inl
    ⟨E, hc, ⟨δ₀, Finset.mem_inter.mpr ⟨hδ₀, hED hδ₀⟩⟩, rfl⟩), (star_wf hF ⟨δ₀, hδ₀⟩).1,
    Finset.subset_insert _ _, Finset.mem_insert_self _ _, fun c' hc' => ?_⟩
  rcases mem_star_cones.mp hc' with h | ⟨c, hc, hσ, ρ, hρ, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, hc, hσ, Or.inl ⟨ρ, hρ, rfl⟩⟩

/-- Steps A4-A5 of Algorithm A.  `E` is the set of distinguished rays of the current support,
`R` the set of its non-distinguished rays, `e` their coefficients, and
`w = Σ_{δ ∈ E} δ + Σ_{ρ ∈ R} e_ρ ρ`.  After finitely many star subdivisions every generating
cone is an untouched old cone, or `(c ∖ {δ}) ∪ {w}` for an old cone `c ⊇ E ∪ R` and `δ ∈ E`, or
has fewer non-distinguished rays than an old cone `c ⊇ E ∪ R`. -/
theorem inner_loop (w : Lat n) : ∀ (m : ℕ) (F : StackyFan n) (D E R : Finset (Lat n))
    (e : Lat n → ℕ), F.IsStackyFan → E ⊆ D → E.Nonempty → (∀ ρ ∈ R, ρ ∉ D) →
    (∃ c ∈ F.cones, E ∪ R ⊆ c) → (∀ ρ ∈ R, 0 < e ρ ∧ e ρ ≤ m) →
    w = ∑ δ ∈ E, δ + ∑ ρ ∈ R, e ρ • ρ →
    ∃ (F' : StackyFan n) (D' : Finset (Lat n)),
      Relation.ReflTransGen StackyFan.DistStep (F, D) (F', D') ∧ F'.IsStackyFan ∧ D ⊆ D' ∧
      w ∈ D' ∧
      ∀ c' ∈ F'.cones, (c' ∈ F.cones ∧ ¬ E ∪ R ⊆ c') ∨
        ∃ c ∈ F.cones, E ∪ R ⊆ c ∧ ((∃ δ ∈ E, c' = insert w (c.erase δ)) ∨
          nd D' c' < nd D c) := by
  classical
  have base : ∀ (F : StackyFan n) (D E R : Finset (Lat n)) (e : Lat n → ℕ), F.IsStackyFan →
      E ⊆ D → E.Nonempty → (∃ c ∈ F.cones, E ∪ R ⊆ c) → R = ∅ →
      w = ∑ δ ∈ E, δ + ∑ ρ ∈ R, e ρ • ρ →
      ∃ (F' : StackyFan n) (D' : Finset (Lat n)),
        Relation.ReflTransGen StackyFan.DistStep (F, D) (F', D') ∧ F'.IsStackyFan ∧ D ⊆ D' ∧
        w ∈ D' ∧
        ∀ c' ∈ F'.cones, (c' ∈ F.cones ∧ ¬ E ∪ R ⊆ c') ∨
          ∃ c ∈ F.cones, E ∪ R ⊆ c ∧ ((∃ δ ∈ E, c' = insert w (c.erase δ)) ∨
            nd D' c' < nd D c) := by
    intro F D E R e hF hED hE hc hR hw
    subst hR
    rw [Finset.sum_empty, add_zero] at hw
    subst hw
    simp only [Finset.union_empty] at hc ⊢
    exact inner_base hF hED hE hc
  intro m
  induction m with
  | zero =>
    intro F D E R e hF hED hE hRD hc he hw
    refine base F D E R e hF hED hE hc ?_ hw
    refine Finset.eq_empty_of_forall_notMem fun ρ hρ => ?_
    have := he ρ hρ
    omega
  | succ m ih =>
    intro F D E R e hF hED hE hRD hc he hw
    by_cases hR : R = ∅
    · exact base F D E R e hF hED hE hc hR hw
    obtain ⟨ρ₁, hρ₁⟩ := Finset.nonempty_of_ne_empty hR
    obtain ⟨δ₀, hδ₀⟩ := hE
    obtain ⟨c₀, hc₀, hσc₀⟩ := hc
    have hδ₀σ : δ₀ ∈ E ∪ R := Finset.mem_union_left _ hδ₀
    have hne : (E ∪ R).Nonempty := ⟨δ₀, hδ₀σ⟩
    have hF₁ := (star_wf hF hne).1
    have hdisj : Disjoint E R := Finset.disjoint_left.mpr fun t ht ht' => hRD t ht' (hED ht)
    have hnew : ∀ c' ∈ F.cones, (∑ τ ∈ E ∪ R, τ) ∉ c' := by
      intro c' hc' hv
      have h1 := star_new hF hc₀ hσc₀ hc' hv
      have h2 := h1 δ₀ hδ₀σ
      have h3 := h1 ρ₁ (Finset.mem_union_right _ hρ₁)
      exact hRD ρ₁ hρ₁ (h3.trans h2.symm ▸ hED hδ₀)
    have hstep : StackyFan.DistStep (F, D) (F.star (E ∪ R), insert (∑ τ ∈ E ∪ R, τ) D) :=
      Or.inl ⟨E ∪ R, ⟨c₀, hc₀, hσc₀⟩, ⟨δ₀, Finset.mem_inter.mpr ⟨hδ₀σ, hED hδ₀⟩⟩, rfl⟩
    have hw' : w = ∑ δ ∈ ({∑ τ ∈ E ∪ R, τ} : Finset (Lat n)), δ +
        ∑ ρ ∈ R.filter (fun ρ => 1 < e ρ), (e ρ - 1) • ρ := by
      have h1 : ∑ ρ ∈ R.filter (fun ρ => 1 < e ρ), (e ρ - 1) • ρ = ∑ ρ ∈ R, (e ρ - 1) • ρ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ρ hρ hρ'
        have : e ρ - 1 = 0 := by
          by_contra h0
          exact hρ' (Finset.mem_filter.mpr ⟨hρ, by omega⟩)
        rw [this, zero_smul]
      rw [Finset.sum_singleton, h1, Finset.sum_union hdisj, add_assoc, ← Finset.sum_add_distrib,
        hw]
      congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have := (he ρ hρ).1
      conv_lhs => rw [show e ρ = 1 + (e ρ - 1) by omega]
      rw [add_smul, one_smul]
    obtain ⟨F', D', hreach, hF', hDD', hwD', hcl⟩ := ih (F.star (E ∪ R))
      (insert (∑ τ ∈ E ∪ R, τ) D) {∑ τ ∈ E ∪ R, τ} (R.filter fun ρ => 1 < e ρ)
      (fun ρ => e ρ - 1) hF₁ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
      (fun ρ hρ hρD => by
        have hρR := (Finset.mem_filter.mp hρ).1
        rcases Finset.mem_insert.mp hρD with h | h
        · exact hnew c₀ hc₀ (h ▸ hσc₀ (Finset.mem_union_right _ hρR))
        · exact hRD ρ hρR h)
      ⟨insert (∑ τ ∈ E ∪ R, τ) (c₀.erase δ₀),
        mem_star_cones.mpr (Or.inr ⟨c₀, hc₀, hσc₀, δ₀, hδ₀σ, rfl⟩), fun t ht => by
        rcases Finset.mem_union.mp ht with h | h
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_insert_self _ _
        · have hρR := (Finset.mem_filter.mp h).1
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun heq => hRD t hρR (heq ▸ hED hδ₀), hσc₀ (Finset.mem_union_right _ hρR)⟩)⟩
      (fun ρ hρ => by
        have h1 := (Finset.mem_filter.mp hρ).2
        have h2 := (he ρ (Finset.mem_filter.mp hρ).1).2
        omega) hw'
    have hD1 : D ⊆ insert (∑ τ ∈ E ∪ R, τ) D := Finset.subset_insert _ _
    refine ⟨F', D', Relation.ReflTransGen.head hstep hreach, hF', hD1.trans hDD', hwD',
      fun c'' hc'' => ?_⟩
    rcases hcl c'' hc'' with ⟨hc1, hnot⟩ | ⟨c1, hc1, hsub1, hcase⟩
    · rcases mem_star_cones.mp hc1 with h | ⟨c, hc, hσc, τ, hτ, rfl⟩
      · exact Or.inl h
      · rcases Finset.mem_union.mp hτ with hτE | hτR
        · exfalso
          apply hnot
          intro t ht
          rcases Finset.mem_union.mp ht with h | h
          · rw [Finset.mem_singleton.mp h]
            exact Finset.mem_insert_self _ _
          · have hρR := (Finset.mem_filter.mp h).1
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun heq => hRD t hρR (heq ▸ hED hτE), hσc (Finset.mem_union_right _ hρR)⟩)
        · exact Or.inr ⟨c, hc, hσc, Or.inr (lt_of_le_of_lt (nd_mono hDD' _)
            (nd_insert_erase_lt hD1 (Finset.mem_insert_self _ _) (hσc hτ) (hRD τ hτR)))⟩
    · have hε : (∑ τ ∈ E ∪ R, τ) ∈ c1 :=
        hsub1 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      rcases mem_star_cones.mp hc1 with h | ⟨c, hc, hσc, τ, hτ, rfl⟩
      · exact absurd hε (hnew c1 h.1)
      · have key : nd (insert (∑ τ ∈ E ∪ R, τ) D) (insert (∑ τ ∈ E ∪ R, τ) (c.erase τ)) ≤
            nd D c := nd_insert_erase_le hD1 (Finset.mem_insert_self _ _) c τ
        rcases Finset.mem_union.mp hτ with hτE | hτR
        · rcases hcase with ⟨δ, hδ, rfl⟩ | hlt
          · rw [Finset.mem_singleton.mp hδ, Finset.erase_insert
              (fun h => hnew c hc (Finset.mem_of_mem_erase h))]
            exact Or.inr ⟨c, hc, hσc, Or.inl ⟨τ, hτE, rfl⟩⟩
          · exact Or.inr ⟨c, hc, hσc, Or.inr (lt_of_lt_of_le hlt key)⟩
        · have key' : nd (insert (∑ τ ∈ E ∪ R, τ) D) (insert (∑ τ ∈ E ∪ R, τ) (c.erase τ)) <
              nd D c := nd_insert_erase_lt hD1 (Finset.mem_insert_self _ _) (hσc hτ) (hRD τ hτR)
          rcases hcase with ⟨δ, hδ, rfl⟩ | hlt
          · exact Or.inr ⟨c, hc, hσc, Or.inr (lt_of_le_of_lt
              (nd_insert_erase_le hDD' hwD' _ _) key')⟩
          · exact Or.inr ⟨c, hc, hσc, Or.inr (hlt.trans key')⟩

/-! ### Root constructions along distinguished rays (step A3) -/

theorem scale_comp {F : StackyFan n} (hF : F.IsStackyFan) {T' : Finset (Lat n)} {ρ₀ : Lat n}
    (hρ₀ : ρ₀ ∉ T') (hρ₀F : ρ₀ ∈ F.rays) (hT' : T' ⊆ F.rays) {s : Lat n → ℕ}
    (hs : ∀ τ, 0 < s τ) (h1 : ∀ τ, τ ∉ insert ρ₀ T' → s τ = 1) (ρ : Lat n) :
    scaleBy (fun τ => if τ ∈ T' then s τ else 1) (scaleRay ρ₀ (s ρ₀) ρ) = scaleBy s ρ := by
  classical
  unfold scaleBy scaleRay
  by_cases h : ρ = ρ₀
  · subst h
    rw [ite_eq_left rfl]
    have hnot : s ρ • ρ ∉ T' := by
      intro hmem
      have := rays_parallel hF (hs ρ) hρ₀F (hT' hmem)
      rw [this] at hmem
      exact hρ₀ hmem
    dsimp only
    rw [ite_eq_right hnot, one_smul]
  · rw [ite_eq_right h]
    dsimp only
    by_cases hρT : ρ ∈ T'
    · rw [ite_eq_left hρT]
    · rw [ite_eq_right hρT, h1 ρ fun hm => (Finset.mem_insert.mp hm).elim h hρT]

theorem reach_scale_dist : ∀ (T : Finset (Lat n)) (F : StackyFan n) (D : Finset (Lat n))
    (s : Lat n → ℕ), F.IsStackyFan → T ⊆ F.rays → T ⊆ D → (∀ τ, 0 < s τ) →
    (∀ τ, τ ∉ T → s τ = 1) →
    Relation.ReflTransGen StackyFan.DistStep (F, D) (scaleFan F s, D.image (scaleBy s)) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro F D s _ _ _ _ h1
    have hid : scaleBy s = id := by
      funext ρ
      simp [scaleBy, h1 ρ (Finset.notMem_empty ρ)]
    rw [scaleFan_one F fun τ => h1 τ (Finset.notMem_empty τ), hid, Finset.image_id]
  | insert ρ₀ T' hρ₀ ih =>
    intro F D s hF hT hTD hs h1
    have hρ₀F : ρ₀ ∈ F.rays := hT (Finset.mem_insert_self ρ₀ T')
    have hT'F : T' ⊆ F.rays := fun τ hτ => hT (Finset.mem_insert_of_mem hτ)
    have hstep : StackyFan.DistStep (F, D)
        (F.root ρ₀ (s ρ₀), D.image (scaleRay ρ₀ (s ρ₀))) :=
      Or.inr ⟨ρ₀, hTD (Finset.mem_insert_self ρ₀ T'), hρ₀F, s ρ₀, hs ρ₀, rfl⟩
    have hF₁ := (root_wf hF ρ₀ (hs ρ₀)).1
    have hfix : ∀ τ ∈ T', scaleRay ρ₀ (s ρ₀) τ = τ := by
      intro τ hτ
      have hne : τ ≠ ρ₀ := fun h => hρ₀ (h ▸ hτ)
      unfold scaleRay
      rw [ite_eq_right hne]
    have hT' : T' ⊆ (F.root ρ₀ (s ρ₀)).rays := by
      intro τ hτ
      obtain ⟨c, hc, hτc⟩ := mem_rays.mp (hT'F hτ)
      refine mem_rays.mpr ⟨c.image (scaleRay ρ₀ (s ρ₀)), Finset.mem_image_of_mem _ hc, ?_⟩
      rw [← hfix τ hτ]
      exact Finset.mem_image_of_mem _ hτc
    have hT'D : T' ⊆ D.image (scaleRay ρ₀ (s ρ₀)) := by
      intro τ hτ
      rw [← hfix τ hτ]
      exact Finset.mem_image_of_mem _ (hTD (Finset.mem_insert_of_mem hτ))
    have hrest := ih (F.root ρ₀ (s ρ₀)) (D.image (scaleRay ρ₀ (s ρ₀)))
      (fun τ => if τ ∈ T' then s τ else 1) hF₁ hT' hT'D
      (fun τ => by split_ifs <;> simp [hs τ]) (fun τ hτ => by rw [ite_eq_right hτ])
    have hcomp := scale_comp hF hρ₀ hρ₀F hT'F hs h1
    have heqF : scaleFan (F.root ρ₀ (s ρ₀)) (fun τ => if τ ∈ T' then s τ else 1) =
        scaleFan F s := by
      unfold scaleFan StackyFan.root
      congr 1
      rw [Finset.image_image]
      refine Finset.image_congr fun c _ => ?_
      show (c.image (scaleRay ρ₀ (s ρ₀))).image _ = c.image (scaleBy s)
      rw [Finset.image_image]
      exact Finset.image_congr fun ρ _ => hcomp ρ
    have heqD : (D.image (scaleRay ρ₀ (s ρ₀))).image
        (scaleBy fun τ => if τ ∈ T' then s τ else 1) = D.image (scaleBy s) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun ρ _ => hcomp ρ
    rw [heqF, heqD] at hrest
    exact Relation.ReflTransGen.head hstep hrest

/-! ### The size of the cones does not grow -/

theorem distStep_card {A : ℕ} {P P' : StackyFan n × Finset (Lat n)}
    (h : StackyFan.DistStep P P') (hA : ∀ c ∈ P.1.cones, c.card ≤ A) :
    ∀ c ∈ P'.1.cones, c.card ≤ A := by
  classical
  rcases h with ⟨σ, _, _, rfl⟩ | ⟨ρ, _, _, d, _, rfl⟩
  · intro c' hc'
    rcases mem_star_cones.mp hc' with h | ⟨c, hc, hσ, ρ, hρ, rfl⟩
    · exact hA c' h.1
    · have h1 := Finset.card_insert_le (∑ τ ∈ σ, τ) (c.erase ρ)
      have h2 := Finset.card_erase_of_mem (hσ hρ)
      have h3 : 0 < c.card := Finset.card_pos.mpr ⟨ρ, hσ hρ⟩
      have h4 := hA c hc
      omega
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact Finset.card_image_le.trans (hA c hc)

theorem distSteps_card {A : ℕ} {P P' : StackyFan n × Finset (Lat n)}
    (h : Relation.ReflTransGen StackyFan.DistStep P P') (hA : ∀ c ∈ P.1.cones, c.card ≤ A) :
    ∀ c ∈ P'.1.cones, c.card ≤ A := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact distStep_card hstep ih

/-! ### The measure -/

/-- The cumulative weight of the generating cones with at least `a` non-distinguished vectors. -/
noncomputable def cum (F : StackyFan n) (D : Finset (Lat n)) (a : ℕ) : ℕ :=
  ∑ c ∈ F.cones.filter (fun c => a ≤ nd D c), weight c

theorem cum_scale_le (F : StackyFan n) (D : Finset (Lat n)) {s : Lat n → ℕ} (hs : ∀ ρ, 0 < s ρ)
    (a : ℕ) : cum (scaleFan F s) (D.image (scaleBy s)) a ≤ cum F D a := by
  classical
  unfold cum
  have hsub : (scaleFan F s).cones.filter (fun c => a ≤ nd (D.image (scaleBy s)) c) ⊆
      (F.cones.filter (fun c => a ≤ nd D c)).image (fun c => c.image (scaleBy s)) := by
    intro c' hc'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hc, h2.trans (nd_image_le _ D c)⟩)
  refine (Finset.sum_le_sum_of_subset hsub).trans
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
      (Finset.sum_le_sum fun c _ => ?_))
  unfold weight
  have hm : mult (c.image (scaleBy s)) = mult c := by
    rw [mult_eq_ncard, mult_eq_ncard, image_primPart_scaleBy hs]
  rw [hm]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ Finset.card_image_le) _

/-- `weight_star_lt` for an arbitrary new vector. -/
theorem weight_insert_lt {c E : Finset (Lat n)} (hE : E ⊆ c) (hne : E.Nonempty) (v : Lat n)
    (hlt : ∀ δ ∈ E, mult (insert v (c.erase δ)) < mult c) :
    ∑ δ ∈ E, weight (insert v (c.erase δ)) < weight c := by
  classical
  obtain ⟨ρ₁, hρ₁⟩ := hne
  obtain ⟨m, hm⟩ : ∃ m, mult c = m + 1 := ⟨mult c - 1, by have := hlt ρ₁ hρ₁; omega⟩
  have hb : ∀ ρ ∈ E, weight (insert v (c.erase ρ)) ≤ (c.card + 1) ^ m := by
    intro ρ hρ
    unfold weight
    have h1 : (insert v (c.erase ρ)).card ≤ c.card := by
      have := Finset.card_insert_le v (c.erase ρ)
      have h2 := Finset.card_erase_of_mem (hE hρ)
      have h3 : 0 < c.card := Finset.card_pos.mpr ⟨ρ, hE hρ⟩
      omega
    have h4 : mult (insert v (c.erase ρ)) ≤ m := by have := hlt ρ hρ; omega
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ h1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) h4)
  have h5 := Finset.sum_le_card_nsmul E _ _ hb
  have h6 : E.card ≤ c.card := Finset.card_le_card hE
  unfold weight at h5 ⊢
  rw [hm, pow_succ]
  have h7 : 0 < (c.card + 1) ^ m := Nat.pow_pos (Nat.succ_pos _)
  rw [smul_eq_mul] at h5
  nlinarith

/-- The effect of one round on the measure, from the description of the new generating cones
given by `inner_loop`. -/
theorem cum_loop {F F' : StackyFan n} {D D' σ E : Finset (Lat n)} {w : Lat n} (hDD' : D ⊆ D')
    (hwD' : w ∈ D') (hEσ : E ⊆ σ) (hE : E.Nonempty)
    (hcl : ∀ c' ∈ F'.cones, (c' ∈ F.cones ∧ ¬ σ ⊆ c') ∨
      ∃ c ∈ F.cones, σ ⊆ c ∧ ((∃ δ ∈ E, c' = insert w (c.erase δ)) ∨ nd D' c' < nd D c))
    (hlt : ∀ c ∈ F.cones, σ ⊆ c → ∀ δ ∈ E, mult (insert w (c.erase δ)) < mult c)
    {a₀ a : ℕ} (ha₀ : ∀ c ∈ F.cones, σ ⊆ c → nd D c ≤ a₀) (ha : a₀ ≤ a) :
    cum F' D' a ≤ cum F D a ∧
      ((∃ c ∈ F.cones, σ ⊆ c ∧ a ≤ nd D c) → cum F' D' a < cum F D a) := by
  classical
  unfold cum
  obtain ⟨G, hG⟩ : ∃ G, G = F.cones.filter (fun c => a ≤ nd D c) := ⟨_, rfl⟩
  have hmemG : ∀ c, c ∈ G ↔ c ∈ F.cones ∧ a ≤ nd D c := fun c => by rw [hG, Finset.mem_filter]
  rw [← hG]
  have hsub : F'.cones.filter (fun c => a ≤ nd D' c) ⊆ G.filter (fun c => ¬ σ ⊆ c) ∪
      (G.filter (fun c => σ ⊆ c)).biUnion (fun c => E.image fun δ => insert w (c.erase δ)) := by
    intro c' hc'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc'
    rcases hcl c' h1 with ⟨hc, hn⟩ | ⟨c, hc, hσc, ⟨δ, hδ, rfl⟩ | hnd⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(hmemG c').mpr ⟨hc, h2.trans (nd_mono hDD' _)⟩, hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
        ⟨(hmemG c).mpr ⟨hc, h2.trans (nd_insert_erase_le hDD' hwD' c δ)⟩, hσc⟩,
        Finset.mem_image_of_mem _ hδ⟩)
    · have := ha₀ c hc hσc
      omega
  obtain ⟨X, hX⟩ : ∃ X, X = G.filter (fun c => σ ⊆ c) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = G.filter (fun c => ¬ σ ⊆ c) := ⟨_, rfl⟩
  rw [← hX, ← hY] at hsub
  have hmemX : ∀ c, c ∈ X ↔ c ∈ G ∧ σ ⊆ c := fun c => by rw [hX, Finset.mem_filter]
  have h1 : ∑ c ∈ F'.cones.filter (fun c => a ≤ nd D' c), weight c ≤
      ∑ c ∈ Y ∪ X.biUnion (fun c => E.image fun δ => insert w (c.erase δ)), weight c :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ c ∈ Y ∪ X.biUnion (fun c => E.image fun δ => insert w (c.erase δ)), weight c ≤
      ∑ c ∈ Y, weight c +
        ∑ c ∈ X.biUnion (fun c => E.image fun δ => insert w (c.erase δ)), weight c := by
    have := Finset.sum_union_inter (s₁ := Y)
      (s₂ := X.biUnion fun c => E.image fun δ => insert w (c.erase δ)) (f := weight)
    omega
  have h3 : ∑ c ∈ X.biUnion (fun c => E.image fun δ => insert w (c.erase δ)), weight c ≤
      ∑ c ∈ X, ∑ x ∈ E.image (fun δ => insert w (c.erase δ)), weight x :=
    sum_biUnion_le_nat X (fun c => E.image fun δ => insert w (c.erase δ)) weight
  have hchild : ∀ c ∈ X,
      ∑ x ∈ E.image (fun δ => insert w (c.erase δ)), weight x < weight c := by
    intro c hc
    obtain ⟨hcG, hσc⟩ := (hmemX c).mp hc
    exact lt_of_le_of_lt (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
      (weight_insert_lt (hEσ.trans hσc) hE w (hlt c ((hmemG c).mp hcG).1 hσc))
  have h4 : ∑ c ∈ Y, weight c + ∑ c ∈ X, weight c = ∑ c ∈ G, weight c := by
    rw [hX, hY]
    exact Finset.sum_filter_not_add_sum_filter G (fun c => σ ⊆ c) weight
  constructor
  · have h5 : ∑ c ∈ X, ∑ x ∈ E.image (fun δ => insert w (c.erase δ)), weight x ≤
        ∑ c ∈ X, weight c := Finset.sum_le_sum fun c hc => (hchild c hc).le
    omega
  · rintro ⟨c, hc, hσc, hac⟩
    have h5 : ∑ c ∈ X, ∑ x ∈ E.image (fun δ => insert w (c.erase δ)), weight x <
        ∑ c ∈ X, weight c := Finset.sum_lt_sum_of_nonempty
      ⟨c, (hmemX c).mpr ⟨(hmemG c).mpr ⟨hc, hac⟩, hσc⟩⟩ hchild
    omega

theorem lex_of {A : ℕ} {f' f : Fin (A + 1) → ℕ} (i₀ : Fin (A + 1))
    (hle : ∀ i, i₀ ≤ i → f' i ≤ f i) (hlt : f' i₀ < f i₀) :
    Pi.Lex (· > ·) (fun {_} (x y : ℕ) => x < y) f' f := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => i₀ ≤ i ∧ f' i ≠ f i) id
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hlt.ne⟩⟩
  obtain ⟨_, hi0, hne⟩ := Finset.mem_filter.mp hi
  refine ⟨i, fun j hj => ?_, lt_of_le_of_ne (hle i hi0) hne⟩
  by_contra hne'
  have h := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.trans (le_of_lt hj), hne'⟩)
  exact absurd hj (not_lt.mpr h)

/-! ### One round of the main loop -/

/-- A ray that is not independent in `σ` has a non-zero coefficient at some lattice point of the
parallelotope of `σ`. -/
theorem exists_bad_point {σ : Finset (Lat n)} {ρ : Lat n} (hind : ¬ Independent ρ σ) :
    ∃ (x : Lat n) (a : Lat n → ℚ), (∀ u ∈ σ.image primPart, 0 ≤ a u ∧ a u < 1) ∧
      toQ x = ∑ u ∈ σ.image primPart, a u • toQ u ∧ a (primPart ρ) ≠ 0 := by
  classical
  by_contra h
  apply hind
  unfold Independent mult
  have hsub : boxPoints σ ⊆ boxPoints (σ.erase ρ) := by
    rintro x ⟨a, ha, hx⟩
    have h0 : a (primPart ρ) = 0 := by
      by_contra hne
      exact h ⟨x, a, ha, hx, hne⟩
    have hss : (σ.erase ρ).image primPart ⊆ σ.image primPart :=
      Finset.image_subset_image (Finset.erase_subset _ _)
    refine ⟨a, fun u hu => ha u (hss hu), ?_⟩
    rw [hx]
    symm
    apply Finset.sum_subset hss
    intro u hu hu'
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
    have : τ = ρ := by
      by_contra hne
      exact hu' (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hτ⟩))
    rw [this, h0, zero_smul]
  rw [Set.Subset.antisymm hsub (boxPoints_mono (Finset.erase_subset _ _))]

theorem main_step {A : ℕ} {F : StackyFan n} {D : Finset (Lat n)} (hF : F.IsStackyFan)
    (hcard : ∀ c ∈ F.cones, c.card ≤ A) {c σ : Finset (Lat n)} (hc : c ∈ F.cones) (hσ : σ ⊆ c)
    {ρ : Lat n} (hρ : ρ ∈ σ) (hρD : ρ ∈ D) (hind : ¬ Independent ρ σ) :
    ∃ P₁ : StackyFan n × Finset (Lat n), Relation.ReflTransGen StackyFan.DistStep (F, D) P₁ ∧
      P₁.1.IsStackyFan ∧ (∀ c ∈ P₁.1.cones, c.card ≤ A) ∧ ∃ a₀, a₀ ≤ A ∧
      (∀ a, a₀ ≤ a → cum P₁.1 P₁.2 a ≤ cum F D a) ∧ cum P₁.1 P₁.2 a₀ < cum F D a₀ := by
  classical
  obtain ⟨x, a, ha, hx, hρa⟩ := exists_bad_point hind
  have hcl : LI c := wf_li hF hc
  let σ₀ : Finset (Lat n) := σ.filter fun τ => a (primPart τ) ≠ 0
  have hσ₀σ : σ₀ ⊆ σ := Finset.filter_subset _ _
  have hσ₀c : σ₀ ⊆ c := hσ₀σ.trans hσ
  have hσ₀l : LI σ₀ := li_subset hcl hσ₀c
  have hρσ₀ : ρ ∈ σ₀ := Finset.mem_filter.mpr ⟨hρ, hρa⟩
  have hpos : ∀ τ ∈ σ₀, 0 < a (primPart τ) := by
    intro τ hτ
    obtain ⟨hτc, hne⟩ := Finset.mem_filter.mp hτ
    exact lt_of_le_of_ne (ha _ (Finset.mem_image_of_mem _ hτc)).1 (Ne.symm hne)
  have hx' : toQ x = ∑ u ∈ σ₀.image primPart, a u • toQ u := by
    rw [hx]
    symm
    apply Finset.sum_subset (Finset.image_subset_image hσ₀σ)
    intro u hu hu'
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
    have : a (primPart τ) = 0 := by
      by_contra hne
      exact hu' (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hτ, hne⟩))
    rw [this, zero_smul]
  obtain ⟨s, N, hs, hs1, hN, hsN⟩ := exists_scaling σ₀ (fun τ => a (primPart τ)) hpos
    fun τ hτ => li_ne_zero hσ₀l hτ
  -- only the distinguished rays are rooted
  let s' : Lat n → ℕ := fun τ => if τ ∈ D then s τ else 1
  have hs' : ∀ τ, 0 < s' τ := fun τ => by
    dsimp only [s']
    split_ifs
    exacts [hs τ, one_pos]
  have hfixR : ∀ τ, τ ∉ D → scaleBy s' τ = τ := by
    intro τ hτ
    simp [scaleBy, s', hτ]
  have hsD : ∀ τ, τ ∈ D → scaleBy s' τ = s τ • τ := by
    intro τ hτ
    simp [scaleBy, s', hτ]
  obtain ⟨T, hT⟩ : ∃ T, T = σ₀.filter (fun τ => τ ∈ D) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = σ₀.filter (fun τ => ¬ τ ∈ D) := ⟨_, rfl⟩
  have hmemT : ∀ τ, τ ∈ T → τ ∈ σ₀ ∧ τ ∈ D := fun τ h => by
    rw [hT] at h
    exact Finset.mem_filter.mp h
  have hmemR : ∀ τ, τ ∈ R → τ ∈ σ₀ ∧ τ ∉ D := fun τ h => by
    rw [hR] at h
    exact Finset.mem_filter.mp h
  have hρT : ρ ∈ T := by
    rw [hT]
    exact Finset.mem_filter.mpr ⟨hρσ₀, hρD⟩
  have hreach1 := reach_scale_dist T F D s' hF
    (fun τ hτ => mem_rays.mpr ⟨c, hc, hσ₀c (hmemT τ hτ).1⟩) (fun τ hτ => (hmemT τ hτ).2) hs'
    (fun τ hτ => by
      dsimp only [s']
      by_cases hD : τ ∈ D
      · rw [ite_eq_left hD]
        exact hs1 τ fun hm => hτ (by rw [hT]; exact Finset.mem_filter.mpr ⟨hm, hD⟩)
      · rw [ite_eq_right hD])
  have hF₀ := (scaleFan_wf hF hs').1
  have hc₀ : c.image (scaleBy s') ∈ (scaleFan F s').cones := Finset.mem_image_of_mem _ hc
  have hsq : ∀ c' : Finset (Lat n), ∀ ρ ∈ c',
      toQ (scaleBy s' ρ) = (fun ρ => (s' ρ : ℚ)) ρ • toQ ρ := fun c' ρ _ => toQ_scaleBy s' ρ
  have hspos : ∀ c' : Finset (Lat n), ∀ ρ ∈ c', 0 < (fun ρ => (s' ρ : ℚ)) ρ :=
    fun c' ρ _ => Nat.cast_pos.mpr (hs' ρ)
  have hTl : LI T := li_subset hσ₀l fun τ hτ => (hmemT τ hτ).1
  have hEU : T.image (scaleBy s') ∪ R = σ₀.image (scaleBy s') := by
    have hRi : R = R.image (scaleBy s') := by
      conv_lhs => rw [← Finset.image_id (s := R)]
      exact Finset.image_congr fun τ hτ => (hfixR τ (hmemR τ hτ).2).symm
    rw [hRi, ← Finset.image_union, hT, hR, Finset.filter_union_filter_not_eq]
  have hw : N • x = ∑ δ ∈ T.image (scaleBy s'), δ + ∑ ρ ∈ R, s ρ • ρ := by
    rw [Finset.sum_image (resc_injOn hTl (hsq T) (hspos T))]
    have h1 : ∑ τ ∈ T, scaleBy s' τ = ∑ τ ∈ T, s τ • τ :=
      Finset.sum_congr rfl fun τ hτ => hsD τ (hmemT τ hτ).2
    rw [h1, hT, hR, Finset.sum_filter_add_sum_filter_not σ₀ (fun τ => τ ∈ D) (fun τ => s τ • τ)]
    apply toQ_injective
    rw [toQ_sum, toQ_nsmul, hx',
      Finset.sum_image (resc_injOn hσ₀l (prim_q hσ₀l) (prim_pos hσ₀l)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [toQ_nsmul, toQ_primPart τ, smul_smul, smul_smul, hsN τ hτ]
  have hRD₀ : ∀ ρ' ∈ R, ρ' ∉ D.image (scaleBy s') := by
    intro ρ' hρ' hmem
    obtain ⟨hρσ, hρnD⟩ := hmemR ρ' hρ'
    obtain ⟨τ, hτD, hτ⟩ := Finset.mem_image.mp hmem
    by_cases hτσ : τ ∈ σ₀
    · have : ρ' = τ := li_parallel hσ₀l hρσ hτσ (p := 1) (q := s τ) one_ne_zero (by
        rw [one_smul, ← toQ_nsmul, ← hsD τ hτD, hτ])
      exact hρnD (this ▸ hτD)
    · have : scaleBy s' τ = τ := by rw [hsD τ hτD, hs1 τ hτσ, one_smul]
      exact hρnD (by rw [← hτ, this]; exact hτD)
  have hsubc₀ : T.image (scaleBy s') ∪ R ⊆ c.image (scaleBy s') := by
    rw [hEU]
    exact Finset.image_subset_image hσ₀c
  have hEne : (T.image (scaleBy s')).Nonempty := ⟨scaleBy s' ρ, Finset.mem_image_of_mem _ hρT⟩
  obtain ⟨F', D', hreach2, hF', hDD', hwD', hclass⟩ := inner_loop (N • x) (∑ τ ∈ R, s τ)
    (scaleFan F s') (D.image (scaleBy s')) (T.image (scaleBy s')) R s hF₀
    (Finset.image_subset_image fun τ hτ => (hmemT τ hτ).2) hEne hRD₀
    ⟨c.image (scaleBy s'), hc₀, hsubc₀⟩
    (fun τ hτ => ⟨hs τ, Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hτ⟩) hw
  have hreach := hreach1.trans hreach2
  have hmult : ∀ c₁ ∈ (scaleFan F s').cones, T.image (scaleBy s') ∪ R ⊆ c₁ →
      ∀ δ ∈ T.image (scaleBy s'), mult (insert (N • x) (c₁.erase δ)) < mult c₁ := by
    intro c₁ hc₁ hsub δ hδ
    refine insert_mult_lt (wf_li hF₀ hc₁) hsub (Finset.mem_union_left _ hδ) hN (a := a) ?_ ?_
    · rw [hEU, image_primPart_scaleBy hs']
      intro u hu
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨hpos τ hτ, (ha _ (Finset.mem_image_of_mem _ (hσ₀σ hτ))).2⟩
    · rw [hEU, image_primPart_scaleBy hs']
      exact hx'
  obtain ⟨cs, hcs, hmax⟩ := Finset.exists_max_image
    ((scaleFan F s').cones.filter fun c₁ => T.image (scaleBy s') ∪ R ⊆ c₁)
    (nd (D.image (scaleBy s'))) ⟨c.image (scaleBy s'), Finset.mem_filter.mpr ⟨hc₀, hsubc₀⟩⟩
  obtain ⟨hcsF, hcsσ⟩ := Finset.mem_filter.mp hcs
  have hcard₀ := distSteps_card hreach1 hcard
  have hloop := fun (b : ℕ) (hb : nd (D.image (scaleBy s')) cs ≤ b) =>
    cum_loop hDD' hwD' Finset.subset_union_left hEne hclass hmult
      (fun c₁ hc₁ hsub => hmax c₁ (Finset.mem_filter.mpr ⟨hc₁, hsub⟩)) hb
  exact ⟨(F', D'), hreach, hF', distSteps_card hreach hcard, nd (D.image (scaleBy s')) cs,
    (nd_le_card _ _).trans (hcard₀ cs hcsF),
    fun b hb => (hloop b hb).1.trans (cum_scale_le F D hs' b),
    lt_of_lt_of_le ((hloop _ le_rfl).2 ⟨cs, hcsF, hcsσ, le_rfl⟩) (cum_scale_le F D hs' _)⟩

/-! ### Algorithm A -/

theorem algA_aux (A : ℕ) : ∀ P : StackyFan n × Finset (Lat n), P.1.IsStackyFan →
    (∀ c ∈ P.1.cones, c.card ≤ A) →
    ∃ P' : StackyFan n × Finset (Lat n),
      Relation.ReflTransGen StackyFan.DistStep P P' ∧ P'.1.IsStackyFan ∧
      ∀ c ∈ P'.1.cones, ∀ σ ⊆ c, ∀ ρ ∈ σ, ρ ∈ P'.2 → Independent ρ σ := by
  have wf : WellFounded (Pi.Lex (· > ·) (fun {_ : Fin (A + 1)} (x y : ℕ) => x < y)) :=
    Pi.Lex.wellFounded (· > ·) (hs := fun _ => wellFounded_lt)
  intro P
  refine (InvImage.wf (fun (P : StackyFan n × Finset (Lat n)) (i : Fin (A + 1)) =>
    cum P.1 P.2 i) wf).induction (C := fun P => P.1.IsStackyFan →
    (∀ c ∈ P.1.cones, c.card ≤ A) →
    ∃ P' : StackyFan n × Finset (Lat n),
      Relation.ReflTransGen StackyFan.DistStep P P' ∧ P'.1.IsStackyFan ∧
      ∀ c ∈ P'.1.cones, ∀ σ ⊆ c, ∀ ρ ∈ σ, ρ ∈ P'.2 → Independent ρ σ) P ?_
  rintro ⟨F, D⟩ ih hF hcard
  by_cases hgood : ∀ c ∈ F.cones, ∀ σ ⊆ c, ∀ ρ ∈ σ, ρ ∈ D → Independent ρ σ
  · exact ⟨(F, D), Relation.ReflTransGen.refl, hF, hgood⟩
  · push Not at hgood
    obtain ⟨c, hc, σ, hσ, ρ, hρ, hρD, hind⟩ := hgood
    obtain ⟨P₁, hreach, hF₁, hcard₁, a₀, ha₀, hle, hlt⟩ :=
      main_step hF hcard hc hσ hρ hρD hind
    obtain ⟨P', h', hF', hg⟩ := ih P₁
      (lex_of ⟨a₀, Nat.lt_succ_of_le ha₀⟩ (fun i hi => hle i hi) hlt) hF₁ hcard₁
    exact ⟨P', hreach.trans h', hF', hg⟩

/-- Task T046. -/
theorem stackyFanAlgA : Spec.StackyFanAlgA := by
  intro n F D hF _
  exact algA_aux (F.cones.sup Finset.card) (F, D) hF
    fun c hc => Finset.le_sup (f := Finset.card) hc

end QHKernels

end
