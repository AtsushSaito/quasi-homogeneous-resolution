module

/-
TopForms/StepFine/KOverGen.lean — generic lemmas on the Čech complex of localised modules over a
base `σ₀` (`LocExactOver` of TopForms/StepRoot/StepChainOver.lean), used for `stepKOver`
(KOverMain.lean; Proposition 5.5 of docs/notes-ja/rationality-route-c-2026-12-10.md, hypothesis
`hK` of the product cover).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `locExactOver_of_unit`: if all indices of `σ₀` are below those of `U` and the restriction maps
  `M[1/x_ρ] → M[1/x_{ρ ∪ σ₀}]` (`ρ ⊆ U`) are injective and map `G ρ` onto `G (ρ ∪ σ₀)`, then
  exactness of the complex on `U` at every position gives exactness of the complex on `U ∪ σ₀`
  over `σ₀` at every position (the differentials differ by the sign `(-1)^{σ₀.card}`:
  `locCechD_union_of_unit`).
* `res_union_injective_of_unit`, `res_union_mem_piece`, `exists_res_union_eq_of_unit`: these
  hypotheses for the pieces `locCechPieceG` when `x_{σ₀}` is a unit with homogeneous inverse.
* `locExactOver_of_semiLoc`: exactness over a base transfers along semilinear termwise maps
  `semiLoc` that are injective and onto the subgroups for the `τ` with `σ₀ ⊆ τ ⊆ V`.
* `semiLoc_mem_pieceG_map`, `semiLoc_injective_of_ker`, `exists_semiLoc_eq_of_lift`: these
  hypotheses for the pieces `locCechPieceG`, for a map `φ` whose kernel is `x_{σ₀}`-power torsion
  and which is onto the pieces up to powers of `x_{σ₀}`.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.TopForms.StepRoot.StepChainOver
public import QHKernels.TopForms.StepRoot.StepKTransfer

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u u' v v' w w'

section Unit

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M]

/-- If `x_{σ₀}` is a unit, `M[1/x_ρ] → M[1/x_{ρ ∪ σ₀}]` is injective. -/
theorem res_union_injective_of_unit {ρ σ₀ : Finset J} (hd : Disjoint ρ σ₀) {v : R}
    (hv : (∏ i ∈ σ₀, x i) * v = 1) :
    Function.Injective (locCechRes x M ρ (ρ ∪ σ₀)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk ρ z
  have h1 : lmk x M (ρ ∪ σ₀) m = 0 := by
    rw [← locCechRes_mk x M Finset.subset_union_left, ← hm, map_smul, hz, smul_zero]
  obtain ⟨s, hs⟩ := lmk_eq_zero h1
  have h2 : (∏ i ∈ ρ, x i) ^ s • m = 0 := by
    have e : (∏ i ∈ ρ, x i) ^ s = v ^ s * (∏ i ∈ ρ ∪ σ₀, x i) ^ s := by
      rw [Finset.prod_union hd, mul_pow, mul_left_comm, ← mul_pow, mul_comm v, hv, one_pow,
        mul_one]
    rw [e, mul_smul, hs, smul_zero]
  refine smul_pow_inj (Finset.Subset.refl ρ) t ?_
  rw [hm, smul_zero, lmk_eq_zero_of_smul s h2]

variable {𝔐 : Type w} [AddCommGroup 𝔐] {𝒢 : 𝔐 → AddSubgroup M} {e : J → 𝔐}

omit [LinearOrder J] in
theorem pow_smul_mem_of_smul_mem {u : R} {E : 𝔐}
    (hu : ∀ n m, m ∈ 𝒢 n → u • m ∈ 𝒢 (E + n)) (t : ℕ) {n : 𝔐} {m : M} (hm : m ∈ 𝒢 n) :
    u ^ t • m ∈ 𝒢 (t • E + n) := by
  induction t with
  | zero => rw [pow_zero, one_smul, zero_smul, zero_add]; exact hm
  | succ t ih =>
    rw [pow_succ', mul_smul, succ_nsmul', add_assoc]
    exact hu _ _ ih

/-- `M[1/x_ρ] → M[1/x_{ρ ∪ σ₀}]` preserves the pieces. -/
theorem res_union_mem_piece {ρ σ₀ : Finset J} (hd : Disjoint ρ σ₀)
    (hu : ∀ n m, m ∈ 𝒢 n → (∏ i ∈ σ₀, x i) • m ∈ 𝒢 (∑ i ∈ σ₀, e i + n)) {n : 𝔐}
    {z : LocCechObj x M ρ} (hz : z ∈ locCechPieceG x M 𝒢 e n ρ) :
    locCechRes x M ρ (ρ ∪ σ₀) z ∈ locCechPieceG x M 𝒢 e n (ρ ∪ σ₀) := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => locCechRes x M ρ (ρ ∪ σ₀) z ∈ locCechPieceG x M 𝒢 e n (ρ ∪ σ₀))
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine AddSubgroup.subset_closure ⟨t, (∏ i ∈ σ₀, x i) ^ t • m, ?_, ?_⟩
    · have := pow_smul_mem_of_smul_mem hu t hm
      rwa [show t • ∑ i ∈ σ₀, e i + (n + t • ∑ i ∈ ρ, e i) = n + t • ∑ i ∈ ρ ∪ σ₀, e i by
        rw [Finset.sum_union hd]; module] at this
    · have e1 : (∏ i ∈ ρ ∪ σ₀, x i) ^ t = (∏ i ∈ σ₀, x i) ^ t * (∏ i ∈ ρ, x i) ^ t := by
        rw [Finset.prod_union hd, mul_pow, mul_comm]
      rw [e1, mul_smul, ← map_smul, hz, locCechRes_mk x M Finset.subset_union_left, map_smul]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]; exact neg_mem ha

/-- If `x_{σ₀}` is a unit with inverse of the opposite degree, every element of a piece of
`M[1/x_{ρ ∪ σ₀}]` is the restriction of an element of the same piece of `M[1/x_ρ]`. -/
theorem exists_res_union_eq_of_unit {ρ σ₀ : Finset J} (hd : Disjoint ρ σ₀) {v : R}
    (hv : (∏ i ∈ σ₀, x i) * v = 1)
    (hvm : ∀ n m, m ∈ 𝒢 n → v • m ∈ 𝒢 (-∑ i ∈ σ₀, e i + n)) {n : 𝔐}
    {w : LocCechObj x M (ρ ∪ σ₀)} (hw : w ∈ locCechPieceG x M 𝒢 e n (ρ ∪ σ₀)) :
    ∃ z ∈ locCechPieceG x M 𝒢 e n ρ, locCechRes x M ρ (ρ ∪ σ₀) z = w := by
  refine AddSubgroup.closure_induction
    (p := fun w _ => ∃ z ∈ locCechPieceG x M 𝒢 e n ρ, locCechRes x M ρ (ρ ∪ σ₀) z = w)
    ?_ ?_ ?_ ?_ hw
  · rintro w ⟨t, m, hm, hw⟩
    obtain ⟨z, hz⟩ := exists_pow_smul_eq ρ t (lmk x M ρ (v ^ t • m))
    refine ⟨z, AddSubgroup.subset_closure ⟨t, v ^ t • m, ?_, hz⟩, ?_⟩
    · have := pow_smul_mem_of_smul_mem hvm t hm
      rwa [show t • (-∑ i ∈ σ₀, e i) + (n + t • ∑ i ∈ ρ ∪ σ₀, e i) = n + t • ∑ i ∈ ρ, e i by
        rw [Finset.sum_union hd]; module] at this
    · refine smul_pow_inj (Finset.Subset.refl (ρ ∪ σ₀)) t ?_
      have e1 : (∏ i ∈ ρ ∪ σ₀, x i) ^ t = (∏ i ∈ σ₀, x i) ^ t * (∏ i ∈ ρ, x i) ^ t := by
        rw [Finset.prod_union hd, mul_pow, mul_comm]
      rw [hw, e1, mul_smul, ← map_smul, hz, locCechRes_mk x M Finset.subset_union_left,
        ← map_smul, smul_smul, ← mul_pow, hv, one_pow, one_smul]
  · exact ⟨0, zero_mem _, map_zero _⟩
  · rintro a b _ _ ⟨z₁, h₁, e₁⟩ ⟨z₂, h₂, e₂⟩
    exact ⟨z₁ + z₂, add_mem h₁ h₂, by rw [map_add, e₁, e₂]⟩
  · rintro a _ ⟨z, h, e₁⟩
    exact ⟨-z, neg_mem h, by rw [map_neg, e₁]⟩

omit [CommRing R] in
theorem locCechSign_union_of_lt {σ₀ τ : Finset J} {i : J} (hlt : ∀ j ∈ σ₀, j < i)
    (hd : Disjoint τ σ₀) :
    locCechSign i (τ ∪ σ₀) = (-1) ^ σ₀.card * locCechSign i τ := by
  unfold locCechSign
  have h1 : (τ ∪ σ₀).filter (· < i) = τ.filter (· < i) ∪ σ₀ := by
    rw [Finset.filter_union, Finset.filter_true_of_mem hlt]
  rw [h1, Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hd), pow_add, mul_comm]

/-- The differential on `τ ∪ σ₀` of a cochain supported on the supersets of `σ₀`, all indices of
`σ₀` being below those of `U ⊇ τ`. -/
theorem locCechD_union_of_unit {σ₀ U : Finset J} (hlt : ∀ i ∈ σ₀, ∀ j ∈ U, i < j)
    {b c : LocCechCochain x M}
    (hbc : ∀ ρ, ρ ⊆ U →
      c (ρ ∪ σ₀) = ((-1 : ℤ) ^ σ₀.card) • locCechRes x M ρ (ρ ∪ σ₀) (b ρ))
    (hc : ∀ σ, ¬ σ₀ ⊆ σ → c σ = 0) {τ : Finset J} (hτ : τ ⊆ U) :
    locCechD x M c (τ ∪ σ₀) = locCechRes x M τ (τ ∪ σ₀) (locCechD x M b τ) := by
  classical
  have hd : Disjoint τ σ₀ :=
    Finset.disjoint_left.mpr fun j hj hj' => lt_irrefl j (hlt j hj' j (hτ hj))
  rw [locCechD_apply, locCechD_apply, Finset.sum_union hd, map_sum]
  have h0 : ∑ i ∈ σ₀, locCechSign i (τ ∪ σ₀) •
      locCechRes x M ((τ ∪ σ₀).erase i) (τ ∪ σ₀) (c ((τ ∪ σ₀).erase i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hc _ fun h => Finset.notMem_erase i _ (h hi), map_zero, zsmul_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ∉ σ₀ := fun h => Finset.disjoint_left.mp hd hi h
  have he : (τ ∪ σ₀).erase i = τ.erase i ∪ σ₀ := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hi']
  have e1 : locCechRes x M (τ.erase i ∪ σ₀) (τ ∪ σ₀) (c (τ.erase i ∪ σ₀)) =
      ((-1 : ℤ) ^ σ₀.card) •
        locCechRes x M τ (τ ∪ σ₀) (locCechRes x M (τ.erase i) τ (b (τ.erase i))) := by
    rw [hbc _ ((Finset.erase_subset i τ).trans hτ), map_zsmul,
      locCechRes_comp_apply x M Finset.subset_union_left
        (Finset.union_subset_union_left (Finset.erase_subset i τ)),
      locCechRes_comp_apply x M (Finset.erase_subset i τ) Finset.subset_union_left]
  rw [he, e1, locCechSign_union_of_lt (fun j hj => hlt j hj i (hτ hi)) hd, smul_smul, map_zsmul,
    mul_right_comm, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- Exactness over a unit base; see the file header. -/
theorem locExactOver_of_unit {σ₀ U : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
    (hlt : ∀ i ∈ σ₀, ∀ j ∈ U, i < j)
    (hres : ∀ ρ, ρ ⊆ U → ∀ z ∈ G ρ, locCechRes x M ρ (ρ ∪ σ₀) z ∈ G (ρ ∪ σ₀))
    (hinj : ∀ ρ, ρ ⊆ U → Function.Injective (locCechRes x M ρ (ρ ∪ σ₀)))
    (hsurj : ∀ ρ, ρ ⊆ U → ∀ w ∈ G (ρ ∪ σ₀), ∃ z ∈ G ρ, locCechRes x M ρ (ρ ∪ σ₀) z = w)
    (hex : ∀ p, LocExactOn x M U G p) (q : ℕ) :
    LocExactOver x M σ₀ (U ∪ σ₀) G q := by
  classical
  intro c hc hsupp hcoc
  have hdisj : ∀ ρ : Finset J, ρ ⊆ U → Disjoint ρ σ₀ := fun ρ hρ =>
    Finset.disjoint_left.mpr fun j hj hj' => lt_irrefl j (hlt j hj' j (hρ hj))
  have hcsub : ∀ σ : Finset J, ¬ σ₀ ⊆ σ → c σ = 0 := fun σ h => hsupp σ fun h' => h h'.1
  by_cases hq : q < σ₀.card
  · refine ⟨0, fun σ => zero_mem _, fun σ _ => rfl, fun τ _ => ?_⟩
    rw [map_zero, Pi.zero_apply]
    exact (hsupp τ fun h' => by have := Finset.card_le_card h'.1; omega).symm
  obtain ⟨p, rfl⟩ : ∃ p, q = p + σ₀.card := ⟨q - σ₀.card, by omega⟩
  choose z hzG hze using fun (ρ : Finset J) (hρ : ρ ⊆ U) => hsurj ρ hρ _ (hc (ρ ∪ σ₀))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ε = (-1) ^ σ₀.card := ⟨_, rfl⟩
  have hεε : ε * ε = 1 := by rw [hε, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  let c1 : LocCechCochain x M := fun ρ => if h : ρ ⊆ U then z ρ h else 0
  have hc1 : ∀ (ρ : Finset J) (h : ρ ⊆ U), c1 ρ = z ρ h := fun ρ h => dite_eq_left h
  have hc10 : ∀ ρ : Finset J, ¬ ρ ⊆ U → c1 ρ = 0 := fun ρ h => dite_eq_right h
  have h1 : ∀ ρ, c1 ρ ∈ G ρ := fun ρ => by
    by_cases h : ρ ⊆ U
    · rw [hc1 ρ h]; exact hzG ρ h
    · rw [hc10 ρ h]; exact zero_mem _
  have h2 : ∀ ρ : Finset J, ¬ (ρ ⊆ U ∧ ρ.card = p) → c1 ρ = 0 := fun ρ hρ => by
    by_cases h : ρ ⊆ U
    · rw [hc1 ρ h]
      apply hinj ρ h
      rw [hze, map_zero]
      exact hsupp _ fun h' => hρ ⟨h, by
        have := Finset.card_union_of_disjoint (hdisj ρ h); omega⟩
    · exact hc10 ρ h
  have h3 : ∀ τ : Finset J, τ ⊆ U → locCechD x M c1 τ = 0 := fun τ hτ => by
    apply hinj τ hτ
    rw [map_zero]
    have key := locCechD_union_of_unit hlt (b := ε • c1) (c := c) (fun ρ hρ => by
      rw [← hε, Pi.smul_apply, map_zsmul, smul_smul, hεε, one_smul, hc1 ρ hρ, hze]) hcsub hτ
    rw [map_zsmul, Pi.smul_apply, map_zsmul, hcoc _ (Finset.union_subset_union_left hτ)] at key
    have h4 : ε • (ε • locCechRes x M τ (τ ∪ σ₀) (locCechD x M c1 τ)) = 0 := by
      rw [← key, zsmul_zero]
    rwa [smul_smul, hεε, one_smul] at h4
  obtain ⟨b1, hb1, hb1s, hb1d⟩ := hex p c1 h1 h2 h3
  let b : LocCechCochain x M := fun τ' =>
    if σ₀ ⊆ τ' ∧ τ' ⊆ U ∪ σ₀ then ε • locCechRes x M (τ' \ σ₀) τ' (b1 (τ' \ σ₀)) else 0
  have hb_eq : ∀ ρ : Finset J, ρ ⊆ U →
      b (ρ ∪ σ₀) = ε • locCechRes x M ρ (ρ ∪ σ₀) (b1 ρ) := fun ρ hρ => by
    change (if σ₀ ⊆ ρ ∪ σ₀ ∧ ρ ∪ σ₀ ⊆ U ∪ σ₀ then
      ε • locCechRes x M ((ρ ∪ σ₀) \ σ₀) (ρ ∪ σ₀) (b1 ((ρ ∪ σ₀) \ σ₀)) else 0) = _
    rw [ite_eq_left ⟨Finset.subset_union_right, Finset.union_subset_union_left hρ⟩,
      Finset.union_sdiff_cancel_right (hdisj ρ hρ)]
  have hb0 : ∀ τ' : Finset J, ¬ (σ₀ ⊆ τ' ∧ τ' ⊆ U ∪ σ₀) → b τ' = 0 := fun τ' h => ite_eq_right h
  have hdec : ∀ τ' : Finset J, σ₀ ⊆ τ' ∧ τ' ⊆ U ∪ σ₀ → ∃ ρ, ρ ⊆ U ∧ τ' = ρ ∪ σ₀ :=
    fun τ' h => ⟨τ' \ σ₀, fun j hj => by
      have h5 := Finset.mem_sdiff.mp hj
      exact (Finset.mem_union.mp (h.2 h5.1)).resolve_right h5.2,
      (Finset.sdiff_union_of_subset h.1).symm⟩
  have hbsub : ∀ σ : Finset J, ¬ σ₀ ⊆ σ → b σ = 0 := fun σ h => hb0 σ fun h' => h h'.1
  refine ⟨b, fun τ' => ?_, fun τ' hn => ?_, fun τ hτ => ?_⟩
  · by_cases h : σ₀ ⊆ τ' ∧ τ' ⊆ U ∪ σ₀
    · obtain ⟨ρ, hρ, rfl⟩ := hdec τ' h
      rw [hb_eq ρ hρ]
      exact zsmul_mem (hres ρ hρ _ (hb1 ρ)) _
    · rw [hb0 τ' h]; exact zero_mem _
  · by_cases h : σ₀ ⊆ τ' ∧ τ' ⊆ U ∪ σ₀
    · obtain ⟨ρ, hρ, rfl⟩ := hdec τ' h
      rw [hb_eq ρ hρ, hb1s ρ fun h' => hn ⟨h.1, h.2, by
        have := Finset.card_union_of_disjoint (hdisj ρ hρ); omega⟩, map_zero, zsmul_zero]
    · exact hb0 τ' h
  · by_cases h : σ₀ ⊆ τ
    · obtain ⟨ρ, hρ, rfl⟩ := hdec τ ⟨h, hτ⟩
      rw [locCechD_union_of_unit hlt (b := b1) (c := b) (fun ρ' hρ' => by
        rw [← hε]; exact hb_eq ρ' hρ') hbsub hρ, hb1d ρ hρ, hc1 ρ hρ, hze]
    · rw [locCechD_eq_zero_of_not_subset hbsub h, hcsub τ h]

end Unit

section Transfer

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] (g : R →+* R')
  {J : Type} [LinearOrder J] {x : J → R} {x' : J → R'} (hx : ∀ j, g (x j) = x' j)
  {M : Type v} [AddCommGroup M] [Module R M] {M' : Type v'} [AddCommGroup M'] [Module R' M']
  (φ : M →+ M') (hφ : ∀ (r : R) (m : M), φ (r • m) = g r • φ m)

/-- Transfer of exactness over a base along `semiLoc`; see the file header. -/
theorem locExactOver_of_semiLoc {σ₀ V : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
    {G' : ∀ σ : Finset J, AddSubgroup (LocCechObj x' M' σ)}
    (hinto : ∀ τ, ∀ z ∈ G τ, semiLoc g hx φ hφ τ z ∈ G' τ)
    (hinj : ∀ τ, σ₀ ⊆ τ → τ ⊆ V → Function.Injective (semiLoc g hx φ hφ τ))
    (hsurj : ∀ τ, σ₀ ⊆ τ → τ ⊆ V → ∀ z' ∈ G' τ, ∃ z ∈ G τ, semiLoc g hx φ hφ τ z = z')
    {p : ℕ} (hex : LocExactOver x' M' σ₀ V G' p) : LocExactOver x M σ₀ V G p := by
  classical
  intro c hc hsupp hcoc
  obtain ⟨b', hb', hbs', hbd'⟩ := hex (fun σ => semiLoc g hx φ hφ σ (c σ))
    (fun σ => hinto σ _ (hc σ))
    (fun σ h => by rw [hsupp σ h, map_zero])
    (fun τ hτ => by rw [semiLoc_d, hcoc τ hτ, map_zero])
  choose z hzG hze using fun (τ : Finset J) (h : σ₀ ⊆ τ ∧ τ ⊆ V) =>
    hsurj τ h.1 h.2 _ (hb' τ)
  let b : LocCechCochain x M := fun τ => if h : σ₀ ⊆ τ ∧ τ ⊆ V then z τ h else 0
  have hbz : ∀ (τ : Finset J) (h : σ₀ ⊆ τ ∧ τ ⊆ V), b τ = z τ h := fun τ h => dite_eq_left h
  have hb0 : ∀ τ : Finset J, ¬ (σ₀ ⊆ τ ∧ τ ⊆ V) → b τ = 0 := fun τ h => dite_eq_right h
  have hbb' : ∀ τ, semiLoc g hx φ hφ τ (b τ) = b' τ := by
    intro τ
    by_cases h : σ₀ ⊆ τ ∧ τ ⊆ V
    · rw [hbz τ h, hze]
    · rw [hb0 τ h, map_zero, hbs' τ fun h' => h ⟨h'.1, h'.2.1⟩]
  refine ⟨b, fun τ => ?_, fun τ hn => ?_, fun τ hτ => ?_⟩
  · by_cases h : σ₀ ⊆ τ ∧ τ ⊆ V
    · rw [hbz τ h]; exact hzG τ h
    · rw [hb0 τ h]; exact zero_mem _
  · by_cases h : σ₀ ⊆ τ ∧ τ ⊆ V
    · apply hinj τ h.1 h.2
      rw [hbb', map_zero]
      exact hbs' τ hn
    · exact hb0 τ h
  · by_cases h : σ₀ ⊆ τ
    · apply hinj τ h hτ
      have e : (fun σ => semiLoc g hx φ hφ σ (b σ)) = b' := funext hbb'
      rw [← semiLoc_d, e]
      exact hbd' τ hτ
    · rw [locCechD_eq_zero_of_not_subset (fun σ h' => hb0 σ fun h'' => h' h''.1) h,
        hsupp τ fun h' => h h'.1]

variable {𝔐 : Type w} [AddCommGroup 𝔐] {𝔐' : Type w'} [AddCommGroup 𝔐'] (f : 𝔐 →+ 𝔐')
  {𝒢 : 𝔐 → AddSubgroup M} {𝒢' : 𝔐' → AddSubgroup M'} {e : J → 𝔐}

/-- `semiLoc` maps the pieces into the pieces, along a map `f` of the degrees. -/
theorem semiLoc_mem_pieceG_map (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' (f n)) {n : 𝔐} {σ : Finset J}
    {z : LocCechObj x M σ} (hz : z ∈ locCechPieceG x M 𝒢 e n σ) :
    semiLoc g hx φ hφ σ z ∈ locCechPieceG x' M' 𝒢' (fun j => f (e j)) (f n) σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => semiLoc g hx φ hφ σ z ∈
      locCechPieceG x' M' 𝒢' (fun j => f (e j)) (f n) σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine AddSubgroup.subset_closure ⟨t, φ m, ?_, ?_⟩
    · have := h𝒢 _ _ hm
      rwa [map_add, map_nsmul, map_sum] at this
    · rw [← semiLoc_prod_pow_smul g hx φ hφ, hz, semiLoc_mk]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]; exact neg_mem ha

include hx hφ in
/-- If the kernel of `φ` is `x_{σ₀}`-power torsion, `semiLoc` is injective on `M[1/x_τ]`,
`σ₀ ⊆ τ`. -/
theorem semiLoc_injective_of_ker {σ₀ τ : Finset J} (hsub : σ₀ ⊆ τ)
    (hker : ∀ m : M, φ m = 0 → ∃ N : ℕ, (∏ i ∈ σ₀, x i) ^ N • m = 0) :
    Function.Injective (semiLoc g hx φ hφ τ) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero_of_semiLoc g hx φ hφ hker hz
  exact smul_pow_inj hsub N (by rw [hN, smul_zero])

/-- If `φ` is onto the pieces up to powers of `x_{σ₀}`, `semiLoc` is onto the pieces of
`M'[1/x'_τ]`, `σ₀ ⊆ τ`. -/
theorem exists_semiLoc_eq_of_lift {σ₀ τ : Finset J} (hsub : σ₀ ⊆ τ)
    (hprod : ∀ (N : ℕ) (n : 𝔐) (m : M), m ∈ 𝒢 n →
      (∏ i ∈ τ \ σ₀, x i) ^ N • m ∈ 𝒢 (N • ∑ i ∈ τ \ σ₀, e i + n))
    (hlift : ∀ n, ∀ m' ∈ 𝒢' (f n), ∃ (N : ℕ) (m : M),
      m ∈ 𝒢 (n + N • ∑ i ∈ σ₀, e i) ∧ φ m = g (∏ i ∈ σ₀, x i) ^ N • m')
    {n : 𝔐} {z' : LocCechObj x' M' τ}
    (hz' : z' ∈ locCechPieceG x' M' 𝒢' (fun j => f (e j)) (f n) τ) :
    ∃ z ∈ locCechPieceG x M 𝒢 e n τ, semiLoc g hx φ hφ τ z = z' := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun z' _ => ∃ z ∈ locCechPieceG x M 𝒢 e n τ, semiLoc g hx φ hφ τ z = z')
    ?_ ?_ ?_ ?_ hz'
  · rintro z' ⟨t, m', hm', hz'⟩
    have hm'' : m' ∈ 𝒢' (f (n + t • ∑ i ∈ τ, e i)) := by
      rwa [map_add, map_nsmul, map_sum]
    obtain ⟨N, m, hm, e1⟩ := hlift _ m' hm''
    obtain ⟨z, hz⟩ := exists_pow_smul_eq τ (t + N) (lmk x M τ ((∏ i ∈ τ \ σ₀, x i) ^ N • m))
    refine ⟨z, AddSubgroup.subset_closure ⟨t + N, _, ?_, hz⟩, ?_⟩
    · have := hprod N _ m hm
      rwa [show N • ∑ i ∈ τ \ σ₀, e i + (n + t • ∑ i ∈ τ, e i + N • ∑ i ∈ σ₀, e i) =
          n + (t + N) • ∑ i ∈ τ, e i by
        rw [← Finset.sum_sdiff hsub]; module] at this
    · refine smul_pow_inj (Finset.Subset.refl τ) (t + N) ?_
      rw [← semiLoc_prod_pow_smul g hx φ hφ, hz, semiLoc_mk, hφ, e1, smul_smul, map_pow,
        ← mul_pow, ← map_mul, Finset.prod_sdiff hsub, map_prod_eq g hx, map_smul, ← hz',
        smul_smul, ← pow_add, add_comm N t]
  · exact ⟨0, zero_mem _, map_zero _⟩
  · rintro a b _ _ ⟨z₁, h₁, e₁⟩ ⟨z₂, h₂, e₂⟩
    exact ⟨z₁ + z₂, add_mem h₁ h₂, by rw [map_add, e₁, e₂]⟩
  · rintro a _ ⟨z, h, e₁⟩
    exact ⟨-z, neg_mem h, by rw [map_neg, e₁]⟩

end Transfer

end QHKernels.RationalOmega5

end
