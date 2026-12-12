module

/-
StructureSheaf/Chain.lean — the product cover without a double complex (the role of T3 of
docs/notes-ja/rationality-route-c-2026-12-10.md §2 in the proof of Proposition 4.4).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: a graded domain `B ⊆ L`, homogeneous elements `b j`, and three disjoint sets of indices
`H` (the `h_α`), `Y` (the `y_β`) and `G` (the products `h_α y_β`).  Suppose that for every
non-empty `σ ⊆ H` the multidegree-`0` Čech complex of `B[1/h_σ]` on the `y_β` is exact at every
position (lemma K).  Then the multidegree-`0` complexes of `B` on the products `h_α y_β` and on
the `h_α` are exact at the same positions (`chain_exact_iff`).

Proof: only cones with an exact third vertex and redundant elements (T1-b with `u = 1`).
* on `H ∪ G` the products are redundant (`h_α y_β` is a multiple of `h_α`): same as on `H`;
* adding `h_α` to `G ∪ V` (`V ⊆ H`) is a cone whose third vertex is the complex on `G ∪ V` of
  the family localised at `h_α`; there `G` can be replaced by `Y` (`y_β` and `h_α y_β` divide
  each other up to the unit `h_α`), and the complex on `Y ∪ V` is an iterated cone of complexes
  on `Y` of the families localised at `h_σ`, `α ∈ σ`.
-/
public import QHKernels.StructureSheaf.DegZero

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.CechRees

variable {B : Type*} [CommRing B] {𝔐 : Type*} [AddCommGroup 𝔐] [DecidableEq 𝔐]
  {S : Type*} [SetLike S B] [AddSubgroupClass S B] {ℬ : 𝔐 → S} [GradedRing ℬ]
  {L : Type*} [Field L] {ι : B →+* L} {J : Type} [LinearOrder J] [Fintype J]
  {b : J → B} {δ : J → 𝔐}

omit [Fintype J] in
/-- `h_α y_β` in `S` makes `h_α` redundant (also `y_β`, by symmetry of the hypotheses). -/
theorem degZero_insert_le_of_factor (hb : ∀ j, b j ∈ ℬ (δ j)) {α β γ : J}
    (hprod : b γ = b α * b β) (hdeg : δ γ = δ α + δ β) {T : Finset J} (hγ : γ ∈ T) :
    degZero ℬ ι b δ (insert α T) ≤ degZero ℬ ι b δ T :=
  degZero_insert_le hb (σ' := {γ}) (Finset.singleton_subset_iff.mpr hγ) (hb β)
    (by rw [Finset.prod_singleton, hprod]) (by rw [Finset.sum_singleton, hdeg])

omit [Fintype J] in
/-- `h_α` and `y_β` in `S` make `h_α y_β` redundant. -/
theorem degZero_insert_le_of_product (hb : ∀ j, b j ∈ ℬ (δ j)) {α β γ : J} (hne : α ≠ β)
    (hprod : b γ = b α * b β) (hdeg : δ γ = δ α + δ β) {T : Finset J} (hα : α ∈ T)
    (hβ : β ∈ T) : degZero ℬ ι b δ (insert γ T) ≤ degZero ℬ ι b δ T :=
  degZero_insert_le hb (σ' := {α, β}) (c := 1) (ε := 0)
    (Finset.insert_subset hα (Finset.singleton_subset_iff.mpr hβ)) SetLike.GradedOne.one_mem
    (by rw [Finset.prod_pair hne, mul_one, hprod]) (by rw [Finset.sum_pair hne, add_zero, hdeg])

section Chain

variable (hb : ∀ j, b j ∈ ℬ (δ j)) (H Y G : Finset J)
  (hHY : Disjoint H Y) (hHG : Disjoint H G)
  (hg : ∀ α ∈ H, ∀ β ∈ Y, ∃ γ ∈ G, b γ = b α * b β ∧ δ γ = δ α + δ β)
  (hG : ∀ γ ∈ G, ∃ α ∈ H, ∃ β ∈ Y, b γ = b α * b β ∧ δ γ = δ α + δ β)
  (hK : ∀ σ : Finset J, σ ⊆ H → σ.Nonempty →
    ∀ q : ℕ, AmbCechExactOn Y (fun ρ => degZero ℬ ι b δ (ρ ∪ σ)) q)

omit [Fintype J] in
include hb hHY hK in
theorem chain_Y (V : Finset J) : V ⊆ H → ∀ σ : Finset J, σ ⊆ H → σ.Nonempty →
    ∀ q : ℕ, AmbCechExactOn (Y ∪ V) (fun ρ => degZero ℬ ι b δ (ρ ∪ σ)) q := by
  induction V using Finset.induction_on with
  | empty =>
    intro _ σ hσ hne q
    rw [Finset.union_empty]
    exact hK σ hσ hne q
  | insert α V hα ih =>
    intro hV σ hσ hne q
    have hαH : α ∈ H := hV (Finset.mem_insert_self _ _)
    have hV' : V ⊆ H := fun v hv => hV (Finset.mem_insert_of_mem hv)
    have hαU : α ∉ Y ∪ V := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hHY hαH h
      · exact hα h
    rw [Finset.union_insert]
    refine ambExact_insert_of_acyclic hαU
      (fun ρ _ => degZero_mono hb
        (Finset.union_subset_union_left (Finset.subset_insert _ _)))
      (ih hV' σ hσ hne) (fun q' => ?_) q
    have h := ih hV' (insert α σ) (Finset.insert_subset hαH hσ) (Finset.insert_nonempty _ _) q'
    simpa only [Finset.insert_union, Finset.union_insert] using h

include hb hHY hg hG hK in
theorem chain_G (V : Finset J) (hV : V ⊆ H) (σ : Finset J) (hσ : σ ⊆ H) (hne : σ.Nonempty)
    (q : ℕ) : AmbCechExactOn (G ∪ V) (fun ρ => degZero ℬ ι b δ (ρ ∪ σ)) q := by
  have hmono : ∀ ρ τ : Finset J, ρ ⊆ τ →
      degZero ℬ ι b δ (ρ ∪ σ) ≤ degZero ℬ ι b δ (τ ∪ σ) := fun ρ τ h =>
    degZero_mono hb (Finset.union_subset_union_left h)
  have hmul : ∀ ρ τ : Finset J, ∀ z ∈ degZero ℬ ι b δ (ρ ∪ σ), ∀ z' ∈ degZero ℬ ι b δ (τ ∪ σ),
      z * z' ∈ degZero ℬ ι b δ (ρ ∪ τ ∪ σ) := fun ρ τ z hz z' hz' => by
    have h := degZero_mul hb hz hz'
    have e : ρ ∪ σ ∪ (τ ∪ σ) = ρ ∪ τ ∪ σ := by
      ext j
      simp only [Finset.mem_union]
      tauto
    rwa [e] at h
  have h1 : (1 : L) ∈ degZero ℬ ι b δ (∅ ∪ σ) :=
    degZero_mono hb (Finset.empty_subset _) (one_mem_degZero hb)
  obtain ⟨α₀, hα₀⟩ := hne
  have ha := ambExact_union_iff_of_redundant (U := G ∪ V)
    (A := fun ρ => degZero ℬ ι b δ (ρ ∪ σ)) hmono hmul h1 Y (fun β hβ => by
      obtain ⟨γ, hγG, hprod, hdeg⟩ := hg α₀ (hσ hα₀) β hβ
      refine ⟨γ, Finset.mem_union_left V hγG, fun ρ => ?_⟩
      have e : insert β (insert γ ρ) ∪ σ = insert γ (insert β ρ ∪ σ) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      change degZero ℬ ι b δ (insert β (insert γ ρ) ∪ σ) ≤
        degZero ℬ ι b δ (insert β ρ ∪ σ)
      rw [e]
      refine degZero_insert_le_of_product hb (fun h => ?_) hprod hdeg
        (Finset.mem_union_right _ hα₀)
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      exact Finset.disjoint_left.mp hHY (hσ hα₀) (h ▸ hβ)) q
  have hb' := ambExact_union_iff_of_redundant (U := Y ∪ V)
    (A := fun ρ => degZero ℬ ι b δ (ρ ∪ σ)) hmono hmul h1 G (fun γ hγ => by
      obtain ⟨α, hα, β, hβ, hprod, hdeg⟩ := hG γ hγ
      refine ⟨β, Finset.mem_union_left V hβ, fun ρ => ?_⟩
      have e : insert γ (insert β ρ) ∪ σ = insert β (insert γ ρ ∪ σ) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      change degZero ℬ ι b δ (insert γ (insert β ρ) ∪ σ) ≤
        degZero ℬ ι b δ (insert γ ρ ∪ σ)
      rw [e]
      exact degZero_insert_le_of_factor hb (α := β) (β := α) (by rw [hprod, mul_comm])
        (by rw [hdeg, add_comm])
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) q
  have e : G ∪ V ∪ Y = Y ∪ V ∪ G := by
    ext j
    simp only [Finset.mem_union]
    tauto
  rw [← ha, e, hb']
  exact chain_Y hb H Y hHY hK V hV σ hσ ⟨α₀, hα₀⟩ q

include hb hHY hHG hg hG hK in
theorem chain_GV (V : Finset J) (p : ℕ) : V ⊆ H →
    (AmbCechExactOn (G ∪ V) (degZero ℬ ι b δ) p ↔ AmbCechExactOn G (degZero ℬ ι b δ) p) := by
  induction V using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.union_empty]
  | insert α V hα ih =>
    intro hV
    have hαH : α ∈ H := hV (Finset.mem_insert_self _ _)
    have hV' : V ⊆ H := fun v hv => hV (Finset.mem_insert_of_mem hv)
    have hαU : α ∉ G ∪ V := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hHG hαH h
      · exact hα h
    rw [Finset.union_insert]
    refine (ambExact_insert_iff_of_acyclic hαU
      (fun ρ _ => degZero_mono hb (Finset.subset_insert _ _)) (fun q => ?_) p).trans (ih hV')
    have h := chain_G hb H Y G hHY hg hG hK V hV' {α} (Finset.singleton_subset_iff.mpr hαH)
      (Finset.singleton_nonempty α) q
    simpa only [Finset.union_singleton] using h

include hb hHY hHG hg hG hK in
/-- The product cover: the multidegree-`0` complexes on the products `h_α y_β` and on the `h_α`
are exact at the same positions. -/
theorem chain_exact_iff (p : ℕ) :
    AmbCechExactOn G (degZero ℬ ι b δ) p ↔ AmbCechExactOn H (degZero ℬ ι b δ) p := by
  rw [← chain_GV hb H Y G hHY hHG hg hG hK H p subset_rfl, Finset.union_comm]
  refine ambExact_union_iff_of_redundant (fun σ τ h => degZero_mono hb h)
    (fun σ τ z hz z' hz' => degZero_mul hb hz hz') (one_mem_degZero hb) G (fun γ hγ => ?_) p
  obtain ⟨α, hα, β, hβ, hprod, hdeg⟩ := hG γ hγ
  refine ⟨α, hα, fun ρ => ?_⟩
  rw [Finset.insert_comm]
  exact degZero_insert_le_of_factor hb hprod hdeg (Finset.mem_insert_self _ _)

end Chain

end QHKernels.RationalO

end
