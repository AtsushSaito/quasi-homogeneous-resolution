module

/-
TopForms/StepRoot/StepChain.lean — the product cover for localised modules (the module-level
analogue of StructureSheaf/Chain.lean; the role of T3 of
docs/notes-ja/rationality-route-c-2026-12-10.md §2 in the proof of Proposition 5.5).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: `PieceCompat 𝒜' 𝒢 x e`, a finite index type, a degree `n`, and three sets of indices
`H` (the `h_α`), `Y` (the `y_β`) and `G` (the products `h_α y_β`), `H` disjoint from `Y` and
from `G`.  Suppose that for every non-empty `σ ⊆ H` the degree-`n` complex on `Y ∪ σ` over the
base `σ` (the complex of `M[1/h_σ]` on the `y_β`) is exact at every position (lemma K-ω).  Then
the degree-`n` complexes of `M` on the products `h_α y_β` and on the `h_α` are exact at the same
positions (`chain_exact_iff`).  Torsion is allowed; no ambient group.

Proof: as in StructureSheaf/Chain.lean, with StepChainOver.lean (cones) and StepChainCob.lean
(redundant elements over a base).
-/
public import QHKernels.TopForms.StepRoot.StepChainCob

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] [Fintype J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M]
  {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M} {e : J → ℤ}

section Chain

variable (hC : PieceCompat 𝒜' 𝒢 x e) (H Y G : Finset J) (n : ℤ)
  (hHY : Disjoint H Y) (hHG : Disjoint H G)
  (hg : ∀ α ∈ H, ∀ β ∈ Y, ∃ γ ∈ G, x γ = x α * x β ∧ e γ = e α + e β)
  (hG : ∀ γ ∈ G, ∃ α ∈ H, ∃ β ∈ Y, x γ = x α * x β ∧ e γ = e α + e β)
  (hK : ∀ σ : Finset J, σ ⊆ H → σ.Nonempty →
    ∀ q : ℕ, LocExactOver x M σ (Y ∪ σ) (locCechPiece x M 𝒢 e n) q)

omit [Fintype J] in
include hC hHY hK in
theorem chain_Y (V : Finset J) : V ⊆ H → ∀ σ : Finset J, σ ⊆ H → σ.Nonempty → Disjoint V σ →
    ∀ q : ℕ, LocExactOver x M σ (Y ∪ V ∪ σ) (locCechPiece x M 𝒢 e n) q := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    intro _ σ hσ hne _ q
    rw [Finset.union_empty]
    exact hK σ hσ hne q
  | insert α V hα ih =>
    intro hV σ hσ hne hdis q
    have hαH : α ∈ H := hV (Finset.mem_insert_self _ _)
    have hV' : V ⊆ H := fun v hv => hV (Finset.mem_insert_of_mem hv)
    have hασ : α ∉ σ := Finset.disjoint_left.mp hdis (Finset.mem_insert_self α V)
    have hdis' : Disjoint V σ := hdis.mono_left (Finset.subset_insert α V)
    have hαU : α ∉ Y ∪ V ∪ σ := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hHY hαH h
        · exact hα h
      · exact hασ h
    have e1 : Y ∪ insert α V ∪ σ = insert α (Y ∪ V ∪ σ) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have e2 : Y ∪ V ∪ insert α σ = insert α (Y ∪ V ∪ σ) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e1]
    refine locExactOver_insert hαU (fun _ _ h _ hz => res_mem_piece hC h hz)
      (ih hV' σ hσ hne hdis' q) ?_
    have h := ih hV' (insert α σ) (Finset.insert_subset hαH hσ) (Finset.insert_nonempty _ _)
      (Finset.disjoint_insert_right.mpr ⟨hα, hdis'⟩) q
    rwa [e2] at h

include hC hHY hHG hg hG hK in
theorem chain_G (V : Finset J) (hV : V ⊆ H) (σ : Finset J) (hσ : σ ⊆ H) (hne : σ.Nonempty)
    (hdis : Disjoint V σ) (q : ℕ) :
    LocExactOver x M σ (G ∪ V ∪ σ) (locCechPiece x M 𝒢 e n) q := by
  classical
  obtain ⟨α₀, hα₀⟩ := hne
  have ha := locExactOver_piece_union_iff (M := M) hC σ (G ∪ V ∪ σ) Y (fun β hβ => by
    obtain ⟨γ, hγG, hprod, hdeg⟩ := hg α₀ (hσ hα₀) β hβ
    refine ⟨{γ}, α₀, 1, 1, fun i => if i = γ then 1 else 0, ?_, ?_, ?_, fun i => ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ hγG))
    · intro i hi hiσ
      rw [Finset.mem_singleton] at hi
      exact Finset.disjoint_left.mp hHG (hσ hiσ) (hi ▸ hγG)
    · exact Finset.mem_insert_of_mem hα₀
    · dsimp only
      split_ifs with h
      · subst h
        exact mem_of_deg_eq hC.one_mem (by rw [hdeg]; push_cast; ring)
      · exact zero_mem _
    · simp only [Finset.sum_singleton, ↓reduceIte, one_mul, pow_one]
      rw [hprod, mul_comm]) n q
  have hb := locExactOver_piece_union_iff (M := M) hC σ (Y ∪ V ∪ σ) G (fun γ hγ => by
    obtain ⟨α, hα, β, hβ, hprod, hdeg⟩ := hG γ hγ
    refine ⟨{β}, γ, 1, 0, fun i => if i = β then x α else 0, ?_, ?_, ?_, fun i => ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ hβ))
    · intro i hi hiσ
      rw [Finset.mem_singleton] at hi
      exact Finset.disjoint_left.mp hHY (hσ hiσ) (hi ▸ hβ)
    · exact Finset.mem_insert_self _ _
    · dsimp only
      split_ifs with h
      · subst h
        exact mem_of_deg_eq (hC.x_mem α) (by rw [hdeg]; push_cast; ring)
      · exact zero_mem _
    · simp only [Finset.sum_singleton, ↓reduceIte, pow_one, pow_zero, mul_one]
      exact hprod) n q
  have e : G ∪ V ∪ σ ∪ Y = Y ∪ V ∪ σ ∪ G := by
    ext j
    simp only [Finset.mem_union]
    tauto
  rw [← ha, e, hb]
  exact chain_Y hC H Y n hHY hK V hV σ hσ ⟨α₀, hα₀⟩ hdis q

include hC hHY hHG hg hG hK in
theorem chain_GV (V : Finset J) (p : ℕ) : V ⊆ H →
    (LocExactOn x M (G ∪ V) (locCechPiece x M 𝒢 e n) p ↔
      LocExactOn x M G (locCechPiece x M 𝒢 e n) p) := by
  classical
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
    refine (locExactOn_insert_iff hαU (fun _ _ h _ hz => res_mem_piece hC h hz)
      (fun q => ?_) p).trans (ih hV')
    rw [← locExactOver_singleton_iff, ← Finset.union_singleton]
    exact chain_G hC H Y G n hHY hHG hg hG hK V hV' {α} (Finset.singleton_subset_iff.mpr hαH)
      (Finset.singleton_nonempty α) (Finset.disjoint_singleton_right.mpr hα) q

include hC hHY hHG hg hG hK in
/-- The product cover: the degree-`n` complexes on the products `h_α y_β` and on the `h_α` are
exact at the same positions. -/
theorem chain_exact_iff (p : ℕ) :
    LocExactOn x M G (locCechPiece x M 𝒢 e n) p ↔
      LocExactOn x M H (locCechPiece x M 𝒢 e n) p := by
  classical
  rw [← chain_GV hC H Y G n hHY hHG hg hG hK H p subset_rfl, Finset.union_comm]
  refine locExactOn_piece_union_iff hC H G (fun γ hγ => ?_) n p
  obtain ⟨α, hα, β, hβ, hprod, hdeg⟩ := hG γ hγ
  refine ⟨1, fun i => if i = α then x β else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      exact mem_of_deg_eq (hC.x_mem β) (by rw [hdeg]; push_cast; ring)
    · exact zero_mem _
  · rw [Finset.sum_eq_single_of_mem α hα (fun b _ hb => by simp only [hb, ↓reduceIte, zero_mul])]
    simp only [↓reduceIte, pow_one]
    rw [hprod, mul_comm]

end Chain

end QHKernels.RationalOmega4

end
