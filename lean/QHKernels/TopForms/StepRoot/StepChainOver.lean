module

/-
TopForms/StepRoot/StepChainOver.lean — the Čech complex of localised modules on a finite subset
`V` of the index type, over a base `σ₀`: the cochains supported on the `σ` with `σ₀ ⊆ σ ⊆ V`
("the complex on `V ∖ σ₀` of the family localised at `x_{σ₀}`"), and the comparison of the
complexes on `U` and on `U ∪ {j₀}` over a base.  Generalises TopForms/ProjStart/RadicalChase.lean
(`σ₀ = ∅`: `LocExactOn`; `σ₀ = {j₀}`: `LocExactAtOn`).  For the module-level product cover
(StepChain.lean; Proposition 5.5 of docs/notes-ja/rationality-route-c-2026-12-10.md).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `LocExactOver x M σ₀ V G p`: exactness at the position `p` (the cardinality of `σ`, NOT
  shifted by the cardinality of `σ₀`).
* `locExactOver_empty_iff`, `locExactOver_singleton_iff`: the two special cases.
* `locExactOver_insert`, `locExactOver_erase`, `locExactOver_insert_iff`: for `j₀ ∉ U`, if the
  complex on `U ∪ {j₀}` over `σ₀ ∪ {j₀}` is exact at every position, the complexes over `σ₀` on
  `U ∪ {j₀}` and on `U` are exact at the same positions.
-/
public import QHKernels.TopForms.ProjStart.RadicalChase

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]

/-- Exactness at the position `p` of the complex of the cochains supported on the subsets of
`V` containing `σ₀`, with values in the subgroups `G σ`. -/
def LocExactOver (σ₀ V : Finset J) (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (p : ℕ) : Prop :=
  ∀ c : LocCechCochain x M, (∀ σ, c σ ∈ G σ) →
    (∀ σ, ¬ (σ₀ ⊆ σ ∧ σ ⊆ V ∧ σ.card = p) → c σ = 0) →
    (∀ τ, τ ⊆ V → locCechD x M c τ = 0) →
    ∃ b : LocCechCochain x M, (∀ σ, b σ ∈ G σ) ∧
      (∀ σ, ¬ (σ₀ ⊆ σ ∧ σ ⊆ V ∧ σ.card + 1 = p) → b σ = 0) ∧
      ∀ τ, τ ⊆ V → locCechD x M b τ = c τ

variable {x M}

theorem locExactOver_empty_iff {V : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)} {p : ℕ} :
    LocExactOver x M ∅ V G p ↔ LocExactOn x M V G p := by
  constructor
  · intro h c hc hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := h c hc (fun σ hn => hsupp σ fun h' => hn ⟨Finset.empty_subset σ, h'⟩)
      hcoc
    exact ⟨b, hb, fun σ hn => hbs σ fun h' => hn h'.2, hbd⟩
  · intro h c hc hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := h c hc (fun σ hn => hsupp σ fun h' => hn h'.2) hcoc
    exact ⟨b, hb, fun σ hn => hbs σ fun h' => hn ⟨Finset.empty_subset σ, h'⟩, hbd⟩

theorem locExactOver_singleton_iff {j₀ : J} {V : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)} {p : ℕ} :
    LocExactOver x M {j₀} V G p ↔ LocExactAtOn x M j₀ V G p := by
  constructor
  · intro h c hc hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := h c hc
      (fun σ hn => hsupp σ fun h' => hn ⟨Finset.singleton_subset_iff.mpr h'.1, h'.2⟩) hcoc
    exact ⟨b, hb, fun σ hn => hbs σ fun h' => hn ⟨Finset.singleton_subset_iff.mp h'.1, h'.2⟩, hbd⟩
  · intro h c hc hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := h c hc
      (fun σ hn => hsupp σ fun h' => hn ⟨Finset.singleton_subset_iff.mp h'.1, h'.2⟩) hcoc
    exact ⟨b, hb, fun σ hn => hbs σ fun h' => hn ⟨Finset.singleton_subset_iff.mpr h'.1, h'.2⟩, hbd⟩

/-- The differential of a cochain supported on the supersets of `σ₀` is supported there. -/
theorem locCechD_eq_zero_of_not_subset {σ₀ : Finset J} {b : LocCechCochain x M}
    (hb : ∀ σ, ¬ σ₀ ⊆ σ → b σ = 0) {τ : Finset J} (hτ : ¬ σ₀ ⊆ τ) :
    locCechD x M b τ = 0 := by
  rw [locCechD_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hb (τ.erase i) fun h => hτ (h.trans (Finset.erase_subset i τ)), map_zero, zsmul_zero]

/-- First half of the comparison. -/
theorem locExactOver_insert {σ₀ U : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)} {j₀ : J} {p : ℕ} (hj : j₀ ∉ U)
    (hres : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G σ, locCechRes x M σ τ z ∈ G τ)
    (hU : LocExactOver x M σ₀ U G p)
    (hat : LocExactOver x M (insert j₀ σ₀) (insert j₀ U) G p) :
    LocExactOver x M σ₀ (insert j₀ U) G p := by
  classical
  intro c hc hsupp hcoc
  have hUV : U ⊆ insert j₀ U := Finset.subset_insert j₀ U
  have hsubU : ∀ σ : Finset J, j₀ ∉ σ → σ ⊆ insert j₀ U → σ ⊆ U := fun σ h1 h2 =>
    (Finset.subset_insert_iff_of_notMem h1).mp h2
  have hnotmem : ∀ τ : Finset J, τ ⊆ U → ∀ i, j₀ ∉ τ.erase i := fun τ hτ i h =>
    hj (hτ (Finset.mem_of_mem_erase h))
  obtain ⟨b1, hb1, hb1s, hb1d⟩ := hU (fun σ => if j₀ ∈ σ then 0 else c σ)
    (fun σ => by
      change (if j₀ ∈ σ then 0 else c σ) ∈ G σ
      split_ifs
      · exact zero_mem _
      · exact hc σ)
    (fun σ h => by
      change (if j₀ ∈ σ then 0 else c σ) = 0
      split_ifs with h1
      · rfl
      · exact hsupp σ fun h2 => h ⟨h2.1, hsubU σ h1 h2.2.1, h2.2.2⟩)
    (fun τ hτ => by
      rw [← hcoc τ (hτ.trans hUV)]
      exact locCechD_congr fun i _ => ite_eq_right (hnotmem τ hτ i))
  have hb1c : ∀ τ : Finset J, τ ⊆ U → locCechD x M b1 τ = c τ := fun τ hτ => by
    rw [hb1d τ hτ]
    exact ite_eq_right fun h => hj (hτ h)
  have hb1card : ∀ σ : Finset J, σ.card + 1 ≠ p → b1 σ = 0 := fun σ h =>
    hb1s σ fun h' => h h'.2.2
  have hb1sub : ∀ σ : Finset J, ¬ σ₀ ⊆ σ → b1 σ = 0 := fun σ h => hb1s σ fun h' => h h'.1
  obtain ⟨b2, hb2, hb2s, hb2d⟩ := hat
    (fun σ => if σ ⊆ insert j₀ U then c σ - locCechD x M b1 σ else 0)
    (fun σ => by
      change (if σ ⊆ insert j₀ U then c σ - locCechD x M b1 σ else 0) ∈ G σ
      split_ifs
      · exact sub_mem (hc σ) (locCechD_mem hres hb1 σ)
      · exact zero_mem _)
    (fun σ h => by
      split_ifs with h1
      · by_cases h2 : j₀ ∈ σ
        · by_cases h0 : σ₀ ⊆ σ
          · have h3 : σ.card ≠ p := fun h3 => h ⟨Finset.insert_subset h2 h0, h1, h3⟩
            rw [hsupp σ fun h4 => h3 h4.2.2, locCechD_eq_zero_of_card hb1card h3, sub_zero]
          · rw [hsupp σ fun h4 => h0 h4.1, locCechD_eq_zero_of_not_subset hb1sub h0, sub_zero]
        · rw [hb1c σ (hsubU σ h2 h1), sub_self]
      · rfl)
    (fun τ hτ => by
      have e : locCechD x M (fun σ => if σ ⊆ insert j₀ U then c σ - locCechD x M b1 σ else 0) τ =
          locCechD x M (c - locCechD x M b1) τ :=
        locCechD_congr fun i _ => ite_eq_left ((Finset.erase_subset i τ).trans hτ)
      rw [e, map_sub, Pi.sub_apply, hcoc τ hτ, locCechD_sq_apply, sub_zero])
  refine ⟨b1 + b2, fun σ => add_mem (hb1 σ) (hb2 σ), fun σ h => ?_, fun τ hτ => ?_⟩
  · rw [Pi.add_apply, hb1s σ fun h' => h ⟨h'.1, h'.2.1.trans hUV, h'.2.2⟩,
      hb2s σ fun h' => h ⟨(Finset.subset_insert j₀ σ₀).trans h'.1, h'.2.1, h'.2.2⟩, add_zero]
  · rw [map_add, Pi.add_apply, hb2d τ hτ, ite_eq_left hτ, add_sub_cancel]

/-- Second half of the comparison. -/
theorem locExactOver_erase {σ₀ U : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)} {j₀ : J} {p : ℕ} (hj : j₀ ∉ U)
    (hres : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G σ, locCechRes x M σ τ z ∈ G τ)
    (hV : LocExactOver x M σ₀ (insert j₀ U) G p)
    (hat : LocExactOver x M (insert j₀ σ₀) (insert j₀ U) G (p + 1)) :
    LocExactOver x M σ₀ U G p := by
  classical
  intro c hc hsupp hcoc
  have hUV : U ⊆ insert j₀ U := Finset.subset_insert j₀ U
  have hsubU : ∀ σ : Finset J, j₀ ∉ σ → σ ⊆ insert j₀ U → σ ⊆ U := fun σ h1 h2 =>
    (Finset.subset_insert_iff_of_notMem h1).mp h2
  have hnotmem : ∀ τ : Finset J, τ ⊆ U → ∀ i, j₀ ∉ τ.erase i := fun τ hτ i h =>
    hj (hτ (Finset.mem_of_mem_erase h))
  have hccard : ∀ σ : Finset J, σ.card + 1 ≠ p + 1 → c σ = 0 := fun σ h =>
    hsupp σ fun h' => h (by rw [h'.2.2])
  have hcsub : ∀ σ : Finset J, ¬ σ₀ ⊆ σ → c σ = 0 := fun σ h => hsupp σ fun h' => h h'.1
  obtain ⟨b2, hb2, hb2s, hb2d⟩ := hat
    (fun σ => if σ ⊆ insert j₀ U then locCechD x M c σ else 0)
    (fun σ => by
      change (if σ ⊆ insert j₀ U then locCechD x M c σ else 0) ∈ G σ
      split_ifs
      · exact locCechD_mem hres hc σ
      · exact zero_mem _)
    (fun σ h => by
      split_ifs with h1
      · by_cases h2 : j₀ ∈ σ
        · by_cases h0 : σ₀ ⊆ σ
          · exact locCechD_eq_zero_of_card hccard fun h3 =>
              h ⟨Finset.insert_subset h2 h0, h1, h3⟩
          · exact locCechD_eq_zero_of_not_subset hcsub h0
        · exact hcoc σ (hsubU σ h2 h1)
      · rfl)
    (fun τ hτ => by
      have e : locCechD x M (fun σ => if σ ⊆ insert j₀ U then locCechD x M c σ else 0) τ =
          locCechD x M (locCechD x M c) τ :=
        locCechD_congr fun i _ => ite_eq_left ((Finset.erase_subset i τ).trans hτ)
      rw [e, locCechD_sq_apply])
  obtain ⟨b, hb, hbs, hbd⟩ := hV (c - b2) (fun σ => sub_mem (hc σ) (hb2 σ))
    (fun σ h => by
      rw [Pi.sub_apply, hsupp σ fun h' => h ⟨h'.1, h'.2.1.trans hUV, h'.2.2⟩,
        hb2s σ fun h' => h ⟨(Finset.subset_insert j₀ σ₀).trans h'.1, h'.2.1,
          Nat.succ_injective h'.2.2⟩, sub_zero])
    (fun τ hτ => by
      rw [map_sub, Pi.sub_apply, hb2d τ hτ, ite_eq_left hτ, sub_self])
  refine ⟨fun σ => if j₀ ∈ σ then 0 else b σ, fun σ => ?_, fun σ h => ?_, fun τ hτ => ?_⟩
  · change (if j₀ ∈ σ then 0 else b σ) ∈ G σ
    split_ifs
    · exact zero_mem _
    · exact hb σ
  · change (if j₀ ∈ σ then 0 else b σ) = 0
    split_ifs with h1
    · rfl
    · exact hbs σ fun h2 => h ⟨h2.1, hsubU σ h1 h2.2.1, h2.2.2⟩
  · have e : locCechD x M (fun σ => if j₀ ∈ σ then 0 else b σ) τ = locCechD x M b τ :=
      locCechD_congr fun i _ => ite_eq_right (hnotmem τ hτ i)
    rw [e, hbd τ (hτ.trans hUV), Pi.sub_apply,
      hb2s τ fun h' => hj (hτ (h'.1 (Finset.mem_insert_self j₀ σ₀))), sub_zero]

/-- For `j₀ ∉ U`: if the complex on `U ∪ {j₀}` over `σ₀ ∪ {j₀}` is exact at every position,
the complexes over `σ₀` on `U ∪ {j₀}` and on `U` are exact at the same positions. -/
theorem locExactOver_insert_iff {σ₀ U : Finset J}
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)} {j₀ : J} (hj : j₀ ∉ U)
    (hres : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G σ, locCechRes x M σ τ z ∈ G τ)
    (hat : ∀ q : ℕ, LocExactOver x M (insert j₀ σ₀) (insert j₀ U) G q) (p : ℕ) :
    LocExactOver x M σ₀ (insert j₀ U) G p ↔ LocExactOver x M σ₀ U G p :=
  ⟨fun h => locExactOver_erase hj hres h (hat (p + 1)),
    fun h => locExactOver_insert hj hres h (hat p)⟩

end QHKernels.RationalOmega4

end
