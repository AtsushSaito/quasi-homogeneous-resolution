module

/-
TopForms/StepFine/HIffTransfer.lean — a generic transfer of exactness between two Čech complexes of
localised modules over two different rings with the same index type: if for every NON-EMPTY `σ`
the pieces `G σ`, `G' σ` are related by additive maps in both directions, inverse to each other on
one side and commuting with the restriction maps, then exactness at a position `p ≥ 2` passes
from one complex to the other.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.RadicalChase

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v u' v'

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] {J : Type} [LinearOrder J]
  {x : J → R} {x' : J → R'}
  {M : Type v} [AddCommGroup M] [Module R M] {M' : Type v'} [AddCommGroup M'] [Module R' M']
  {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
  {G' : ∀ σ : Finset J, AddSubgroup (LocCechObj x' M' σ)}

theorem ditePos {α : Sort*} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬c → α} :
    dite c t e = t h := by simp [h]

theorem diteNeg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {t : c → α} {e : ¬c → α} :
    dite c t e = e h := by simp [h]

/-- One direction: `F σ : G σ → G' σ` and `F' σ : G' σ → G σ` (for non-empty `σ`) additive,
commuting with the restriction maps, `F' ∘ F = id`.  Exactness of the complex of the `G'` at a
position `p ≥ 2` gives exactness of the complex of the `G` at `p`. -/
theorem locCechExactAt_of_pieceMaps
    (hres : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G σ, locCechRes x M σ τ z ∈ G τ)
    (hres' : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G' σ, locCechRes x' M' σ τ z ∈ G' τ)
    (F : ∀ σ : Finset J, σ.Nonempty → G σ →+ G' σ)
    (F' : ∀ σ : Finset J, σ.Nonempty → G' σ →+ G σ)
    (hF'F : ∀ σ (hσ : σ.Nonempty) (z : G σ), F' σ hσ (F σ hσ z) = z)
    (hFres : ∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty) (h : σ ⊆ τ) (z : G σ),
      (F τ hτ ⟨locCechRes x M σ τ z, hres σ τ h z z.2⟩ : LocCechObj x' M' τ) =
        locCechRes x' M' σ τ (F σ hσ z))
    (hF'res : ∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty) (h : σ ⊆ τ) (z : G' σ),
      (F' τ hτ ⟨locCechRes x' M' σ τ z, hres' σ τ h z z.2⟩ : LocCechObj x M τ) =
        locCechRes x M σ τ (F' σ hσ z))
    {p : ℕ} (hp : 2 ≤ p) (hex : LocCechExactAt x' M' G' p) : LocCechExactAt x M G p := by
  classical
  intro c hc hpos hd
  -- transport of a cochain
  have key : ∀ (c : LocCechCochain x M) (hc : ∀ σ, c σ ∈ G σ) (τ : Finset J)
      (hτ : τ.Nonempty), (∀ i ∈ τ, (τ.erase i).Nonempty) →
      locCechD x' M' (fun σ => if hσ : σ.Nonempty then (F σ hσ ⟨c σ, hc σ⟩ : _) else 0) τ =
        F τ hτ ⟨locCechD x M c τ, locCechD_mem hres hc τ⟩ := by
    intro c hc τ hτ hne
    have e : (⟨locCechD x M c τ, locCechD_mem hres hc τ⟩ : G τ) =
        ∑ i ∈ τ.attach, locCechSign i.1 τ •
          (⟨locCechRes x M (τ.erase i.1) τ (c (τ.erase i.1)),
            hres _ _ (Finset.erase_subset _ _) _ (hc _)⟩ : G τ) := by
      apply Subtype.ext
      change locCechD x M c τ = (G τ).subtype _
      rw [map_sum, locCechD_apply, ← Finset.sum_attach]
      rfl
    rw [e, map_sum]
    change _ = (G' τ).subtype _
    rw [map_sum, locCechD_apply, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, ditePos (hne i.1 i.2)]
    congr 1
    exact (hFres _ _ (hne i.1 i.2) hτ (Finset.erase_subset _ _) ⟨c _, hc _⟩).symm
  have key' : ∀ (c : LocCechCochain x' M') (hc : ∀ σ, c σ ∈ G' σ) (τ : Finset J)
      (hτ : τ.Nonempty), (∀ i ∈ τ, (τ.erase i).Nonempty) →
      locCechD x M (fun σ => if hσ : σ.Nonempty then (F' σ hσ ⟨c σ, hc σ⟩ : _) else 0) τ =
        F' τ hτ ⟨locCechD x' M' c τ, locCechD_mem hres' hc τ⟩ := by
    intro c hc τ hτ hne
    have e : (⟨locCechD x' M' c τ, locCechD_mem hres' hc τ⟩ : G' τ) =
        ∑ i ∈ τ.attach, locCechSign i.1 τ •
          (⟨locCechRes x' M' (τ.erase i.1) τ (c (τ.erase i.1)),
            hres' _ _ (Finset.erase_subset _ _) _ (hc _)⟩ : G' τ) := by
      apply Subtype.ext
      change locCechD x' M' c τ = (G' τ).subtype _
      rw [map_sum, locCechD_apply, ← Finset.sum_attach]
      rfl
    rw [e, map_sum]
    change _ = (G τ).subtype _
    rw [map_sum, locCechD_apply, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, ditePos (hne i.1 i.2)]
    congr 1
    exact (hF'res _ _ (hne i.1 i.2) hτ (Finset.erase_subset _ _) ⟨c _, hc _⟩).symm
  have hne : ∀ (q : ℕ), 2 ≤ q → ∀ τ : Finset J, τ.card = q →
      τ.Nonempty ∧ ∀ i ∈ τ, (τ.erase i).Nonempty := by
    intro q hq τ hτ
    refine ⟨Finset.card_pos.mp (by omega), fun i hi => Finset.card_pos.mp ?_⟩
    rw [Finset.card_erase_of_mem hi]; omega
  set c' : LocCechCochain x' M' :=
    fun σ => if hσ : σ.Nonempty then (F σ hσ ⟨c σ, hc σ⟩ : _) else 0 with hc'def
  have hc' : ∀ σ, c' σ ∈ G' σ := by
    intro σ
    by_cases hσ : σ.Nonempty
    · simp only [hc'def, ditePos hσ]; exact Subtype.coe_prop _
    · simp only [hc'def, diteNeg hσ]; exact zero_mem _
  have hpos' : ∀ σ, σ.card ≠ p → c' σ = 0 := by
    intro σ hσp
    by_cases hσ : σ.Nonempty
    · simp only [hc'def, ditePos hσ]
      have : (⟨c σ, hc σ⟩ : G σ) = 0 := Subtype.ext (hpos σ hσp)
      rw [this, map_zero]; rfl
    · simp only [hc'def, diteNeg hσ]
  have hd' : locCechD x' M' c' = 0 := by
    funext τ
    by_cases hτ : τ.card = p + 1
    · obtain ⟨h1, h2⟩ := hne (p + 1) (by omega) τ hτ
      rw [hc'def, key c hc τ h1 h2]
      have : (⟨locCechD x M c τ, locCechD_mem hres hc τ⟩ : G τ) = 0 :=
        Subtype.ext (congrFun hd τ)
      rw [this, map_zero]; rfl
    · exact locCechD_eq_zero_of_card (p := p + 1)
        (fun σ hσ => hpos' σ (fun h => hσ (by omega))) hτ
  obtain ⟨b', hb', hb'pos, hdb'⟩ := hex c' hc' hpos' hd'
  refine ⟨fun σ => if hσ : σ.Nonempty then (F' σ hσ ⟨b' σ, hb' σ⟩ : _) else 0, ?_, ?_, ?_⟩
  · intro σ
    by_cases hσ : σ.Nonempty
    · simp only [ditePos hσ]; exact Subtype.coe_prop _
    · simp only [diteNeg hσ]; exact zero_mem _
  · intro σ hσp
    by_cases hσ : σ.Nonempty
    · simp only [ditePos hσ]
      have : (⟨b' σ, hb' σ⟩ : G' σ) = 0 := Subtype.ext (hb'pos σ hσp)
      rw [this, map_zero]; rfl
    · simp only [diteNeg hσ]
  · funext τ
    by_cases hτ : τ.card = p
    · obtain ⟨h1, h2⟩ := hne p hp τ hτ
      rw [key' b' hb' τ h1 h2]
      have : (⟨locCechD x' M' b' τ, locCechD_mem hres' hb' τ⟩ : G' τ) =
          F τ h1 ⟨c τ, hc τ⟩ := by
        apply Subtype.ext
        change locCechD x' M' b' τ = _
        rw [hdb', hc'def]
        simp only [ditePos h1]
      rw [this, hF'F]
    · rw [hpos τ hτ]
      refine locCechD_eq_zero_of_card (p := p) (fun σ hσp => ?_) hτ
      by_cases hσ : σ.Nonempty
      · simp only [ditePos hσ]
        have : (⟨b' σ, hb' σ⟩ : G' σ) = 0 := Subtype.ext (hb'pos σ hσp)
        rw [this, map_zero]; rfl
      · simp only [diteNeg hσ]

/-- The two complexes are exact at the same positions `p ≥ 2` when the pieces at the non-empty
`σ` are related by additive bijections commuting with the restriction maps. -/
theorem locCechExactAt_iff_of_pieceEquiv
    (hres : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G σ, locCechRes x M σ τ z ∈ G τ)
    (hres' : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z ∈ G' σ, locCechRes x' M' σ τ z ∈ G' τ)
    (F : ∀ σ : Finset J, σ.Nonempty → G σ ≃+ G' σ)
    (hFres : ∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty) (h : σ ⊆ τ) (z : G σ),
      (F τ hτ ⟨locCechRes x M σ τ z, hres σ τ h z z.2⟩ : LocCechObj x' M' τ) =
        locCechRes x' M' σ τ (F σ hσ z))
    {p : ℕ} (hp : 2 ≤ p) : LocCechExactAt x M G p ↔ LocCechExactAt x' M' G' p := by
  have hF'res : ∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty) (h : σ ⊆ τ) (z : G' σ),
      ((F τ hτ).symm ⟨locCechRes x' M' σ τ z, hres' σ τ h z z.2⟩ : LocCechObj x M τ) =
        locCechRes x M σ τ ((F σ hσ).symm z) := by
    intro σ τ hσ hτ h z
    have := hFres σ τ hσ hτ h ((F σ hσ).symm z)
    rw [AddEquiv.apply_symm_apply] at this
    have e : (⟨locCechRes x' M' σ τ z, hres' σ τ h z z.2⟩ : G' τ) =
        F τ hτ ⟨locCechRes x M σ τ ((F σ hσ).symm z), hres σ τ h _ (Subtype.coe_prop _)⟩ :=
      Subtype.ext this.symm
    rw [e, AddEquiv.symm_apply_apply]
  constructor
  · exact locCechExactAt_of_pieceMaps hres' hres (fun σ hσ => (F σ hσ).symm.toAddMonoidHom)
      (fun σ hσ => (F σ hσ).toAddMonoidHom) (fun σ hσ z => (F σ hσ).apply_symm_apply z)
      hF'res hFres hp
  · exact locCechExactAt_of_pieceMaps hres hres' (fun σ hσ => (F σ hσ).toAddMonoidHom)
      (fun σ hσ => (F σ hσ).symm.toAddMonoidHom) (fun σ hσ z => (F σ hσ).symm_apply_apply z)
      hFres hF'res hp

end QHKernels.RationalOmega5

end
