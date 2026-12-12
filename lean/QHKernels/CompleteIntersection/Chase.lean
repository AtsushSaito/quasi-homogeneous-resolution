module

/-
CompleteIntersection/Chase.lean — maps of augmented Čech complexes of localisations
(Spec/CechRees.lean) and the two fragments of the long exact sequence of a short exact sequence of
such complexes that the complete intersection induction uses.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `CommRes`, `map_locCechD'`: a family of additive maps commuting with the restriction maps
  commutes with the differential (the two complexes may live over different rings).
* `locCechD_eq_zero_of_card`: the differential of a cochain of position `p` vanishes off `p + 1`.
* `SESData`, `exact_of_ses`, `coboundary_of_ses`: the diagram chases for `0 → G₁ → G → G₂ → 0`.
* `exact_iff_of_iso`: transport of exactness along isomorphisms matching the pieces.
-/
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.CompleteIntersection

open QHKernels.Spec QHKernels.CechRees

universe u u' v v₁ v₂

section Maps

variable {A : Type u} [CommRing A] {B : Type u'} [CommRing B] {J : Type} [LinearOrder J]
  {x : J → A} {y : J → B} {M : Type v} [AddCommGroup M] [Module A M]
  {N : Type v₁} [AddCommGroup N] [Module B N]

/-- A family of additive maps between the terms of two augmented Čech complexes commuting with the
restriction maps. -/
def CommRes (φ : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj y N σ) : Prop :=
  ∀ σ τ : Finset J, σ ⊆ τ → ∀ z, φ τ (locCechRes x M σ τ z) = locCechRes y N σ τ (φ σ z)

theorem map_locCechD' (φ : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj y N σ)
    (hφ : CommRes φ) (c : LocCechCochain x M) (τ : Finset J) :
    φ τ (locCechD x M c τ) = locCechD y N (fun σ => φ σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hφ _ _ (Finset.erase_subset i τ)]

theorem map_locCechD_fun (φ : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj y N σ)
    (hφ : CommRes φ) (c : LocCechCochain x M) :
    (fun τ => φ τ (locCechD x M c τ)) = locCechD y N (fun σ => φ σ (c σ)) :=
  funext fun τ => map_locCechD' φ hφ c τ

end Maps

section Vanish

variable {A : Type u} [CommRing A] {J : Type} [LinearOrder J] {x : J → A}
  {M : Type v} [AddCommGroup M] [Module A M]

/-- If `c σ = 0` whenever `σ.card + 1 ≠ q`, then `(d c) τ = 0` whenever `τ.card ≠ q`. -/
theorem locCechD_eq_zero_of_card {c : LocCechCochain x M} {q : ℕ}
    (hc : ∀ σ : Finset J, σ.card + 1 ≠ q → c σ = 0) {τ : Finset J} (hτ : τ.card ≠ q) :
    locCechD x M c τ = 0 := by
  rw [locCechD_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega),
    map_zero]
  exact zsmul_zero _

end Vanish

section Chase

variable {A : Type u} [CommRing A] {J : Type} [LinearOrder J] {x : J → A}
  {M₁ : Type v₁} [AddCommGroup M₁] [Module A M₁] {M : Type v} [AddCommGroup M] [Module A M]
  {M₂ : Type v₂} [AddCommGroup M₂] [Module A M₂]

/-- A short exact sequence `0 → G₁ → G → G₂ → 0` of complexes of pieces. -/
structure SESData (α : ∀ σ : Finset J, LocCechObj x M₁ σ →+ LocCechObj x M σ)
    (β : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj x M₂ σ)
    (G₁ : ∀ σ : Finset J, AddSubgroup (LocCechObj x M₁ σ))
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (G₂ : ∀ σ : Finset J, AddSubgroup (LocCechObj x M₂ σ)) : Prop where
  hα : CommRes α
  hβ : CommRes β
  inj : ∀ σ, Function.Injective (α σ)
  memα : ∀ σ z, z ∈ G₁ σ → α σ z ∈ G σ
  comp : ∀ σ z, β σ (α σ z) = 0
  lift : ∀ σ z, z ∈ G₂ σ → ∃ u ∈ G σ, β σ u = z
  memβ : ∀ σ u, u ∈ G σ → β σ u ∈ G₂ σ
  ker : ∀ σ u, u ∈ G σ → β σ u = 0 → ∃ v ∈ G₁ σ, α σ v = u
  dmem : ∀ c : LocCechCochain x M, (∀ σ, c σ ∈ G σ) → ∀ τ, locCechD x M c τ ∈ G τ

variable {α : ∀ σ : Finset J, LocCechObj x M₁ σ →+ LocCechObj x M σ}
  {β : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj x M₂ σ}
  {G₁ : ∀ σ : Finset J, AddSubgroup (LocCechObj x M₁ σ)}
  {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
  {G₂ : ∀ σ : Finset J, AddSubgroup (LocCechObj x M₂ σ)}

/-- `H^{p+1}(G₁) = 0` and `H^p(G) = 0` imply `H^p(G₂) = 0`. -/
theorem exact_of_ses (h : SESData α β G₁ G G₂) {p : ℕ}
    (h₁ : LocCechExactAt x M₁ G₁ (p + 1)) (h₂ : LocCechExactAt x M G p) :
    LocCechExactAt x M₂ G₂ p := by
  classical
  intro cb hcb hpos hd
  have hl : ∀ σ : Finset J, ∃ u ∈ G σ, β σ u = cb σ ∧ (σ.card ≠ p → u = 0) := fun σ => by
    by_cases hσ : σ.card = p
    · obtain ⟨u, hu, hbu⟩ := h.lift σ _ (hcb σ)
      exact ⟨u, hu, hbu, fun h' => absurd hσ h'⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, hpos σ hσ], fun _ => rfl⟩
  choose c hc hβc hc0 using hl
  have hβc' : (fun σ => β σ (c σ)) = cb := funext hβc
  have hdβ : ∀ τ, β τ (locCechD x M c τ) = 0 := fun τ => by
    rw [map_locCechD' β h.hβ, hβc', hd]; rfl
  have hl2 : ∀ τ : Finset J, ∃ v ∈ G₁ τ, α τ v = locCechD x M c τ ∧ (τ.card ≠ p + 1 → v = 0) :=
    fun τ => by
      by_cases hτ : τ.card = p + 1
      · obtain ⟨v, hv, hαv⟩ := h.ker τ _ (h.dmem c hc τ) (hdβ τ)
        exact ⟨v, hv, hαv, fun h' => absurd hτ h'⟩
      · refine ⟨0, zero_mem _, ?_, fun _ => rfl⟩
        rw [map_zero, locCechD_eq_zero_of_card (fun σ hσ => hc0 σ (by omega)) hτ]
  choose e he hαe he0 using hl2
  have hαe' : (fun σ => α σ (e σ)) = locCechD x M c := funext hαe
  have hde : locCechD x M₁ e = 0 := by
    funext τ
    apply h.inj τ
    rw [map_locCechD' α h.hα, hαe', locCechD_locCechD]
    simp
  obtain ⟨e', he', he'0, hde'⟩ := h₁ e he he0 hde
  let c' : LocCechCochain x M := fun σ => c σ - α σ (e' σ)
  have hc'0 : ∀ σ : Finset J, σ.card ≠ p → c' σ = 0 := fun σ hσ => by
    simp only [c']
    rw [hc0 σ hσ, he'0 σ (by omega), map_zero, sub_zero]
  have hdc' : locCechD x M c' = 0 := by
    have : c' = c - (fun σ => α σ (e' σ)) := rfl
    rw [this, map_sub, ← map_locCechD_fun α h.hα, hde', ← hαe']
    simp only [sub_self]
  obtain ⟨b, hb, hb0, hdb⟩ := h₂ c' (fun σ => sub_mem (hc σ) (h.memα σ _ (he' σ))) hc'0 hdc'
  refine ⟨fun σ => β σ (b σ), fun σ => h.memβ σ _ (hb σ),
    fun σ hσ => by simp only [hb0 σ hσ, map_zero], ?_⟩
  rw [← map_locCechD_fun β h.hβ, hdb]
  funext σ
  simp only [c', map_sub, h.comp, sub_zero, hβc]

/-- The connecting map is injective: if `H^p(G₂) = 0`, a cocycle `e` of `G₁` at the position
`p + 1` with `α e = d c` (`c` of position `p` in `G`) is a coboundary in `G₁`. -/
theorem coboundary_of_ses (h : SESData α β G₁ G G₂) {p : ℕ} (hEx : LocCechExactAt x M₂ G₂ p)
    (e : LocCechCochain x M₁) (c : LocCechCochain x M) (hc : ∀ σ, c σ ∈ G σ)
    (hc0 : ∀ σ : Finset J, σ.card ≠ p → c σ = 0) (hce : ∀ τ, locCechD x M c τ = α τ (e τ)) :
    ∃ e' : LocCechCochain x M₁, (∀ σ, e' σ ∈ G₁ σ) ∧ (∀ σ : Finset J, σ.card + 1 ≠ p + 1 → e' σ = 0) ∧
      locCechD x M₁ e' = e := by
  classical
  have hdc : locCechD x M₂ (fun σ => β σ (c σ)) = 0 := by
    rw [← map_locCechD_fun β h.hβ]
    funext τ
    rw [hce, h.comp]; rfl
  obtain ⟨bb, hbb, hbb0, hdbb⟩ := hEx (fun σ => β σ (c σ)) (fun σ => h.memβ σ _ (hc σ))
    (fun σ hσ => by simp only [hc0 σ hσ, map_zero]) hdc
  have hl : ∀ σ : Finset J, ∃ u ∈ G σ, β σ u = bb σ ∧ (σ.card + 1 ≠ p → u = 0) := fun σ => by
    by_cases hσ : σ.card + 1 = p
    · obtain ⟨u, hu, hbu⟩ := h.lift σ _ (hbb σ)
      exact ⟨u, hu, hbu, fun h' => absurd hσ h'⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, hbb0 σ hσ], fun _ => rfl⟩
  choose b hb hβb hb0 using hl
  have hβb' : (fun σ => β σ (b σ)) = bb := funext hβb
  have hdb : ∀ τ, β τ (c τ - locCechD x M b τ) = 0 := fun τ => by
    rw [map_sub, map_locCechD' β h.hβ, hβb', hdbb, sub_self]
  have hl2 : ∀ σ : Finset J, ∃ v ∈ G₁ σ, α σ v = c σ - locCechD x M b σ ∧ (σ.card ≠ p → v = 0) :=
    fun σ => by
      by_cases hσ : σ.card = p
      · obtain ⟨v, hv, hαv⟩ := h.ker σ _ (sub_mem (hc σ) (h.dmem b hb σ)) (hdb σ)
        exact ⟨v, hv, hαv, fun h' => absurd hσ h'⟩
      · refine ⟨0, zero_mem _, ?_, fun _ => rfl⟩
        rw [map_zero, hc0 σ hσ, locCechD_eq_zero_of_card hb0 hσ, sub_zero]
  choose e' he' hαe' he'0 using hl2
  refine ⟨e', he', fun σ hσ => he'0 σ (by omega), ?_⟩
  funext τ
  apply h.inj τ
  rw [map_locCechD' α h.hα, ← hce]
  have : (fun σ => α σ (e' σ)) = c - locCechD x M b := funext hαe'
  rw [this, map_sub, locCechD_locCechD, sub_zero]

end Chase

section Iso

variable {A : Type u} [CommRing A] {B : Type u'} [CommRing B] {J : Type} [LinearOrder J]
  {x : J → A} {y : J → B} {M : Type v} [AddCommGroup M] [Module A M]
  {N : Type v₁} [AddCommGroup N] [Module B N]

omit [LinearOrder J] in
theorem commRes_symm (Ψ : ∀ σ : Finset J, LocCechObj x M σ ≃+ LocCechObj y N σ)
    (hΨ : CommRes (x := x) (y := y) (M := M) (N := N) fun σ => (Ψ σ).toAddMonoidHom) :
    CommRes (x := y) (y := x) (M := N) (N := M) fun σ => (Ψ σ).symm.toAddMonoidHom := by
  intro σ τ hστ z
  apply (Ψ τ).injective
  have := hΨ σ τ hστ ((Ψ σ).symm z)
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, AddEquiv.apply_symm_apply]
    at this ⊢
  rw [this]

theorem exact_of_iso (Ψ : ∀ σ : Finset J, LocCechObj x M σ ≃+ LocCechObj y N σ)
    (hΨ : CommRes (x := x) (y := y) (M := M) (N := N) fun σ => (Ψ σ).toAddMonoidHom)
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (G' : ∀ σ : Finset J, AddSubgroup (LocCechObj y N σ))
    (hG : ∀ σ z, z ∈ G σ → Ψ σ z ∈ G' σ) (hG' : ∀ σ z, z ∈ G' σ → (Ψ σ).symm z ∈ G σ) (p : ℕ)
    (hEx : LocCechExactAt x M G p) : LocCechExactAt y N G' p := by
  intro c' hc' hpos hd
  have hs := commRes_symm Ψ hΨ
  obtain ⟨b, hb, hb0, hdb⟩ := hEx (fun σ => (Ψ σ).symm (c' σ)) (fun σ => hG' σ _ (hc' σ))
    (fun σ hσ => by simp only [hpos σ hσ, map_zero]) (by
      have := map_locCechD_fun (fun σ => (Ψ σ).symm.toAddMonoidHom) hs c'
      simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at this
      rw [← this, hd]
      funext τ
      exact map_zero _)
  refine ⟨fun σ => Ψ σ (b σ), fun σ => hG σ _ (hb σ), fun σ hσ => by simp only [hb0 σ hσ, map_zero],
    ?_⟩
  have := map_locCechD_fun (fun σ => (Ψ σ).toAddMonoidHom) hΨ b
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at this
  rw [← this, hdb]
  funext σ
  exact (Ψ σ).apply_symm_apply _

/-- Exactness is transported along isomorphisms commuting with the restriction maps and matching
the pieces. -/
theorem exact_iff_of_iso (Ψ : ∀ σ : Finset J, LocCechObj x M σ ≃+ LocCechObj y N σ)
    (hΨ : CommRes (x := x) (y := y) (M := M) (N := N) fun σ => (Ψ σ).toAddMonoidHom)
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (G' : ∀ σ : Finset J, AddSubgroup (LocCechObj y N σ))
    (hG : ∀ σ z, z ∈ G σ → Ψ σ z ∈ G' σ) (hG' : ∀ σ z, z ∈ G' σ → (Ψ σ).symm z ∈ G σ) (p : ℕ) :
    LocCechExactAt x M G p ↔ LocCechExactAt y N G' p := by
  refine ⟨exact_of_iso Ψ hΨ G G' hG hG' p, fun h => ?_⟩
  refine exact_of_iso (fun σ => (Ψ σ).symm) (commRes_symm Ψ hΨ) G' G hG' (fun σ z hz => ?_) p h
  simpa using hG σ z hz

end Iso

end QHKernels.CompleteIntersection

end
