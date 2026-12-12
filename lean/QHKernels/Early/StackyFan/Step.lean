module

/-
Early/StackyFan/Step.lean — task T033: a root construction and a star subdivision of a well-formed
stacky fan are well-formed stacky fans with the same support (Spec.StackyFan4).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Early.StackyFan.Basic

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

/-! ### Scaling the vectors by positive integers -/

/-- Multiply every vector `ρ` by `s ρ`. -/
def scaleBy (s : Lat n → ℕ) (ρ : Lat n) : Lat n := s ρ • ρ

/-- The fan with every vector `ρ` replaced by `s ρ • ρ`. -/
def scaleFan (F : StackyFan n) (s : Lat n → ℕ) : StackyFan n where
  cones := F.cones.image fun c => c.image (scaleBy s)

theorem scaleRay_eq (ρ₀ : Lat n) (d : ℕ) :
    scaleRay ρ₀ d = scaleBy fun ρ => if ρ = ρ₀ then d else 1 := by
  funext ρ
  unfold scaleRay scaleBy
  split_ifs with h <;> simp [h]

theorem root_eq (F : StackyFan n) (ρ₀ : Lat n) (d : ℕ) :
    F.root ρ₀ d = scaleFan F fun ρ => if ρ = ρ₀ then d else 1 := by
  unfold StackyFan.root scaleFan
  rw [scaleRay_eq]

theorem toQ_scaleBy (s : Lat n → ℕ) (ρ : Lat n) : toQ (scaleBy s ρ) = (s ρ : ℚ) • toQ ρ :=
  toQ_nsmul _ _

theorem scaleFan_wf {F : StackyFan n} (hF : F.IsStackyFan) {s : Lat n → ℕ} (hs : ∀ ρ, 0 < s ρ) :
    (scaleFan F s).IsStackyFan ∧
      (⋃ c ∈ (scaleFan F s).cones, coneQ c) = ⋃ c ∈ F.cones, coneQ c := by
  classical
  have hq : ∀ c : Finset (Lat n), ∀ ρ ∈ c, toQ (scaleBy s ρ) = (fun ρ => (s ρ : ℚ)) ρ • toQ ρ :=
    fun c ρ _ => toQ_scaleBy s ρ
  have hpos : ∀ c : Finset (Lat n), ∀ ρ ∈ c, 0 < (fun ρ => (s ρ : ℚ)) ρ :=
    fun c ρ _ => Nat.cast_pos.mpr (hs ρ)
  have hcone : ∀ c : Finset (Lat n), LI c → coneQ (c.image (scaleBy s)) = coneQ c :=
    fun c hc => resc_coneQ hc (hq c) (hpos c)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact (li_iff _).mpr (resc_li (wf_li hF hc) (hq c) (hpos c))
  · intro c₁' h₁ c₂' h₂
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
    rw [hcone c₁ (wf_li hF hc₁), hcone c₂ (wf_li hF hc₂)]
    refine (hF.2 c₁ hc₁ c₂ hc₂).trans ?_
    rw [← hcone _ (li_subset (wf_li hF hc₁) Finset.inter_subset_left)]
    exact coneQ_mono (Finset.image_inter_subset _ _ _)
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c', hc', hx⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      exact ⟨c, hc, by rwa [hcone c (wf_li hF hc)] at hx⟩
    · rintro ⟨c, hc, hx⟩
      exact ⟨c.image (scaleBy s), Finset.mem_image_of_mem _ hc,
        by rwa [hcone c (wf_li hF hc)]⟩

theorem root_wf {F : StackyFan n} (hF : F.IsStackyFan) (ρ₀ : Lat n) {d : ℕ} (hd : 0 < d) :
    (F.root ρ₀ d).IsStackyFan ∧
      (⋃ c ∈ (F.root ρ₀ d).cones, coneQ c) = ⋃ c ∈ F.cones, coneQ c := by
  rw [root_eq]
  exact scaleFan_wf hF fun ρ => by split_ifs <;> simp [hd]

/-! ### Star subdivision -/

theorem mem_coneQ_insert {v : Lat n} {s : Finset (Lat n)} {x : Fin n → ℚ} :
    x ∈ coneQ (insert v s) ↔ ∃ t : ℚ, 0 ≤ t ∧ ∃ y ∈ coneQ s, x = t • toQ v + y := by
  classical
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases hv : v ∈ s
    · rw [Finset.insert_eq_of_mem hv] at ha ⊢
      exact ⟨0, le_refl _, _, ⟨a, ha, rfl⟩, by rw [zero_smul, zero_add]⟩
    · rw [Finset.sum_insert hv]
      exact ⟨a v, ha v (Finset.mem_insert_self v s), _,
        ⟨a, fun ρ hρ => ha ρ (Finset.mem_insert_of_mem hρ), rfl⟩, rfl⟩
  · rintro ⟨t, ht, y, ⟨a, ha, rfl⟩, rfl⟩
    by_cases hv : v ∈ s
    · rw [Finset.insert_eq_of_mem hv]
      refine ⟨fun ρ => (if ρ = v then t else 0) + a ρ, fun ρ hρ => ?_, ?_⟩
      · dsimp only
        have := ha ρ hρ
        split_ifs <;> linarith
      · simp only [add_smul, Finset.sum_add_distrib]
        rw [sum_single_coef hv]
    · refine ⟨fun ρ => if ρ = v then t else a ρ, fun ρ hρ => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact ht
        · exact ha ρ ((Finset.mem_insert.mp hρ).resolve_left h)
      · rw [Finset.sum_insert hv]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun ρ hρ => ?_
          have : ρ ≠ v := fun h => hv (h ▸ hρ)
          simp [this]

/-- The computation behind the star subdivision: a combination of `v = Σ_{τ ∈ σ} τ` and the
vectors of `c ∖ {ρ}` rewritten as a combination of the vectors of `c`. -/
theorem star_sum_eq {c σ : Finset (Lat n)} {ρ : Lat n} (hσ : σ ⊆ c) (hρ : ρ ∈ σ) (t : ℚ)
    (a : Lat n → ℚ) :
    t • toQ (∑ τ ∈ σ, τ) + ∑ τ ∈ c.erase ρ, a τ • toQ τ =
      ∑ τ ∈ c, ((if τ ∈ σ then t else 0) + (if τ = ρ then 0 else a τ)) • toQ τ := by
  classical
  simp only [add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [toQ_sum, Finset.smul_sum, sum_extend hσ fun _ => t]
  · rw [← Finset.add_sum_erase c _ (hσ hρ)]
    simp only [ite_true, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hτ)]

/-- A point of a new cone of the star subdivision, in the coordinates of the old cone: the
coefficient of `ρ` is minimal among the coefficients of the rays of `σ`. -/
theorem star_mem_coef {c σ : Finset (Lat n)} {ρ : Lat n} (hσ : σ ⊆ c) (hρ : ρ ∈ σ)
    {x : Fin n → ℚ} (hx : x ∈ coneQ (insert (∑ τ ∈ σ, τ) (c.erase ρ))) :
    ∃ b : Lat n → ℚ, (∀ τ ∈ c, 0 ≤ b τ) ∧ (∀ τ ∈ σ, b ρ ≤ b τ) ∧ x = ∑ τ ∈ c, b τ • toQ τ := by
  classical
  obtain ⟨t, ht, y, ⟨a, ha, rfl⟩, rfl⟩ := mem_coneQ_insert.mp hx
  refine ⟨_, fun τ hτ => ?_, fun τ hτ => ?_, star_sum_eq hσ hρ t a⟩
  · by_cases h : τ = ρ
    · rw [ite_eq_left h]
      split_ifs <;> linarith
    · have := ha τ (Finset.mem_erase.mpr ⟨h, hτ⟩)
      rw [ite_eq_right h]
      split_ifs <;> linarith
  · rw [ite_eq_left hρ, ite_eq_left hτ, ite_eq_left rfl]
    by_cases h : τ = ρ
    · rw [ite_eq_left h]
    · have := ha τ (Finset.mem_erase.mpr ⟨h, hσ hτ⟩)
      rw [ite_eq_right h]
      linarith

/-- Conversely: subtract the coefficient of `ρ` along `σ`. -/
theorem star_coef_decomp {c σ : Finset (Lat n)} {ρ : Lat n} (hσ : σ ⊆ c) (b : Lat n → ℚ) :
    ∑ τ ∈ c, b τ • toQ τ = b ρ • toQ (∑ τ ∈ σ, τ) +
      ∑ τ ∈ c, (b τ - if τ ∈ σ then b ρ else 0) • toQ τ := by
  classical
  simp only [sub_smul, Finset.sum_sub_distrib]
  rw [toQ_sum, Finset.smul_sum, sum_extend hσ fun _ => b ρ]
  abel

theorem star_mem_of_coef {c σ S : Finset (Lat n)} {ρ : Lat n} (hσ : σ ⊆ c) {b : Lat n → ℚ}
    (hb : ∀ τ ∈ c, 0 ≤ b τ) (hmin : ∀ τ ∈ σ, b ρ ≤ b τ) (hρ : 0 ≤ b ρ)
    (hS : ∀ τ ∈ c, (b τ - if τ ∈ σ then b ρ else 0) ≠ 0 → τ ∈ S) :
    ∑ τ ∈ c, b τ • toQ τ ∈ coneQ (insert (∑ τ ∈ σ, τ) S) := by
  classical
  rw [star_coef_decomp hσ b (ρ := ρ)]
  refine mem_coneQ_insert.mpr ⟨b ρ, hρ, _, mem_coneQ_of_support (fun τ hτ => ?_) hS, rfl⟩
  split_ifs with h
  · linarith [hmin τ h]
  · linarith [hb τ hτ]

theorem star_li {c σ : Finset (Lat n)} {ρ : Lat n} (hc : LI c) (hσ : σ ⊆ c) (hρ : ρ ∈ σ) :
    LI (insert (∑ τ ∈ σ, τ) (c.erase ρ)) := by
  classical
  by_cases hv : (∑ τ ∈ σ, τ) ∈ c.erase ρ
  · rw [Finset.insert_eq_of_mem hv]
    exact li_subset hc (Finset.erase_subset _ _)
  · intro a ha
    rw [Finset.sum_insert hv, star_sum_eq hσ hρ] at ha
    have h0 := hc _ ha
    have hv0 : a (∑ τ ∈ σ, τ) = 0 := by
      have := h0 ρ (hσ hρ)
      simpa [hρ] using this
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hv0
    · have := h0 w (Finset.mem_of_mem_erase hw)
      simpa [hv0, Finset.ne_of_mem_erase hw] using this

theorem mem_star_cones {F : StackyFan n} {σ c' : Finset (Lat n)} :
    c' ∈ (F.star σ).cones ↔ (c' ∈ F.cones ∧ ¬ σ ⊆ c') ∨
      ∃ c ∈ F.cones, σ ⊆ c ∧ ∃ ρ ∈ σ, c' = insert (∑ τ ∈ σ, τ) (c.erase ρ) := by
  classical
  unfold StackyFan.star
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (h | ⟨c, ⟨hc, hσ⟩, ρ, hρ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, hσ, ρ, hρ, rfl⟩
  · rintro (h | ⟨c, hc, hσ, ρ, hρ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, ⟨hc, hσ⟩, ρ, hρ, rfl⟩

/-- An old cone not containing `σ` and a new cone meet along common rays. -/
theorem star_inter_old_new {F : StackyFan n} (hF : F.IsStackyFan) {σ c₁ c₂ : Finset (Lat n)}
    {ρ : Lat n} (h₁ : c₁ ∈ F.cones) (hσ₁ : ¬ σ ⊆ c₁) (h₂ : c₂ ∈ F.cones) (hσ₂ : σ ⊆ c₂)
    (hρ : ρ ∈ σ) :
    coneQ c₁ ∩ coneQ (insert (∑ τ ∈ σ, τ) (c₂.erase ρ)) ⊆
      coneQ (c₁ ∩ insert (∑ τ ∈ σ, τ) (c₂.erase ρ)) := by
  classical
  rintro x ⟨⟨a, ha, hxa⟩, hx₂⟩
  obtain ⟨b, hb, hmin, rfl⟩ := star_mem_coef hσ₂ hρ hx₂
  obtain ⟨hz, _⟩ := wf_agree hF h₂ h₁ hb ha hxa
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := Finset.not_subset.mp hσ₁
  have hρ0 : b ρ = 0 :=
    le_antisymm ((hmin τ₀ hτ₀).trans (hz τ₀ (hσ₂ hτ₀) hτ₀').le) (hb ρ (hσ₂ hρ))
  refine mem_coneQ_of_support hb fun τ hτ hne => ?_
  have hτ₁ : τ ∈ c₁ := by
    by_contra h
    exact hne (hz τ hτ h)
  have hτρ : τ ≠ ρ := fun h => hne (h ▸ hρ0)
  exact Finset.mem_inter.mpr
    ⟨hτ₁, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hτρ, hτ⟩)⟩

/-- Two new cones meet along common rays. -/
theorem star_inter_new_new {F : StackyFan n} (hF : F.IsStackyFan) {σ c₁ c₂ : Finset (Lat n)}
    {ρ₁ ρ₂ : Lat n} (h₁ : c₁ ∈ F.cones) (hσ₁ : σ ⊆ c₁) (h₂ : c₂ ∈ F.cones) (hσ₂ : σ ⊆ c₂)
    (hρ₁ : ρ₁ ∈ σ) (hρ₂ : ρ₂ ∈ σ) :
    coneQ (insert (∑ τ ∈ σ, τ) (c₁.erase ρ₁)) ∩ coneQ (insert (∑ τ ∈ σ, τ) (c₂.erase ρ₂)) ⊆
      coneQ (insert (∑ τ ∈ σ, τ) (c₁.erase ρ₁) ∩ insert (∑ τ ∈ σ, τ) (c₂.erase ρ₂)) := by
  classical
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨a, ha, hmina, rfl⟩ := star_mem_coef hσ₁ hρ₁ hx₁
  obtain ⟨b, hb, hminb, hxb⟩ := star_mem_coef hσ₂ hρ₂ hx₂
  obtain ⟨hz, hab⟩ := wf_agree hF h₁ h₂ ha hb hxb
  have e12 : a ρ₂ = a ρ₁ := by
    have i1 := hmina ρ₂ hρ₂
    have i2 := hminb ρ₁ hρ₁
    rw [← hab ρ₁ (hσ₁ hρ₁) (hσ₂ hρ₁), ← hab ρ₂ (hσ₁ hρ₂) (hσ₂ hρ₂)] at i2
    exact le_antisymm i2 i1
  refine coneQ_mono ?_ (star_mem_of_coef (S := c₁.erase ρ₁ ∩ c₂.erase ρ₂) hσ₁ ha hmina
    (ha ρ₁ (hσ₁ hρ₁)) fun τ hτ hne => ?_)
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩
  · have n1 : τ ≠ ρ₁ := by
      rintro rfl
      exact hne (by rw [ite_eq_left hρ₁, sub_self])
    have n2 : τ ≠ ρ₂ := by
      rintro rfl
      exact hne (by rw [ite_eq_left hρ₂, e12, sub_self])
    have m2 : τ ∈ c₂ := by
      by_contra h
      have hτσ : τ ∉ σ := fun hs => h (hσ₂ hs)
      exact hne (by rw [ite_eq_right hτσ, hz τ hτ h, sub_zero])
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨n1, hτ⟩, Finset.mem_erase.mpr ⟨n2, m2⟩⟩

theorem star_wf {F : StackyFan n} (hF : F.IsStackyFan) {σ : Finset (Lat n)} (hne : σ.Nonempty) :
    (F.star σ).IsStackyFan ∧
      (⋃ c ∈ (F.star σ).cones, coneQ c) = ⋃ c ∈ F.cones, coneQ c := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c' hc'
    rw [li_iff]
    rcases mem_star_cones.mp hc' with ⟨hc, _⟩ | ⟨c, hc, hσ, ρ, hρ, rfl⟩
    · exact wf_li hF hc
    · exact star_li (wf_li hF hc) hσ hρ
  · intro c₁' h₁ c₂' h₂
    rcases mem_star_cones.mp h₁ with ⟨hc₁, hn₁⟩ | ⟨c₁, hc₁, hσ₁, ρ₁, hρ₁, rfl⟩ <;>
      rcases mem_star_cones.mp h₂ with ⟨hc₂, hn₂⟩ | ⟨c₂, hc₂, hσ₂, ρ₂, hρ₂, rfl⟩
    · exact hF.2 _ hc₁ _ hc₂
    · exact star_inter_old_new hF hc₁ hn₁ hc₂ hσ₂ hρ₂
    · rw [Set.inter_comm, Finset.inter_comm]
      exact star_inter_old_new hF hc₂ hn₂ hc₁ hσ₁ hρ₁
    · exact star_inter_new_new hF hc₁ hσ₁ hc₂ hσ₂ hρ₁ hρ₂
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c', hc', hx⟩
      rcases mem_star_cones.mp hc' with ⟨hc, _⟩ | ⟨c, hc, hσ, ρ, hρ, rfl⟩
      · exact ⟨c', hc, hx⟩
      · obtain ⟨b, hb, _, rfl⟩ := star_mem_coef hσ hρ hx
        exact ⟨c, hc, b, hb, rfl⟩
    · rintro ⟨c, hc, a, ha, rfl⟩
      by_cases hσ : σ ⊆ c
      · obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image σ a hne
        refine ⟨_, mem_star_cones.mpr (Or.inr ⟨c, hc, hσ, ρ, hρ, rfl⟩),
          star_mem_of_coef hσ ha hmin (ha ρ (hσ hρ)) fun τ hτ hne' => ?_⟩
        refine Finset.mem_erase.mpr ⟨?_, hτ⟩
        rintro rfl
        exact hne' (by rw [ite_eq_left hρ, sub_self])
      · exact ⟨c, mem_star_cones.mpr (Or.inl ⟨hc, hσ⟩), a, ha, rfl⟩

/-- Task T033. -/
theorem stackyFan4 : Spec.StackyFan4 := by
  intro n F F' hF hstep
  rcases hstep with ⟨σ, hne, _, rfl⟩ | ⟨ρ, _, d, hd, rfl⟩
  · exact star_wf hF hne
  · exact root_wf hF ρ hd

end QHKernels

end
