module

/-
Foundations/CechRees/GeneralCone.lean — proof drafts for three statements of Spec/CechGeneral.lean on the
ambient alternating Čech complex: the cone decomposition of the complex on `U ∪ {j₀}`
(`AmbCechInsert`, `AmbCechErase`) and reindexing along a strictly monotone map
(`AmbCechReindex`).

STATUS: drafted by an AI assistant; compiles locally (draft).

* `ambCechD_ambCechD`: `d ∘ d = 0` for `ambCechD`.
* `coneSign`, `ambCechD_insert`: for `j₀ ∉ τ`,
  `(d c)(τ ∪ {j₀}) = ± c τ + ε(τ) · (d c⁺) τ` with `c⁺ ρ = ε(ρ) · c (ρ ∪ {j₀})` and
  `ε(ρ) = (-1)^{#{i ∈ ρ : j₀ < i}}`.
* `coneExt`: the cochain `σ ↦ ε(σ ∖ {j₀}) · b (σ ∖ {j₀})` on the sets containing `j₀`.
* `cechPush`: transport of a cochain along `σ ↦ f(σ)`.
* `ambCechInsert`, `ambCechErase`, `ambCechReindex`: targets.
-/
public import QHKernels.Spec.CechGeneral
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe v

variable {K : Type v} [AddCommGroup K] {J : Type} [LinearOrder J]

theorem ambCechD_apply (c : Finset J → K) (τ : Finset J) :
    ambCechD c τ = ∑ i ∈ τ, locCechSign i τ • c (τ.erase i) := rfl

theorem ambCechD_congr {c c' : Finset J → K} {τ : Finset J}
    (h : ∀ i ∈ τ, c (τ.erase i) = c' (τ.erase i)) : ambCechD c τ = ambCechD c' τ := by
  rw [ambCechD_apply, ambCechD_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem ambCechD_add' (c c' : Finset J → K) (τ : Finset J) :
    ambCechD (fun σ => c σ + c' σ) τ = ambCechD c τ + ambCechD c' τ := by
  simp only [ambCechD_apply, smul_add, Finset.sum_add_distrib]

theorem ambCechD_sub' (c c' : Finset J → K) (τ : Finset J) :
    ambCechD (fun σ => c σ - c' σ) τ = ambCechD c τ - ambCechD c' τ := by
  simp only [ambCechD_apply, smul_sub, Finset.sum_sub_distrib]

/-! ### `d ∘ d = 0` -/

theorem ambCechD_ambCechD (c : Finset J → K) : ambCechD (ambCechD c) = 0 := by
  funext υ
  rw [ambCechD_apply, Pi.zero_apply]
  have key : ∀ i ∈ υ, locCechSign i υ • ambCechD c (υ.erase i) =
      ∑ j ∈ υ, if j ≠ i then (locCechSign i υ * locCechSign j (υ.erase i)) •
        c ((υ.erase i).erase j) else 0 := by
    intro i _
    rw [ambCechD_apply, ← Finset.sum_filter]
    refine (zsmul_sum' _ _ _).trans ?_
    have hfilt : υ.filter (fun j => j ≠ i) = υ.erase i := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl key, ← Finset.sum_product']
  refine Finset.sum_involution (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    simp only at hi hj ⊢
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_left h, ite_eq_left (Ne.symm h), locCechSign_mul_erase hi hj (Ne.symm h),
        Finset.erase_right_comm (a := i) (b := j), neg_smul, neg_add_cancel]
  · rintro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    simp only [ne_eq] at hne
    rw [ite_eq_right (by simp [heq.1])] at hne
    exact hne rfl
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact Finset.mem_product.mpr ⟨hj, hi⟩
  · rintro ⟨i, j⟩ _
    rfl

theorem ambCechD_ambCechD_apply (c : Finset J → K) (τ : Finset J) :
    ambCechD (ambCechD c) τ = 0 := by
  rw [ambCechD_ambCechD, Pi.zero_apply]

/-! ### The cone: signs -/

/-- The twist sign `ε(ρ) = (-1)^{#{i ∈ ρ : j₀ < i}}`. -/
def coneSign (j₀ : J) (ρ : Finset J) : ℤ := (-1) ^ (ρ.filter (j₀ < ·)).card

theorem coneSign_sq (j₀ : J) (ρ : Finset J) : coneSign j₀ ρ * coneSign j₀ ρ = 1 := by
  unfold coneSign
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem coneSign_erase (j₀ : J) {i : J} {τ : Finset J} (hi : i ∈ τ) :
    coneSign j₀ τ = coneSign j₀ (τ.erase i) * (if j₀ < i then -1 else 1) := by
  unfold coneSign
  by_cases h : j₀ < i
  · have h1 : (τ.erase i).filter (j₀ < ·) = (τ.filter (j₀ < ·)).erase i := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have h2 : i ∈ τ.filter (j₀ < ·) := Finset.mem_filter.mpr ⟨hi, h⟩
    rw [ite_eq_left h, h1, ← Finset.card_erase_add_one h2, pow_succ]
  · have h1 : (τ.erase i).filter (j₀ < ·) = τ.filter (j₀ < ·) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · tauto
      · rintro ⟨h', h''⟩; exact ⟨⟨fun e => h (e ▸ h''), h'⟩, h''⟩
    rw [ite_eq_right h, h1, mul_one]

theorem locCechSign_insert {j₀ : J} {τ : Finset J} (hj : j₀ ∉ τ) (i : J) :
    locCechSign i (insert j₀ τ) = locCechSign i τ * (if j₀ < i then -1 else 1) := by
  by_cases h : j₀ < i
  · have h1 := locCechSign_erase_of_lt (υ := insert j₀ τ) (Finset.mem_insert_self j₀ τ) h
    rw [Finset.erase_insert hj] at h1
    rw [ite_eq_left h, h1]; ring
  · have h1 := locCechSign_erase_of_not_lt (υ := insert j₀ τ) h
    rw [Finset.erase_insert hj] at h1
    rw [ite_eq_right h, h1, mul_one]

theorem locCechSign_insert_eq {j₀ i : J} {τ : Finset J} (hj : j₀ ∉ τ) (hi : i ∈ τ) :
    locCechSign i (insert j₀ τ) =
      coneSign j₀ τ * locCechSign i τ * coneSign j₀ (τ.erase i) := by
  rw [locCechSign_insert hj, coneSign_erase j₀ hi]
  linear_combination (-(locCechSign i τ * (if j₀ < i then -1 else 1))) *
    coneSign_sq j₀ (τ.erase i)

/-! ### The cone: the differential on the sets containing `j₀` -/

theorem ambCechD_insert (j₀ : J) (c : Finset J → K) {τ : Finset J} (hj : j₀ ∉ τ) :
    ambCechD c (insert j₀ τ) = locCechSign j₀ (insert j₀ τ) • c τ +
      coneSign j₀ τ • ambCechD (fun ρ => coneSign j₀ ρ • c (insert j₀ ρ)) τ := by
  rw [ambCechD_apply, Finset.sum_insert hj, Finset.erase_insert hj, ambCechD_apply,
    zsmul_sum']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : j₀ ≠ i := fun e => hj (e ▸ hi)
  rw [Finset.erase_insert_of_ne hne, smul_smul, smul_smul, locCechSign_insert_eq hj hi]

theorem ambCechD_shift (j₀ : J) (c : Finset J → K) {τ : Finset J} (hj : j₀ ∉ τ) :
    ambCechD (fun ρ => coneSign j₀ ρ • c (insert j₀ ρ)) τ =
      coneSign j₀ τ • (ambCechD c (insert j₀ τ) - locCechSign j₀ (insert j₀ τ) • c τ) := by
  rw [ambCechD_insert j₀ c hj, add_sub_cancel_left, smul_smul, coneSign_sq, one_smul]

theorem ambCechD_insert_of_vanish {j₀ : J} {b : Finset J → K} {τ : Finset J} (hj : j₀ ∉ τ)
    (hb : ∀ σ, j₀ ∈ σ → b σ = 0) :
    ambCechD b (insert j₀ τ) = locCechSign j₀ (insert j₀ τ) • b τ := by
  have h : ambCechD (fun ρ => coneSign j₀ ρ • b (insert j₀ ρ)) τ = 0 := by
    rw [ambCechD_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hb _ (Finset.mem_insert_self _ _), smul_zero, smul_zero]
  rw [ambCechD_insert j₀ b hj, h, smul_zero, add_zero]

/-- The cochain `σ ↦ ε(σ ∖ {j₀}) · b (σ ∖ {j₀})` for `j₀ ∈ σ`, zero otherwise. -/
def coneExt (j₀ : J) (b : Finset J → K) : Finset J → K :=
  fun σ => if j₀ ∈ σ then coneSign j₀ (σ.erase j₀) • b (σ.erase j₀) else 0

theorem coneExt_of_mem {j₀ : J} (b : Finset J → K) {σ : Finset J} (h : j₀ ∈ σ) :
    coneExt j₀ b σ = coneSign j₀ (σ.erase j₀) • b (σ.erase j₀) := ite_eq_left h

theorem coneExt_of_not_mem {j₀ : J} (b : Finset J → K) {σ : Finset J} (h : j₀ ∉ σ) :
    coneExt j₀ b σ = 0 := ite_eq_right h

theorem coneExt_mem {j₀ : J} {b : Finset J → K} {A : Finset J → AddSubgroup K}
    (hb : ∀ ρ, b ρ ∈ A (insert j₀ ρ)) (σ : Finset J) : coneExt j₀ b σ ∈ A σ := by
  by_cases h : j₀ ∈ σ
  · rw [coneExt_of_mem b h]
    have h1 : b (σ.erase j₀) ∈ A (insert j₀ (σ.erase j₀)) := hb _
    rw [Finset.insert_erase h] at h1
    exact (A σ).zsmul_mem h1 _
  · rw [coneExt_of_not_mem b h]; exact (A σ).zero_mem

theorem coneExt_eq_zero {j₀ : J} {b : Finset J → K} {U : Finset J} {n : ℕ}
    (hb : ∀ ρ, ¬ (ρ ⊆ U ∧ ρ.card + 1 = n) → b ρ = 0) {σ : Finset J}
    (hσ : ¬ (σ ⊆ insert j₀ U ∧ σ.card = n)) : coneExt j₀ b σ = 0 := by
  by_cases h : j₀ ∈ σ
  · rw [coneExt_of_mem b h, hb (σ.erase j₀) (fun h' => hσ
      ⟨Finset.subset_insert_iff.mpr h'.1, by
        rw [← Finset.card_erase_add_one h]; exact h'.2⟩), smul_zero]
  · exact coneExt_of_not_mem b h

theorem ambCechD_coneExt_of_not_mem {j₀ : J} (b : Finset J → K) {τ : Finset J} (h : j₀ ∉ τ) :
    ambCechD (coneExt j₀ b) τ = 0 := by
  rw [ambCechD_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coneExt_of_not_mem b (fun h' => h (Finset.mem_of_mem_erase h')), smul_zero]

theorem ambCechD_coneExt_insert {j₀ : J} (b : Finset J → K) {ρ : Finset J} (h : j₀ ∉ ρ) :
    ambCechD (coneExt j₀ b) (insert j₀ ρ) = coneSign j₀ ρ • ambCechD b ρ := by
  rw [ambCechD_insert j₀ _ h, coneExt_of_not_mem b h, smul_zero, zero_add]
  congr 1
  refine ambCechD_congr fun i _ => ?_
  have h' : j₀ ∉ ρ.erase i := fun h' => h (Finset.mem_of_mem_erase h')
  change coneSign j₀ (ρ.erase i) • coneExt j₀ b (insert j₀ (ρ.erase i)) = b (ρ.erase i)
  rw [coneExt_of_mem b (Finset.mem_insert_self _ _), Finset.erase_insert h', smul_smul,
    coneSign_sq, one_smul]

/-! ### The cone: exactness -/

theorem ambCechInsert : Spec.AmbCechInsert.{v} := by
  intro K _ J _ U A j₀ p hj hmono hU hsh c hcA hcsupp hcoc
  have hsubV : ∀ {σ : Finset J}, σ ⊆ U → σ ⊆ insert j₀ U :=
    fun h => h.trans (Finset.subset_insert _ _)
  have hjU : ∀ {ρ : Finset J}, ρ ⊆ U → j₀ ∉ ρ := fun h h' => hj (h h')
  obtain ⟨b₁, hb₁A, hb₁supp, hb₁⟩ := hU (fun σ => if σ ⊆ U then c σ else 0)
    (fun σ => by
      by_cases h : σ ⊆ U
      · rw [ite_eq_left h]; exact hcA σ
      · rw [ite_eq_right h]; exact (A σ).zero_mem)
    (fun σ hσ => by
      by_cases h : σ ⊆ U
      · rw [ite_eq_left h]; exact hcsupp σ fun h' => hσ ⟨h, h'.2⟩
      · rw [ite_eq_right h])
    (fun τ hτ => by
      rw [← hcoc τ (hsubV hτ)]
      exact ambCechD_congr fun i _ => ite_eq_left ((Finset.erase_subset _ _).trans hτ))
  have hb₁' : ∀ τ, τ ⊆ U → ambCechD b₁ τ = c τ := fun τ h => (hb₁ τ h).trans (ite_eq_left h)
  have hb₁j : ∀ σ, j₀ ∈ σ → b₁ σ = 0 := fun σ h => hb₁supp σ fun h' => hj (h'.1 h)
  rcases p with _ | q
  · have hb0 : ∀ σ, b₁ σ = 0 := fun σ => hb₁supp σ fun h => Nat.succ_ne_zero _ h.2
    refine ⟨b₁, hb₁A, fun σ _ => hb0 σ, fun τ _ => ?_⟩
    by_cases h : τ ⊆ U
    · exact hb₁' τ h
    · rw [hcsupp τ fun h' => h (by
        rw [Finset.card_eq_zero.mp h'.2]; exact Finset.empty_subset _), ambCechD_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hb0, smul_zero]
  · have hs : ∀ ρ, j₀ ∉ ρ →
        ambCechD b₁ (insert j₀ ρ) = locCechSign j₀ (insert j₀ ρ) • b₁ ρ :=
      fun ρ h => ambCechD_insert_of_vanish h hb₁j
    obtain ⟨b₂, hb₂A, hb₂supp, hb₂⟩ := hsh q rfl
      (fun ρ => if ρ ⊆ U then
        coneSign j₀ ρ • (c (insert j₀ ρ) - ambCechD b₁ (insert j₀ ρ)) else 0)
      (fun ρ => by
        by_cases h : ρ ⊆ U
        · rw [ite_eq_left h, hs ρ (hjU h)]
          exact (A _).zsmul_mem ((A _).sub_mem (hcA _)
            ((A _).zsmul_mem (hmono ρ h (hb₁A ρ)) _)) _
        · rw [ite_eq_right h]; exact (A _).zero_mem)
      (fun ρ hρ => by
        by_cases h : ρ ⊆ U
        · have hc : ρ.card ≠ q := fun h' => hρ ⟨h, h'⟩
          rw [ite_eq_left h, hs ρ (hjU h), hcsupp (insert j₀ ρ) (fun h' => hc (by
              have h2 := h'.2
              rw [Finset.card_insert_of_notMem (hjU h)] at h2
              omega)),
            hb₁supp ρ (fun h' => hc (by have h2 := h'.2; omega)), smul_zero, sub_zero,
            smul_zero]
        · rw [ite_eq_right h])
      (fun τ hτ => by
        rw [ambCechD_congr
            (c' := fun ρ => coneSign j₀ ρ • (c (insert j₀ ρ) - ambCechD b₁ (insert j₀ ρ)))
            (fun i _ => ite_eq_left ((Finset.erase_subset _ _).trans hτ)),
          ambCechD_shift j₀ (fun σ => c σ - ambCechD b₁ σ) (hjU hτ), ambCechD_sub',
          hcoc _ (Finset.insert_subset_insert _ hτ), ambCechD_ambCechD_apply, hb₁' τ hτ,
          sub_self, sub_self, smul_zero, sub_zero, smul_zero])
    refine ⟨fun σ => b₁ σ + coneExt j₀ b₂ σ,
      fun σ => (A σ).add_mem (hb₁A σ) (coneExt_mem hb₂A σ), fun σ hσ => ?_, fun τ hτ => ?_⟩
    · change b₁ σ + coneExt j₀ b₂ σ = 0
      rw [hb₁supp σ fun h => hσ ⟨hsubV h.1, h.2⟩,
        coneExt_eq_zero hb₂supp (fun h => hσ ⟨h.1, by rw [h.2]⟩), add_zero]
    · rw [ambCechD_add']
      by_cases h : j₀ ∈ τ
      · obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, j₀ ∉ ρ ∧ τ = insert j₀ ρ :=
          ⟨τ.erase j₀, Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩
        have hρU : ρ ⊆ U := fun x hx =>
          (Finset.mem_insert.mp (hτ (Finset.mem_insert_of_mem hx))).resolve_left
            fun e => hρ (e ▸ hx)
        rw [ambCechD_coneExt_insert b₂ hρ, hb₂ ρ hρU, ite_eq_left hρU, smul_smul, coneSign_sq,
          one_smul, add_sub_cancel]
      · have hτU : τ ⊆ U := fun x hx =>
          (Finset.mem_insert.mp (hτ hx)).resolve_left fun e => h (e ▸ hx)
        rw [hb₁' τ hτU, ambCechD_coneExt_of_not_mem b₂ h, add_zero]

theorem ambCechErase : Spec.AmbCechErase.{v} := by
  intro K _ J _ U A j₀ p hj hmono hV hsh c hcA hcsupp hcoc
  have hsubV : ∀ {σ : Finset J}, σ ⊆ U → σ ⊆ insert j₀ U :=
    fun h => h.trans (Finset.subset_insert _ _)
  have hjU : ∀ {ρ : Finset J}, ρ ⊆ U → j₀ ∉ ρ := fun h h' => hj (h h')
  have hcj : ∀ σ, j₀ ∈ σ → c σ = 0 := fun σ h => hcsupp σ fun h' => hj (h'.1 h)
  have hs : ∀ ρ, j₀ ∉ ρ →
      ambCechD c (insert j₀ ρ) = locCechSign j₀ (insert j₀ ρ) • c ρ :=
    fun ρ h => ambCechD_insert_of_vanish h hcj
  obtain ⟨b₂, hb₂A, hb₂supp, hb₂⟩ := hsh
    (fun ρ => if ρ ⊆ U then coneSign j₀ ρ • ambCechD c (insert j₀ ρ) else 0)
    (fun ρ => by
      by_cases h : ρ ⊆ U
      · rw [ite_eq_left h, hs ρ (hjU h)]
        exact (A _).zsmul_mem ((A _).zsmul_mem (hmono ρ h (hcA ρ)) _) _
      · rw [ite_eq_right h]; exact (A _).zero_mem)
    (fun ρ hρ => by
      by_cases h : ρ ⊆ U
      · rw [ite_eq_left h, hs ρ (hjU h), hcsupp ρ (fun h' => hρ ⟨h, h'.2⟩), smul_zero, smul_zero]
      · rw [ite_eq_right h])
    (fun τ hτ => by
      rw [ambCechD_congr (c' := fun ρ => coneSign j₀ ρ • ambCechD c (insert j₀ ρ))
          (fun i _ => ite_eq_left ((Finset.erase_subset _ _).trans hτ)),
        ambCechD_shift j₀ (ambCechD c) (hjU hτ), ambCechD_ambCechD_apply, hcoc τ hτ,
        smul_zero, sub_zero, smul_zero])
  obtain ⟨b, hbA, hbsupp, hb⟩ := hV (fun σ => c σ - coneExt j₀ b₂ σ)
    (fun σ => (A σ).sub_mem (hcA σ) (coneExt_mem hb₂A σ))
    (fun σ hσ => by
      rw [hcsupp σ fun h => hσ ⟨hsubV h.1, h.2⟩, coneExt_eq_zero hb₂supp hσ, sub_zero])
    (fun τ hτ => by
      rw [ambCechD_sub']
      by_cases h : j₀ ∈ τ
      · obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, j₀ ∉ ρ ∧ τ = insert j₀ ρ :=
          ⟨τ.erase j₀, Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩
        have hρU : ρ ⊆ U := fun x hx =>
          (Finset.mem_insert.mp (hτ (Finset.mem_insert_of_mem hx))).resolve_left
            fun e => hρ (e ▸ hx)
        rw [ambCechD_coneExt_insert b₂ hρ, hb₂ ρ hρU, ite_eq_left hρU, smul_smul, coneSign_sq,
          one_smul, sub_self]
      · have hτU : τ ⊆ U := fun x hx =>
          (Finset.mem_insert.mp (hτ hx)).resolve_left fun e => h (e ▸ hx)
        rw [hcoc τ hτU, ambCechD_coneExt_of_not_mem b₂ h, sub_zero])
  refine ⟨fun σ => if σ ⊆ U then b σ else 0, fun σ => ?_, fun σ hσ => ?_, fun τ hτ => ?_⟩
  · change (if σ ⊆ U then b σ else 0) ∈ A σ
    by_cases h : σ ⊆ U
    · rw [ite_eq_left h]; exact hbA σ
    · rw [ite_eq_right h]; exact (A σ).zero_mem
  · change (if σ ⊆ U then b σ else 0) = 0
    by_cases h : σ ⊆ U
    · rw [ite_eq_left h]; exact hbsupp σ fun h' => hσ ⟨h, h'.2⟩
    · rw [ite_eq_right h]
  · rw [ambCechD_congr (c' := b) (fun i _ => ite_eq_left ((Finset.erase_subset _ _).trans hτ)),
      hb τ (hsubV hτ), coneExt_of_not_mem b₂ (hjU hτ), sub_zero]

/-! ### Reindexing -/

section Reindex

variable {J' : Type} [LinearOrder J'] {f : J → J'}

theorem locCechSign_image (hf : StrictMono f) (i : J) (σ : Finset J) :
    locCechSign (f i) (σ.image f) = locCechSign i σ := by
  unfold locCechSign
  have h : (σ.image f).filter (· < f i) = (σ.filter (· < i)).image f := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, hf.lt_iff_lt.mp h⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hf h⟩
  rw [h, Finset.card_image_of_injective _ hf.injective]

theorem ambCechD_image (hf : StrictMono f) (c : Finset J' → K) (τ : Finset J) :
    ambCechD c (τ.image f) = ambCechD (fun σ => c (σ.image f)) τ := by
  rw [ambCechD_apply, ambCechD_apply, Finset.sum_image hf.injective.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [locCechSign_image hf, Finset.image_erase hf.injective]

theorem filter_image_mem (hf : StrictMono f) {σ U : Finset J} (h : σ ⊆ U) :
    U.filter (fun i => f i ∈ σ.image f) = σ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, a, ha, e⟩; exact hf.injective e ▸ ha
  · intro hi; exact ⟨h hi, i, hi, rfl⟩

omit [LinearOrder J] in
theorem image_filter_mem {σ' : Finset J'} {U : Finset J} (h : σ' ⊆ U.image f) :
    (U.filter (fun i => f i ∈ σ')).image f = σ' := by
  ext l
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
  · intro hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (h hl)
    exact ⟨a, ⟨ha, hl⟩, rfl⟩

/-- Transport of a cochain on the subsets of `U` to the subsets of `f(U)`. -/
def cechPush (f : J → J') (U : Finset J) (c : Finset J → K) : Finset J' → K :=
  fun σ' => if σ' ⊆ U.image f then c (U.filter (fun i => f i ∈ σ')) else 0

theorem cechPush_image (hf : StrictMono f) {U σ : Finset J} (c : Finset J → K) (h : σ ⊆ U) :
    cechPush f U c (σ.image f) = c σ := by
  unfold cechPush
  rw [ite_eq_left (Finset.image_subset_image h), filter_image_mem hf h]

theorem ambCechD_cechPush (hf : StrictMono f) {U τ : Finset J} (c : Finset J → K)
    (hτ : τ ⊆ U) : ambCechD (cechPush f U c) (τ.image f) = ambCechD c τ := by
  rw [ambCechD_image hf]
  exact ambCechD_congr fun i _ => cechPush_image hf c ((Finset.erase_subset _ _).trans hτ)

omit [LinearOrder J] in
theorem cechPush_mem {U : Finset J} {c : Finset J → K} {A : Finset J' → AddSubgroup K}
    (hc : ∀ σ, c σ ∈ A (σ.image f)) (σ' : Finset J') : cechPush f U c σ' ∈ A σ' := by
  unfold cechPush
  by_cases h : σ' ⊆ U.image f
  · rw [ite_eq_left h]
    have h1 := hc (U.filter fun i => f i ∈ σ')
    rw [image_filter_mem h] at h1
    exact h1
  · rw [ite_eq_right h]; exact (A σ').zero_mem

theorem cechPush_eq_zero (hf : StrictMono f) {U : Finset J} {c : Finset J → K} (P : ℕ → Prop)
    (hc : ∀ σ, ¬ (σ ⊆ U ∧ P σ.card) → c σ = 0) {σ' : Finset J'}
    (hσ' : ¬ (σ' ⊆ U.image f ∧ P σ'.card)) : cechPush f U c σ' = 0 := by
  unfold cechPush
  by_cases h : σ' ⊆ U.image f
  · rw [ite_eq_left h]
    refine hc _ fun h' => hσ' ⟨h, ?_⟩
    have h2 := h'.2
    rw [← Finset.card_image_of_injective _ hf.injective, image_filter_mem h] at h2
    exact h2
  · rw [ite_eq_right h]

theorem ambCechReindex : Spec.AmbCechReindex.{v} := by
  intro K _ J J' _ _ f hf U A p
  have hinj := hf.injective
  constructor
  · intro hE c hcA hcsupp hcoc
    obtain ⟨b', hb'A, hb'supp, hb'⟩ := hE (cechPush f U c) (cechPush_mem hcA)
      (fun σ' hσ' => cechPush_eq_zero hf (fun n => n = p) hcsupp hσ')
      (fun τ' hτ' => by
        rw [← image_filter_mem hτ', ambCechD_cechPush hf c (Finset.filter_subset _ _)]
        exact hcoc _ (Finset.filter_subset _ _))
    refine ⟨fun σ => b' (σ.image f), fun σ => hb'A _,
      fun σ hσ => hb'supp _ fun h => hσ ⟨?_, ?_⟩, fun τ hτ => ?_⟩
    · exact (Finset.image_subset_image_iff hinj).mp h.1
    · rw [← Finset.card_image_of_injective σ hinj]; exact h.2
    · rw [← ambCechD_image hf, hb' _ (Finset.image_subset_image hτ), cechPush_image hf c hτ]
  · intro hE c' hcA hcsupp hcoc
    obtain ⟨b, hbA, hbsupp, hb⟩ := hE (fun σ => c' (σ.image f)) (fun σ => hcA _)
      (fun σ hσ => hcsupp _ fun h => hσ ⟨(Finset.image_subset_image_iff hinj).mp h.1, by
        rw [← Finset.card_image_of_injective σ hinj]; exact h.2⟩)
      (fun τ hτ => by
        rw [← ambCechD_image hf]; exact hcoc _ (Finset.image_subset_image hτ))
    refine ⟨cechPush f U b, cechPush_mem hbA,
      fun σ' hσ' => cechPush_eq_zero hf (fun n => n + 1 = p) hbsupp hσ', fun τ' hτ' => ?_⟩
    rw [← image_filter_mem hτ', ambCechD_cechPush hf b (Finset.filter_subset _ _),
      hb _ (Finset.filter_subset _ _)]

end Reindex

end QHKernels.CechRees

end
