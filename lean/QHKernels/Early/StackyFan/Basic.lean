module

/-
Early/StackyFan/Basic.lean — tools for the proofs about stacky fans (tasks T033, T045): linear
independence in sum form, uniqueness of coefficients, cones under positive rescaling of rays,
and consequences of well-formedness.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Early.StackyFan
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

/-- Linear independence of a finite set of lattice vectors, in sum form. -/
def LI (c : Finset (Lat n)) : Prop :=
  ∀ a : Lat n → ℚ, ∑ ρ ∈ c, a ρ • toQ ρ = 0 → ∀ ρ ∈ c, a ρ = 0

theorem li_iff (c : Finset (Lat n)) :
    (LinearIndependent ℚ fun ρ : {ρ // ρ ∈ c} => toQ ρ.1) ↔ LI c := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a ha ρ hρ
    have h1 := h (fun i => a i.1) (by
      rw [← ha]
      exact Finset.sum_coe_sort c fun ρ => a ρ • toQ ρ)
    exact h1 ⟨ρ, hρ⟩
  · intro h g hg i
    have h1 := h (fun ρ => if hρ : ρ ∈ c then g ⟨ρ, hρ⟩ else 0) (by
      rw [← hg, ← Finset.sum_coe_sort c]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.2]) i.1 i.2
    simpa using h1

theorem li_unique {c : Finset (Lat n)} (hc : LI c) {a b : Lat n → ℚ}
    (h : ∑ ρ ∈ c, a ρ • toQ ρ = ∑ ρ ∈ c, b ρ • toQ ρ) : ∀ ρ ∈ c, a ρ = b ρ := by
  intro ρ hρ
  have := hc (fun ρ => a ρ - b ρ) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h, sub_self]) ρ hρ
  exact sub_eq_zero.mp this

/-- Extending a coefficient function by zero. -/
theorem sum_extend {s c : Finset (Lat n)} (h : s ⊆ c) (a : Lat n → ℚ) :
    ∑ ρ ∈ s, a ρ • toQ ρ = ∑ ρ ∈ c, (if ρ ∈ s then a ρ else 0) • toQ ρ := by
  classical
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun ρ hρ => by rw [ite_eq_left hρ]
  · intro ρ _ hρ
    rw [ite_eq_right hρ, zero_smul]

theorem li_subset {s c : Finset (Lat n)} (hc : LI c) (h : s ⊆ c) : LI s := by
  classical
  intro a ha ρ hρ
  have := hc (fun ρ => if ρ ∈ s then a ρ else 0) (by rw [← sum_extend h, ha]) ρ (h hρ)
  simpa [hρ] using this

theorem sum_single_coef {c : Finset (Lat n)} {ρ : Lat n} (hρ : ρ ∈ c) (p : ℚ) :
    ∑ τ ∈ c, (if τ = ρ then p else 0) • toQ τ = p • toQ ρ := by
  classical
  simp [ite_smul, hρ]

theorem toQ_eq_zero {v : Lat n} (h : toQ v = 0) : v = 0 :=
  toQ_injective (h.trans toQ_zero.symm)

theorem li_ne_zero {c : Finset (Lat n)} (hc : LI c) {ρ : Lat n} (hρ : ρ ∈ c) : ρ ≠ 0 := by
  classical
  intro h0
  have := hc (fun τ => if τ = ρ then 1 else 0) (by
    rw [sum_single_coef hρ, h0, toQ_zero, smul_zero]) ρ hρ
  simp at this

/-- Two vectors of a linearly independent set on the same line are equal. -/
theorem li_parallel {c : Finset (Lat n)} (hc : LI c) {ρ ρ' : Lat n} (hρ : ρ ∈ c) (hρ' : ρ' ∈ c)
    {p q : ℚ} (hp : p ≠ 0) (h : p • toQ ρ = q • toQ ρ') : ρ = ρ' := by
  classical
  by_contra hne
  have := hc (fun τ => (if τ = ρ then p else 0) - (if τ = ρ' then q else 0)) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sum_single_coef hρ, sum_single_coef hρ', h, sub_self]) ρ hρ
  simp only [ite_true, ite_eq_right hne, sub_zero] at this
  exact hp this

theorem coneQ_mono {s t : Finset (Lat n)} (h : s ⊆ t) : coneQ s ⊆ coneQ t := by
  classical
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun ρ => if ρ ∈ s then a ρ else 0, fun ρ _ => ?_, sum_extend h a⟩
  dsimp only
  split_ifs with hρ
  · exact ha ρ hρ
  · exact le_refl _

/-- A non-negative combination of the vectors of `c` lies in the cone of every set containing
the support of the coefficients. -/
theorem mem_coneQ_of_support {c S : Finset (Lat n)} {a : Lat n → ℚ} (ha : ∀ τ ∈ c, 0 ≤ a τ)
    (hS : ∀ τ ∈ c, a τ ≠ 0 → τ ∈ S) : ∑ τ ∈ c, a τ • toQ τ ∈ coneQ S := by
  classical
  have h1 : ∑ τ ∈ c, a τ • toQ τ = ∑ τ ∈ c ∩ S, a τ • toQ τ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro τ hτ hτ'
    have : a τ = 0 := by
      by_contra h0
      exact hτ' (Finset.mem_inter.mpr ⟨hτ, hS τ hτ h0⟩)
    rw [this, zero_smul]
  rw [h1]
  exact coneQ_mono Finset.inter_subset_right
    ⟨a, fun τ hτ => ha τ (Finset.mem_inter.mp hτ).1, rfl⟩

theorem toQ_add (v w : Lat n) : toQ (v + w) = toQ v + toQ w := by
  funext i
  simp [toQ]

theorem toQ_sum (s : Finset (Lat n)) (f : Lat n → Lat n) :
    toQ (∑ τ ∈ s, f τ) = ∑ τ ∈ s, toQ (f τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toQ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toQ_add, ih]

theorem toQ_nsmul (d : ℕ) (v : Lat n) : toQ (d • v) = (d : ℚ) • toQ v := by
  funext i
  simp [toQ]

theorem toQ_sub (v w : Lat n) : toQ (v - w) = toQ v - toQ w := by
  funext i
  simp [toQ]

theorem toQ_zsmul (d : ℤ) (v : Lat n) : toQ (d • v) = (d : ℚ) • toQ v := by
  funext i
  simp [toQ]

/-! ### Positive rescaling of the vectors of a cone -/

section Rescale

variable {c : Finset (Lat n)} {h : Lat n → Lat n} {q : Lat n → ℚ}

theorem resc_injOn (hc : LI c) (hq : ∀ ρ ∈ c, toQ (h ρ) = q ρ • toQ ρ)
    (hpos : ∀ ρ ∈ c, 0 < q ρ) : Set.InjOn h (c : Set (Lat n)) := by
  intro ρ hρ ρ' hρ' e
  have e' : q ρ • toQ ρ = q ρ' • toQ ρ' := by rw [← hq ρ hρ, ← hq ρ' hρ', e]
  exact li_parallel hc hρ hρ' (hpos ρ hρ).ne' e'

theorem resc_sum (hc : LI c) (hq : ∀ ρ ∈ c, toQ (h ρ) = q ρ • toQ ρ)
    (hpos : ∀ ρ ∈ c, 0 < q ρ) (a : Lat n → ℚ) :
    ∑ w ∈ c.image h, a w • toQ w = ∑ ρ ∈ c, (a (h ρ) * q ρ) • toQ ρ := by
  classical
  rw [Finset.sum_image (resc_injOn hc hq hpos)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hq ρ hρ, smul_smul]

theorem resc_li (hc : LI c) (hq : ∀ ρ ∈ c, toQ (h ρ) = q ρ • toQ ρ)
    (hpos : ∀ ρ ∈ c, 0 < q ρ) : LI (c.image h) := by
  classical
  intro a ha w hw
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
  rw [resc_sum hc hq hpos] at ha
  have := hc _ ha ρ hρ
  exact (mul_eq_zero.mp this).resolve_right (hpos ρ hρ).ne'

theorem resc_coneQ (hc : LI c) (hq : ∀ ρ ∈ c, toQ (h ρ) = q ρ • toQ ρ)
    (hpos : ∀ ρ ∈ c, 0 < q ρ) : coneQ (c.image h) = coneQ c := by
  classical
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [resc_sum hc hq hpos]
    exact ⟨fun ρ => a (h ρ) * q ρ, fun ρ hρ =>
      mul_nonneg (ha _ (Finset.mem_image_of_mem h hρ)) (hpos ρ hρ).le, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    have hinv := (resc_injOn hc hq hpos).leftInvOn_invFunOn
    refine ⟨fun w => b (Function.invFunOn h c w) / q (Function.invFunOn h c w), ?_, ?_⟩
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      show 0 ≤ b (Function.invFunOn h c (h ρ)) / q (Function.invFunOn h c (h ρ))
      rw [hinv hρ]
      exact div_nonneg (hb ρ hρ) (hpos ρ hρ).le
    · rw [resc_sum hc hq hpos]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      show _ = (b (Function.invFunOn h c (h ρ)) / q (Function.invFunOn h c (h ρ)) * q ρ) • toQ ρ
      rw [hinv hρ, div_mul_cancel₀ _ (hpos ρ hρ).ne']

end Rescale

/-! ### Consequences of well-formedness -/

theorem wf_li {F : StackyFan n} (hF : F.IsStackyFan) {c : Finset (Lat n)}
    (hc : c ∈ F.cones) : LI c :=
  (li_iff c).mp (hF.1 c hc)

/-- In a well-formed fan a point of two cones has the same coefficients in both, and they vanish
outside the common rays. -/
theorem wf_agree {F : StackyFan n} (hF : F.IsStackyFan) {c₁ c₂ : Finset (Lat n)}
    (h₁ : c₁ ∈ F.cones) (h₂ : c₂ ∈ F.cones) {a b : Lat n → ℚ} (ha : ∀ τ ∈ c₁, 0 ≤ a τ)
    (hb : ∀ τ ∈ c₂, 0 ≤ b τ) (h : ∑ τ ∈ c₁, a τ • toQ τ = ∑ τ ∈ c₂, b τ • toQ τ) :
    (∀ τ ∈ c₁, τ ∉ c₂ → a τ = 0) ∧ (∀ τ ∈ c₁, τ ∈ c₂ → a τ = b τ) := by
  classical
  have hx : ∑ τ ∈ c₁, a τ • toQ τ ∈ coneQ c₁ ∩ coneQ c₂ := ⟨⟨a, ha, rfl⟩, ⟨b, hb, h⟩⟩
  obtain ⟨e, _, he⟩ := hF.2 c₁ h₁ c₂ h₂ hx
  have e1 := li_unique (wf_li hF h₁) (he.trans (sum_extend Finset.inter_subset_left e))
  have e2 := li_unique (wf_li hF h₂)
    ((h.symm.trans he).trans (sum_extend Finset.inter_subset_right e))
  refine ⟨fun τ hτ hτ' => ?_, fun τ hτ hτ' => ?_⟩
  · rw [e1 τ hτ, ite_eq_right fun hmem => hτ' (Finset.mem_inter.mp hmem).2]
  · rw [e1 τ hτ, e2 τ hτ']

end QHKernels

end
