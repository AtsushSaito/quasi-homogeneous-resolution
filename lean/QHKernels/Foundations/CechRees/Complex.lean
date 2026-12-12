module

/-
Foundations/CechRees/Complex.lean — the augmented alternating Čech complex of a module on a family of
elements (Spec/CechRees.lean): restriction maps, `d ∘ d = 0`, and the local-to-global principle
for exactness.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `locCechRes_comp_mk`, `locCechRes_comp`: the restriction maps are the canonical maps and are
  functorial along `σ ⊆ τ ⊆ υ`.
* `locCechSign_mul_erase`: the sign identity behind `d ∘ d = 0`.
* `locCechDSq`, `locCechExactOfLocal`: targets.
-/
public import QHKernels.Spec.CechRees
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe u v w

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]

/-- For `σ ⊆ τ` the powers of `x_σ` act invertibly on `M[1/x_τ]`. -/
theorem isUnit_of_subset {σ τ : Finset J} (h : σ ⊆ τ) (s : Submonoid.powers (∏ i ∈ σ, x i)) :
    IsUnit (algebraMap R (Module.End R (LocCechObj x M τ)) s) := by
  obtain ⟨s, n, rfl⟩ := s
  change IsUnit (algebraMap R (Module.End R (LocCechObj x M τ)) ((∏ i ∈ σ, x i) ^ n))
  rw [map_pow]
  refine IsUnit.pow n ?_
  have h1 : IsUnit (algebraMap R (Module.End R (LocCechObj x M τ)) (∏ i ∈ τ, x i)) :=
    IsLocalizedModule.map_units (S := Submonoid.powers (∏ i ∈ τ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ τ, x i)) M)
      ⟨∏ i ∈ τ, x i, Submonoid.mem_powers _⟩
  rw [show algebraMap R (Module.End R (LocCechObj x M τ)) (∏ i ∈ τ, x i) =
      algebraMap R (Module.End R (LocCechObj x M τ)) (∏ i ∈ τ \ σ, x i) *
        algebraMap R (Module.End R (LocCechObj x M τ)) (∏ i ∈ σ, x i) from by
    rw [← map_mul, Finset.prod_sdiff h]] at h1
  exact ((Algebra.commute_algebraMap_left _ _).isUnit_mul_iff.mp h1).2

theorem locCechRes_of_subset {σ τ : Finset J} (h : σ ⊆ τ) :
    locCechRes x M σ τ = LocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ τ, x i)) M)
      (isUnit_of_subset x M h) := by
  unfold locCechRes
  rw [dite_eq_left_of_eq_true (eq_true (isUnit_of_subset x M h))]

theorem locCechRes_comp_mk {σ τ : Finset J} (h : σ ⊆ τ) :
    (locCechRes x M σ τ).comp (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ τ, x i)) M := by
  rw [locCechRes_of_subset x M h, LocalizedModule.lift_comp]

theorem locCechRes_mk {σ τ : Finset J} (h : σ ⊆ τ) (m : M) :
    locCechRes x M σ τ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ τ, x i)) M m :=
  LinearMap.congr_fun (locCechRes_comp_mk x M h) m

theorem locCechRes_comp {σ τ υ : Finset J} (h1 : σ ⊆ τ) (h2 : τ ⊆ υ) :
    (locCechRes x M τ υ).comp (locCechRes x M σ τ) = locCechRes x M σ υ := by
  refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
    (isUnit_of_subset x M (h1.trans h2)) ?_
  rw [LinearMap.comp_assoc, locCechRes_comp_mk x M h1, locCechRes_comp_mk x M h2,
    locCechRes_comp_mk x M (h1.trans h2)]

theorem locCechRes_comp_apply {σ τ υ : Finset J} (h1 : σ ⊆ τ) (h2 : τ ⊆ υ)
    (z : LocCechObj x M σ) :
    locCechRes x M τ υ (locCechRes x M σ τ z) = locCechRes x M σ υ z :=
  LinearMap.congr_fun (locCechRes_comp x M h1 h2) z

theorem locCechRes_self (σ : Finset J) : locCechRes x M σ σ = LinearMap.id := by
  refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
    (isUnit_of_subset x M (Finset.Subset.refl σ)) ?_
  rw [locCechRes_comp_mk x M (Finset.Subset.refl σ), LinearMap.id_comp]

theorem locCechD_apply (c : LocCechCochain x M) (τ : Finset J) :
    locCechD x M c τ =
      ∑ i ∈ τ, locCechSign i τ • locCechRes x M (τ.erase i) τ (c (τ.erase i)) := by
  simp only [locCechD, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-! ### Signs -/

theorem locCechSign_erase_of_lt {i j : J} {υ : Finset J} (hi : i ∈ υ) (hij : i < j) :
    locCechSign j (υ.erase i) = -locCechSign j υ := by
  unfold locCechSign
  have h1 : (υ.erase i).filter (· < j) = (υ.filter (· < j)).erase i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have h2 : i ∈ υ.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  rw [h1]
  have h3 := Finset.card_erase_add_one h2
  rw [← h3, pow_succ]
  ring

theorem locCechSign_erase_of_not_lt {i j : J} {υ : Finset J} (hij : ¬ i < j) :
    locCechSign j (υ.erase i) = locCechSign j υ := by
  unfold locCechSign
  have h1 : (υ.erase i).filter (· < j) = υ.filter (· < j) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hij (e ▸ h'), h⟩, h'⟩
  rw [h1]

theorem locCechSign_sq (i : J) (υ : Finset J) : locCechSign i υ * locCechSign i υ = 1 := by
  unfold locCechSign
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- The sign identity behind `d ∘ d = 0`. -/
theorem locCechSign_mul_erase {i j : J} {υ : Finset J} (hi : i ∈ υ) (hj : j ∈ υ) (hij : i ≠ j) :
    locCechSign i υ * locCechSign j (υ.erase i) =
      -(locCechSign j υ * locCechSign i (υ.erase j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [locCechSign_erase_of_lt hi h, locCechSign_erase_of_not_lt (not_lt.mpr h.le)]
    ring
  · rw [locCechSign_erase_of_lt hj h, locCechSign_erase_of_not_lt (not_lt.mpr h.le)]
    ring

/-! ### `d ∘ d = 0` -/

theorem zsmul_sum' {A : Type*} [AddCommGroup A] {ι : Type*} (a : ℤ) (s : Finset ι) (f : ι → A) :
    a • ∑ i ∈ s, f i = ∑ i ∈ s, a • f i := Finset.smul_sum

theorem locCechD_locCechD (c : LocCechCochain x M) : locCechD x M (locCechD x M c) = 0 := by
  classical
  funext υ
  rw [locCechD_apply]
  have key : ∀ i ∈ υ, locCechSign i υ •
      locCechRes x M (υ.erase i) υ (locCechD x M c (υ.erase i)) =
      ∑ j ∈ υ, if j ≠ i then (locCechSign i υ * locCechSign j (υ.erase i)) •
        locCechRes x M ((υ.erase i).erase j) υ (c ((υ.erase i).erase j)) else 0 := by
    intro i hi
    rw [locCechD_apply, map_sum, ← Finset.sum_filter]
    refine (zsmul_sum' _ _ _).trans ?_
    have hfilt : υ.filter (fun j => j ≠ i) = υ.erase i := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, smul_smul,
      locCechRes_comp_apply x M (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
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

theorem locCechDSq : LocCechDSq.{u, v} := fun _ _ _ _ x M _ _ c => locCechD_locCechD x M c

/-! ### Local-to-global -/

theorem locCechExactOfLocal : LocCechExactOfLocal.{u, v, w} := by
  intro R _ J _ x M _ _ G A₀ _ ψ p hG hloc c hcG hcp hdc
  let I : Ideal A₀ :=
    { carrier := {a | ∃ b : LocCechCochain x M, (∀ σ, b σ ∈ G σ) ∧
        (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD x M b = ψ a • c}
      zero_mem' := ⟨0, fun σ => (G σ).zero_mem, fun _ _ => rfl, by simp⟩
      add_mem' := by
        rintro a a' ⟨b, hb1, hb2, hb3⟩ ⟨b', hb1', hb2', hb3'⟩
        refine ⟨b + b', fun σ => (G σ).add_mem (hb1 σ) (hb1' σ), fun σ hσ => ?_, ?_⟩
        · rw [Pi.add_apply, hb2 σ hσ, hb2' σ hσ, add_zero]
        · rw [map_add, hb3, hb3', map_add, add_smul]
      smul_mem' := by
        rintro a' a ⟨b, hb1, hb2, hb3⟩
        refine ⟨ψ a' • b, fun σ => hG a' σ _ (hb1 σ), fun σ hσ => ?_, ?_⟩
        · rw [Pi.smul_apply, hb2 σ hσ, smul_zero]
        · rw [map_smul, hb3, smul_smul, smul_eq_mul, map_mul] }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨u, hu, hex⟩ := hloc 𝔪 hmax.isPrime
    obtain ⟨m, b, hb1, hb2, hb3⟩ := hex c hcG hcp hdc
    have hmem : u ^ m ∈ I := ⟨b, hb1, hb2, by rw [hb3, map_pow]⟩
    exact hu (hmax.isPrime.mem_of_pow_mem m (hle hmem))
  have h1 : (1 : A₀) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨b, hb1, hb2, hb3⟩ := h1
  exact ⟨b, hb1, hb2, by rw [hb3, map_one, one_smul]⟩

end QHKernels.CechRees

end
