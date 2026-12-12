module

/-
Foundations/ProjCoh/CechCompare.lean — the unordered and the alternating Čech complex of a system of abelian
groups on the finite subsets of a linearly ordered type are exact in the same degrees
(Spec/CechCompare.lean, `CechTupleIffAlternating`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `ofSet b n`: the unordered cochain with value `b (image s)` on increasing `s`, zero elsewhere.
* `toSet res c`: the alternating cochain with value `c` of the increasing enumeration of `σ`.
* `tuple_ofSet`, `set_toSet`: on increasing tuples the two differentials agree.
* `cechTupleIffAlternating`: the target; uses the homotopy formula `cech_htpy`.
-/
public import QHKernels.Foundations.ProjCoh.CechCompareCochain
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace QHKernels.ProjCoh

open QHKernels.Spec

universe v

variable {J : Type} [LinearOrder J] {F : Finset J → Type v} [∀ σ, AddCommGroup (F σ)]
  (res : ∀ σ τ : Finset J, F σ →+ F τ)

open scoped Classical in
/-- The unordered cochain of an alternating cochain: `b (image s)` on increasing tuples `s`,
zero on the others. -/
noncomputable def ofSet (b : ∀ σ : Finset J, F σ) (n : ℕ) : Coch F n :=
  fun s => if StrictMono s then b (Finset.univ.image s) else 0

/-- The alternating cochain of an unordered cochain on `n`-tuples: on a subset with `n` elements
the value on its increasing enumeration, zero on the other subsets. -/
noncomputable def toSet {n : ℕ} (c : Coch F n) : ∀ σ : Finset J, F σ :=
  fun σ => if h : σ.card = n then
    res (Finset.univ.image (σ.orderEmbOfFin h)) σ (c (σ.orderEmbOfFin h)) else 0

theorem image_face {n : ℕ} (t : Fin (n + 1) → J) (ht : StrictMono t) (j : Fin (n + 1)) :
    Finset.univ.image (t ∘ j.succAbove) = (Finset.univ.image t).erase (t j) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j i (ht.injective h), _, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := j) (fun h => hx (by rw [h]))
    exact ⟨z, rfl⟩

theorem sum_sign {M : Type*} [AddCommGroup M] {n : ℕ} (t : Fin n → J) (ht : StrictMono t)
    (g : J → M) :
    ∑ i ∈ Finset.univ.image t, (-1 : ℤ) ^ ((Finset.univ.image t).filter (· < i)).card • g i =
      ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • g (t j) := by
  rw [Finset.sum_image (fun a _ b _ h => ht.injective h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((Finset.univ.image t).filter (· < t j)).card = j := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ ht.injective]
    have h1 : Finset.univ.filter (fun a => t a < t j) = Finset.Iio j := by
      ext a
      simp [ht.lt_iff_lt]
    rw [h1, Fin.card_Iio]
  rw [h]

omit [LinearOrder J] in
theorem sres_congr (b : ∀ σ : Finset J, F σ) (τ : Finset J) {ρ ρ' : Finset J} (h : ρ = ρ') :
    res ρ τ (b ρ) = res ρ' τ (b ρ') := by
  subst h
  rfl

theorem val_congr {n : ℕ} (c : Coch F n) (τ : Finset J) {s s' : Fin n → J} (h : s = s') :
    res (Finset.univ.image s) τ (c s) = res (Finset.univ.image s') τ (c s') := by
  subst h
  rfl

/-- On increasing tuples the unordered differential of `ofSet b` is the alternating
differential of `b`. -/
theorem tuple_ofSet (b : ∀ σ : Finset J, F σ) {n : ℕ} (t : Fin (n + 2) → J)
    (ht : StrictMono t) :
    tupleCechD res (ofSet b (n + 1)) t = setCechD res b (Finset.univ.image t) := by
  have h0 := sum_sign t ht (fun i => res ((Finset.univ.image t).erase i)
    (Finset.univ.image t) (b ((Finset.univ.image t).erase i)))
  refine Eq.trans ?_ h0.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : StrictMono (t ∘ j.succAbove) := ht.comp (Fin.strictMono_succAbove j)
  have h : ofSet b (n + 1) (t ∘ j.succAbove) = b (Finset.univ.image (t ∘ j.succAbove)) :=
    ite_eq_left hm
  rw [h, sres_congr res b _ (image_face t ht j)]

theorem toSet_apply {n : ℕ} (c : Coch F n) (u : Fin n → J) (hu : StrictMono u) {ρ : Finset J}
    (hρ : Finset.univ.image u = ρ) : toSet res c ρ = res (Finset.univ.image u) ρ (c u) := by
  subst hρ
  have h : (Finset.univ.image u).card = n := by
    rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]
  have he : ⇑((Finset.univ.image u).orderEmbOfFin h) = u :=
    (Finset.orderEmbOfFin_unique h (fun x => Finset.mem_image_of_mem u (Finset.mem_univ x))
      hu).symm
  unfold toSet
  rw [dite_eq_left h]
  exact val_congr res c _ he

theorem toSet_eq_zero {n : ℕ} (c : Coch F n) {σ : Finset J} (h : σ.card ≠ n) :
    toSet res c σ = 0 :=
  dite_eq_right h

theorem set_toSet_eq_zero {n : ℕ} (c : Coch F (n + 1)) {σ : Finset J} (h : σ.card ≠ n + 2) :
    setCechD res (toSet res c) σ = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [toSet_eq_zero, map_zero, smul_zero]
  rw [Finset.card_erase_of_mem hi]
  have h1 := Finset.card_pos.2 ⟨i, hi⟩
  omega

section Hyp

variable (hid : ∀ σ, res σ σ = AddMonoidHom.id (F σ))
  (hcomp : ∀ σ τ υ : Finset J, σ ⊆ τ → τ ⊆ υ → (res τ υ).comp (res σ τ) = res σ υ)

include hcomp in
/-- On the image of an increasing tuple the alternating differential of `toSet c` is the
unordered differential of `c`. -/
theorem set_toSet {n : ℕ} (c : Coch F (n + 1)) (t : Fin (n + 2) → J) (ht : StrictMono t) :
    setCechD res (toSet res c) (Finset.univ.image t) = tupleCechD res c t := by
  have h0 := sum_sign t ht (fun i => res ((Finset.univ.image t).erase i)
    (Finset.univ.image t) (toSet res c ((Finset.univ.image t).erase i)))
  refine h0.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : StrictMono (t ∘ j.succAbove) := ht.comp (Fin.strictMono_succAbove j)
  have hi := image_face t ht j
  rw [toSet_apply res c _ hm hi,
    res_res res hcomp (Finset.subset_of_eq hi) (Finset.erase_subset _ _)]

include hid hcomp in
theorem set_toSet_of_image {n : ℕ} (c : Coch F (n + 1)) (t : Fin (n + 2) → J)
    (ht : StrictMono t) {τ : Finset J} (hτ : Finset.univ.image t = τ) :
    setCechD res (toSet res c) τ = res (Finset.univ.image t) τ (tupleCechD res c t) := by
  subst hτ
  rw [set_toSet res hcomp c t ht, hid]
  rfl

include hid hcomp in
theorem tuple_of_set (p : ℕ) (hS : SetCechExactAt res (p + 2)) : TupleCechExactAt res p := by
  intro c hc
  have ha : setCechD res (toSet res c) = 0 := by
    funext τ
    by_cases h : τ.card = p + 1 + 2
    · rw [set_toSet_of_image res hid hcomp c _ (τ.orderEmbOfFin h).strictMono
        (Finset.image_orderEmbOfFin_univ τ h), hc]
      simp
    · exact set_toSet_eq_zero res c h
  obtain ⟨b, _, hb⟩ := hS (toSet res c) (fun σ hσ => toSet_eq_zero res c hσ) ha
  have hvan : ∀ s, StrictMono s → (c - tupleCechD res (ofSet b (p + 1))) s = 0 := by
    intro s hs
    rw [Pi.sub_apply, tuple_ofSet res b s hs, hb, toSet_apply res c s hs rfl, hid]
    simp
  have hcoc : tupleCechD res (c - tupleCechD res (ofSet b (p + 1))) = 0 := by
    rw [tuple_sub, hc, tuple_tuple res hcomp, sub_zero]
  have h := cech_htpy res hid hcomp (c - tupleCechD res (ofSet b (p + 1)))
  rw [pull_P_eq_zero res _ hvan, hcoc, pull_zero_right, sub_zero, add_zero] at h
  refine ⟨ofSet b (p + 1) + pull res (H (p + 1)) (c - tupleCechD res (ofSet b (p + 1))), ?_⟩
  rw [tuple_add, ← h]
  abel

include hid hcomp in
theorem set_of_tuple (p : ℕ) (hT : TupleCechExactAt res p) : SetCechExactAt res (p + 2) := by
  intro a hsupp ha
  have hda : ∀ t, StrictMono t → tupleCechD res (ofSet a (p + 2)) t = 0 := by
    intro t ht
    rw [tuple_ofSet res a t ht, ha]
    rfl
  have hc : tupleCechD res (pull res (P (p + 2)) (ofSet a (p + 2))) = 0 := by
    rw [tuple_pull_P res hcomp, pull_P_eq_zero res _ hda]
  obtain ⟨u, hu⟩ := hT _ hc
  refine ⟨toSet res u, fun σ hσ => toSet_eq_zero res u (by omega), ?_⟩
  funext τ
  by_cases h : τ.card = p + 2
  · have hm := (τ.orderEmbOfFin h).strictMono
    have hi := Finset.image_orderEmbOfFin_univ τ h
    have h1 : ofSet a (p + 2) (τ.orderEmbOfFin h) =
        a (Finset.univ.image (τ.orderEmbOfFin h)) := ite_eq_left hm
    rw [set_toSet_of_image res hid hcomp u _ hm hi, hu, pull_P_apply res hid _ _ hm, h1,
      sres_congr res a τ hi, hid]
    rfl
  · rw [set_toSet_eq_zero res u h, hsupp τ h]

end Hyp

/-- Unordered versus alternating Čech complex: exactness in the same degrees. -/
theorem cechTupleIffAlternating : Spec.CechTupleIffAlternating.{v} := by
  intro J _ F _ res hid hcomp p
  exact ⟨set_of_tuple res hid hcomp p, tuple_of_set res hid hcomp p⟩

end QHKernels.ProjCoh

end
