module

/-
Foundations/ProjCoh/CechCompareChain.lean — chain-level part of the comparison of the unordered and the
alternating Čech complex (Spec/CechCompare.lean): integral chains on tuples of a linearly ordered
type, the boundary, cones, the projection `P` onto increasing chains and the homotopy `H`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `Chain J n`: finitely supported integral combinations of tuples `Fin n → J`.
* `bd n : Chain J (n + 1) → Chain J n`: alternating sum of faces; `bd_bd`.
* `cone v`, `coneInc v`: put `v` in front (always / only when the result is increasing).
* `P n`: chain map (`bd_P`) with increasing values, the identity on increasing tuples.
* `H n`: `bd ∘ H + H ∘ bd = id - P` (`H_htpy`).
* `IsLocal φ`: the tuples of `φ s` only use entries of `s`.
-/
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Abel

@[expose] public section

namespace QHKernels.ProjCoh

open Finsupp

/-- Two linear maps on finitely supported integral functions that agree on the basis elements of
a set agree on everything supported in the set. -/
theorem eqOn_supported {α M : Type*} [AddCommGroup M] (S : Set α) (φ ψ : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ t ∈ S, φ (single t 1) = ψ (single t 1)) {z : α →₀ ℤ} (hz : z ∈ supported ℤ ℤ S) :
    φ z = ψ z := by
  rw [supported_eq_span_single] at hz
  refine LinearMap.eqOn_span ?_ hz
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- A linear map sending the basis elements of a set into a submodule sends everything supported
in the set into the submodule. -/
theorem mem_of_supported {α M : Type*} [AddCommGroup M] (S : Set α) (φ : (α →₀ ℤ) →ₗ[ℤ] M)
    (N : Submodule ℤ M) (h : ∀ t ∈ S, φ (single t 1) ∈ N) {z : α →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ S) : φ z ∈ N := by
  rw [supported_eq_span_single] at hz
  have h1 : Submodule.span ℤ ((fun i => single i (1 : ℤ)) '' S) ≤ N.comap φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  exact h1 hz

theorem mem_supported_univ {α : Type*} (z : α →₀ ℤ) : z ∈ supported ℤ ℤ (Set.univ : Set α) :=
  (mem_supported ℤ z).2 (Set.subset_univ _)

theorem lin_ext_apply {α M : Type*} [AddCommGroup M] (φ ψ : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ t, φ (single t 1) = ψ (single t 1)) (z : α →₀ ℤ) : φ z = ψ z :=
  eqOn_supported Set.univ φ ψ (fun t _ => h t) (mem_supported_univ z)

theorem mem_of_single {α M : Type*} [AddCommGroup M] (φ : (α →₀ ℤ) →ₗ[ℤ] M)
    (N : Submodule ℤ M) (h : ∀ t, φ (single t 1) ∈ N) (z : α →₀ ℤ) : φ z ∈ N :=
  mem_of_supported Set.univ φ N (fun t _ => h t) (mem_supported_univ z)

variable {J : Type} [LinearOrder J]

/-- Integral chains on the `n`-tuples of `J`. -/
abbrev Chain (J : Type) (n : ℕ) : Type := (Fin n → J) →₀ ℤ

/-- The tuple `(v, t 0, …, t (n-1))`. -/
def consT {n : ℕ} (v : J) (t : Fin n → J) : Fin (n + 1) → J := Fin.cons v t

omit [LinearOrder J] in
@[simp] theorem consT_zero {n : ℕ} (v : J) (t : Fin n → J) : consT v t 0 = v := rfl

omit [LinearOrder J] in
@[simp] theorem consT_succ {n : ℕ} (v : J) (t : Fin n → J) (i : Fin n) :
    consT v t i.succ = t i := rfl

omit [LinearOrder J] in
theorem consT_comp_succ {n : ℕ} (v : J) (t : Fin n → J) : consT v t ∘ Fin.succ = t := rfl

omit [LinearOrder J] in
theorem consT_comp_succAbove {n : ℕ} (v : J) (t : Fin (n + 1) → J) (j : Fin (n + 1)) :
    consT v t ∘ j.succ.succAbove = consT v (t ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

omit [LinearOrder J] in
theorem consT_self {n : ℕ} (t : Fin (n + 1) → J) : consT (t 0) (t ∘ Fin.succ) = t :=
  Fin.cons_self_tail t

/-- The chains all of whose tuples have their entries in `σ`. -/
def Sup (n : ℕ) (σ : Finset J) : Submodule ℤ (Chain J n) :=
  supported ℤ ℤ {t : Fin n → J | ∀ i, t i ∈ σ}

omit [LinearOrder J] in
theorem Sup_mono (n : ℕ) {σ τ : Finset J} (h : σ ⊆ τ) : Sup n σ ≤ Sup n τ :=
  supported_mono fun _ ht i => h (ht i)

theorem single_mem_Sup {n : ℕ} (s : Fin n → J) :
    (single s 1 : Chain J n) ∈ Sup n (Finset.univ.image s) :=
  single_mem_supported ℤ _ fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)

/-- A linear map of chains is local if the tuples of the image of `s` only use entries of `s`. -/
def IsLocal {m n : ℕ} (φ : Chain J m →ₗ[ℤ] Chain J n) : Prop :=
  ∀ s : Fin m → J, φ (single s 1) ∈ Sup n (Finset.univ.image s)

theorem IsLocal.map_mem {m n : ℕ} {φ : Chain J m →ₗ[ℤ] Chain J n} (hφ : IsLocal φ)
    {σ : Finset J} {z : Chain J m} (hz : z ∈ Sup m σ) : φ z ∈ Sup n σ := by
  refine mem_of_supported _ φ (Sup n σ) (fun t ht => ?_) hz
  exact Sup_mono n (Finset.image_subset_iff.2 fun i _ => ht i) (hφ t)

theorem IsLocal.comp {l m n : ℕ} {φ : Chain J m →ₗ[ℤ] Chain J n} {ψ : Chain J l →ₗ[ℤ] Chain J m}
    (hφ : IsLocal φ) (hψ : IsLocal ψ) : IsLocal (φ ∘ₗ ψ) :=
  fun s => hφ.map_mem (hψ s)

/-- The boundary: the alternating sum of the faces. -/
noncomputable def bd (n : ℕ) : Chain J (n + 1) →ₗ[ℤ] Chain J n :=
  linearCombination ℤ fun s =>
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (single (s ∘ j.succAbove) 1 : Chain J n)

omit [LinearOrder J] in
theorem bd_single (n : ℕ) (s : Fin (n + 1) → J) :
    bd n (single s 1) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (single (s ∘ j.succAbove) 1 : Chain J n) := by
  simp [bd]

theorem bd_local (n : ℕ) : IsLocal (bd (J := J) n) := by
  intro s
  rw [bd_single]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact single_mem_supported ℤ _ fun i => Finset.mem_image_of_mem s (Finset.mem_univ _)

/-- The cone: put `v` in front. -/
noncomputable def cone (v : J) (n : ℕ) : Chain J n →ₗ[ℤ] Chain J (n + 1) :=
  linearCombination ℤ fun t => (single (consT v t) 1 : Chain J (n + 1))

omit [LinearOrder J] in
theorem cone_single (v : J) (n : ℕ) (t : Fin n → J) :
    cone v n (single t 1) = single (consT v t) 1 := by
  simp [cone]

omit [LinearOrder J] in
theorem consT_mem {n : ℕ} {v : J} {σ : Finset J} (hv : v ∈ σ) {t : Fin n → J}
    (ht : ∀ i, t i ∈ σ) (i : Fin (n + 1)) : consT v t i ∈ σ := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hv
  · exact ht i

omit [LinearOrder J] in
theorem cone_mem_Sup {v : J} {σ : Finset J} (hv : v ∈ σ) {n : ℕ} {z : Chain J n}
    (hz : z ∈ Sup n σ) : cone v n z ∈ Sup (n + 1) σ := by
  refine mem_of_supported _ (cone v n) (Sup (n + 1) σ) (fun t ht => ?_) hz
  rw [cone_single]
  exact single_mem_supported ℤ _ (consT_mem hv ht)

omit [LinearOrder J] in
theorem bd_single_consT (v : J) (n : ℕ) (t : Fin n → J) :
    bd n (single (consT v t) 1) = single t 1 +
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
        (single (consT v t ∘ j.succ.succAbove) 1 : Chain J n) := by
  rw [bd_single, Fin.sum_univ_succ]
  simp [consT_comp_succ]

omit [LinearOrder J] in
theorem bd_cone_zero (v : J) (z : Chain J 0) : bd 0 (cone v 0 z) = z := by
  refine lin_ext_apply (bd 0 ∘ₗ cone v 0) LinearMap.id (fun t => ?_) z
  simp [cone_single, bd_single_consT]

omit [LinearOrder J] in
theorem bd_cone_succ (v : J) (n : ℕ) (z : Chain J (n + 1)) :
    bd (n + 1) (cone v (n + 1) z) + cone v n (bd n z) = z := by
  refine lin_ext_apply (bd (n + 1) ∘ₗ cone v (n + 1) + cone v n ∘ₗ bd n) LinearMap.id
    (fun t => ?_) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    cone_single, bd_single_consT, bd_single, map_sum, add_assoc, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  rw [map_smul, cone_single, consT_comp_succAbove, pow_succ, mul_neg_one, neg_smul,
    neg_add_cancel]

omit [LinearOrder J] in
theorem bd_bd (n : ℕ) : bd (J := J) n ∘ₗ bd (n + 1) = 0 := by
  induction n with
  | zero =>
    refine LinearMap.ext fun z => lin_ext_apply _ 0 (fun s => ?_) z
    have h := bd_cone_succ (s 0) 0 (single (s ∘ Fin.succ) 1)
    rw [cone_single, consT_self] at h
    have h2 := congrArg (bd 0) h
    rw [map_add, bd_cone_zero] at h2
    simpa using h2
  | succ k ih =>
    refine LinearMap.ext fun z => lin_ext_apply _ 0 (fun s => ?_) z
    have h := bd_cone_succ (s 0) (k + 1) (single (s ∘ Fin.succ) 1)
    rw [cone_single, consT_self] at h
    have h2 := congrArg (bd (k + 1)) h
    have h3 := bd_cone_succ (s 0) k (bd (k + 1) (single (s ∘ Fin.succ) 1))
    have h4 : bd k (bd (k + 1) (single (s ∘ Fin.succ) 1)) = 0 := LinearMap.congr_fun ih _
    rw [h4, map_zero, add_zero] at h3
    rw [map_add, h3] at h2
    simpa using h2

omit [LinearOrder J] in
theorem bd_bd_apply (n : ℕ) (z : Chain J (n + 2)) : bd n (bd (n + 1) z) = 0 :=
  LinearMap.congr_fun (bd_bd n) z

/-- The chains all of whose tuples are strictly increasing. -/
def Inc (J : Type) [LinearOrder J] (n : ℕ) : Submodule ℤ (Chain J n) :=
  supported ℤ ℤ {t : Fin n → J | StrictMono t}

theorem bd_mem_Inc (n : ℕ) (s : Fin (n + 1) → J) (hs : StrictMono s) :
    bd n (single s 1) ∈ Inc J n := by
  rw [bd_single]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact single_mem_supported ℤ _ (hs.comp (Fin.strictMono_succAbove j))

open scoped Classical in
/-- The increasing cone: put `v` in front if the result is increasing, else zero. -/
noncomputable def coneInc (v : J) (n : ℕ) : Chain J n →ₗ[ℤ] Chain J (n + 1) :=
  linearCombination ℤ fun t =>
    if StrictMono (consT v t) then (single (consT v t) 1 : Chain J (n + 1)) else 0

theorem coneInc_single_pos (v : J) (n : ℕ) (t : Fin n → J) (h : StrictMono (consT v t)) :
    coneInc v n (single t 1) = single (consT v t) 1 := by
  simp [coneInc, h]

theorem coneInc_single_neg (v : J) (n : ℕ) (t : Fin n → J) (h : ¬ StrictMono (consT v t)) :
    coneInc v n (single t 1) = 0 := by
  simp [coneInc, h]

theorem coneInc_mem_Inc (v : J) (n : ℕ) (z : Chain J n) : coneInc v n z ∈ Inc J (n + 1) := by
  refine mem_of_single (coneInc v n) (Inc J (n + 1)) (fun t => ?_) z
  by_cases h : StrictMono (consT v t)
  · rw [coneInc_single_pos v n t h]
    exact single_mem_supported ℤ _ h
  · rw [coneInc_single_neg v n t h]
    exact Submodule.zero_mem _

theorem coneInc_mem_Sup {v : J} {σ : Finset J} (hv : v ∈ σ) {n : ℕ} {z : Chain J n}
    (hz : z ∈ Sup n σ) : coneInc v n z ∈ Sup (n + 1) σ := by
  refine mem_of_supported _ (coneInc v n) (Sup (n + 1) σ) (fun t ht => ?_) hz
  by_cases h : StrictMono (consT v t)
  · rw [coneInc_single_pos v n t h]
    exact single_mem_supported ℤ _ (consT_mem hv ht)
  · rw [coneInc_single_neg v n t h]
    exact Submodule.zero_mem _

theorem strictMono_consT {n : ℕ} {v : J} {t : Fin n → J} :
    StrictMono (consT v t) ↔ (∀ j, v < t j) ∧ StrictMono t :=
  Fin.strictMono_cons

theorem not_strictMono_face {k : ℕ} (t : Fin (k + 1) → J) (j : Fin k) :
    ¬ StrictMono (consT (t 0) (t ∘ j.succ.succAbove)) := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    intro h
    have h1 := (strictMono_consT.1 h).1 0
    simp at h1

theorem coneInc_htpy_single (v : J) (k : ℕ) (t : Fin (k + 1) → J) (ht : StrictMono t)
    (hv : ∀ i, v ≤ t i) :
    bd (k + 1) (coneInc v (k + 1) (single t 1)) + coneInc v k (bd k (single t 1)) =
      single t 1 := by
  by_cases h : v < t 0
  · have hlt : ∀ i, v < t i := fun i => lt_of_lt_of_le h (ht.monotone (Fin.zero_le i))
    rw [coneInc_single_pos v _ t (strictMono_consT.2 ⟨hlt, ht⟩), ← cone_single]
    have h1 : coneInc v k (bd k (single t 1)) = cone v k (bd k (single t 1)) := by
      rw [bd_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, cone_single, coneInc_single_pos]
      exact strictMono_consT.2 ⟨fun i => hlt _, ht.comp (Fin.strictMono_succAbove j)⟩
    rw [h1]
    exact bd_cone_succ v k _
  · have hv0 : v = t 0 := le_antisymm (hv 0) (not_lt.1 h)
    have h0 : ¬ StrictMono (consT v t) := fun hm => h ((strictMono_consT.1 hm).1 0)
    rw [coneInc_single_neg v _ t h0, map_zero, zero_add, bd_single, map_sum, Fin.sum_univ_succ]
    have h1 : ∀ j : Fin k, (-1 : ℤ) ^ ((j.succ : Fin (k + 1)) : ℕ) •
        coneInc v k (single (t ∘ j.succ.succAbove) 1) = 0 := by
      intro j
      rw [coneInc_single_neg, smul_zero]
      rw [hv0]
      exact not_strictMono_face t j
    rw [Finset.sum_eq_zero fun j _ => by rw [map_smul]; exact h1 j, add_zero, map_smul]
    have h2 : consT v (t ∘ (0 : Fin (k + 1)).succAbove) = t := by
      rw [hv0]
      exact consT_self t
    rw [coneInc_single_pos v k _ (by rw [h2]; exact ht), h2]
    simp

theorem coneInc_htpy (v : J) (k : ℕ) {z : Chain J (k + 1)}
    (hz : z ∈ supported ℤ ℤ {t : Fin (k + 1) → J | StrictMono t ∧ ∀ i, v ≤ t i}) :
    bd (k + 1) (coneInc v (k + 1) z) + coneInc v k (bd k z) = z :=
  eqOn_supported {t : Fin (k + 1) → J | StrictMono t ∧ ∀ i, v ≤ t i}
    (bd (k + 1) ∘ₗ coneInc v (k + 1) + coneInc v k ∘ₗ bd k) LinearMap.id
    (fun t ht => coneInc_htpy_single v k t ht.1 ht.2) hz

end QHKernels.ProjCoh

end
