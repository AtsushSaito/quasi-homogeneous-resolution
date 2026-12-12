module

/-
Foundations/ProjCoh/CechCompareCochain.lean — cochain-level part of the comparison of the unordered and the
alternating Čech complex (Spec/CechCompare.lean): evaluation of an unordered cochain on a chain,
pull-back of cochains along local chain maps, and the homotopy formula for cochains.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `ev res σ c z`: the value in `F σ` of the cochain `c` on the chain `z`.
* `pull res φ c`: the cochain `s ↦ ev (image s) c (φ s)`; `pull_comp` for local maps.
* `tuple_eq_pull`: `tupleCechD` is the pull-back along the boundary.
* `cech_htpy`: `c - P^* c = d (H^* c) + H^* (d c)`.
-/
public import QHKernels.Spec.CechCompare
public import QHKernels.Foundations.ProjCoh.CechCompareHtpy

@[expose] public section

namespace QHKernels.ProjCoh

open QHKernels.Spec Finsupp

universe v

variable {J : Type} [LinearOrder J] {F : Finset J → Type v} [∀ σ, AddCommGroup (F σ)]
  (res : ∀ σ τ : Finset J, F σ →+ F τ)

/-- Unordered cochains on the `n`-tuples. -/
abbrev Coch (F : Finset J → Type v) (n : ℕ) : Type v :=
  ∀ s : Fin n → J, F (Finset.univ.image s)

/-- The value in `F σ` of a cochain on a chain. -/
noncomputable def ev {n : ℕ} (σ : Finset J) (c : Coch F n) : Chain J n →ₗ[ℤ] F σ :=
  linearCombination ℤ fun t => res (Finset.univ.image t) σ (c t)

theorem ev_single {n : ℕ} (σ : Finset J) (c : Coch F n) (t : Fin n → J) :
    ev res σ c (single t 1) = res (Finset.univ.image t) σ (c t) := by
  simp [ev]

/-- The pull-back of a cochain along a linear map of chains. -/
noncomputable def pull {m n : ℕ} (φ : Chain J m →ₗ[ℤ] Chain J n) (c : Coch F n) : Coch F m :=
  fun s => ev res (Finset.univ.image s) c (φ (single s 1))

theorem ev_add {n : ℕ} (σ : Finset J) (c c' : Coch F n) (z : Chain J n) :
    ev res σ (c + c') z = ev res σ c z + ev res σ c' z := by
  refine lin_ext_apply (ev res σ (c + c')) (ev res σ c + ev res σ c') (fun t => ?_) z
  simp [ev_single]

theorem ev_sub {n : ℕ} (σ : Finset J) (c c' : Coch F n) (z : Chain J n) :
    ev res σ (c - c') z = ev res σ c z - ev res σ c' z := by
  refine lin_ext_apply (ev res σ (c - c')) (ev res σ c - ev res σ c') (fun t => ?_) z
  simp [ev_single]

theorem ev_eq_zero {n : ℕ} (σ : Finset J) (c : Coch F n) (S : Set (Fin n → J))
    (h : ∀ t ∈ S, c t = 0) {z : Chain J n} (hz : z ∈ supported ℤ ℤ S) : ev res σ c z = 0 := by
  refine eqOn_supported S (ev res σ c) 0 (fun t ht => ?_) hz
  simp [ev_single, h t ht]

theorem pull_add_right {m n : ℕ} (φ : Chain J m →ₗ[ℤ] Chain J n) (c c' : Coch F n) :
    pull res φ (c + c') = pull res φ c + pull res φ c' :=
  funext fun _ => ev_add res _ c c' _

theorem pull_sub_right {m n : ℕ} (φ : Chain J m →ₗ[ℤ] Chain J n) (c c' : Coch F n) :
    pull res φ (c - c') = pull res φ c - pull res φ c' :=
  funext fun _ => ev_sub res _ c c' _

theorem pull_zero_right {m n : ℕ} (φ : Chain J m →ₗ[ℤ] Chain J n) :
    pull res φ (0 : Coch F n) = 0 :=
  funext fun _ => ev_eq_zero res _ 0 Set.univ (fun _ _ => rfl) (mem_supported_univ _)

theorem pull_add {m n : ℕ} (φ ψ : Chain J m →ₗ[ℤ] Chain J n) (c : Coch F n) :
    pull res (φ + ψ) c = pull res φ c + pull res ψ c := by
  funext s
  simp [pull]

theorem pull_sub {m n : ℕ} (φ ψ : Chain J m →ₗ[ℤ] Chain J n) (c : Coch F n) :
    pull res (φ - ψ) c = pull res φ c - pull res ψ c := by
  funext s
  simp [pull]

theorem pull_zero {m n : ℕ} (c : Coch F n) :
    pull res (0 : Chain J m →ₗ[ℤ] Chain J n) c = 0 := by
  funext s
  simp [pull]

section Hyp

variable (hid : ∀ σ, res σ σ = AddMonoidHom.id (F σ))
  (hcomp : ∀ σ τ υ : Finset J, σ ⊆ τ → τ ⊆ υ → (res τ υ).comp (res σ τ) = res σ υ)

include hid in
theorem pull_id {n : ℕ} (c : Coch F n) : pull res LinearMap.id c = c := by
  funext s
  simp [pull, ev_single, hid]

omit [LinearOrder J] in
include hcomp in
theorem res_res {σ τ υ : Finset J} (h1 : σ ⊆ τ) (h2 : τ ⊆ υ) (x : F σ) :
    res τ υ (res σ τ x) = res σ υ x :=
  DFunLike.congr_fun (hcomp σ τ υ h1 h2) x

include hcomp in
theorem res_ev {n : ℕ} {τ σ : Finset J} (h : τ ⊆ σ) (c : Coch F n) {z : Chain J n}
    (hz : z ∈ Sup n τ) : res τ σ (ev res τ c z) = ev res σ c z := by
  refine eqOn_supported _ ((res τ σ).toIntLinearMap ∘ₗ ev res τ c) (ev res σ c) (fun t ht => ?_) hz
  rw [LinearMap.comp_apply, ev_single, ev_single]
  exact res_res res hcomp (Finset.image_subset_iff.2 fun i _ => ht i) h _

include hcomp in
theorem ev_map {m n : ℕ} {φ : Chain J m →ₗ[ℤ] Chain J n} (hφ : IsLocal φ) (c : Coch F n)
    {σ : Finset J} {z : Chain J m} (hz : z ∈ Sup m σ) :
    ev res σ c (φ z) = ev res σ (pull res φ c) z := by
  refine eqOn_supported _ (ev res σ c ∘ₗ φ) (ev res σ (pull res φ c)) (fun s hs => ?_) hz
  rw [LinearMap.comp_apply, ev_single]
  exact (res_ev res hcomp (Finset.image_subset_iff.2 fun i _ => hs i) c (hφ s)).symm

include hcomp in
theorem pull_comp {l m n : ℕ} {φ : Chain J m →ₗ[ℤ] Chain J n} {ψ : Chain J l →ₗ[ℤ] Chain J m}
    (hφ : IsLocal φ) (hψ : IsLocal ψ) (c : Coch F n) :
    pull res (φ ∘ₗ ψ) c = pull res ψ (pull res φ c) :=
  funext fun s => ev_map res hcomp hφ c (hψ s)

end Hyp

theorem tuple_eq_pull {p : ℕ} (c : Coch F (p + 1)) :
    tupleCechD res c = pull res (bd (p + 1)) c := by
  funext t
  change ∑ j, _ = ev res _ c (bd (p + 1) (single t 1))
  rw [bd_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ev_single]

theorem tuple_add {p : ℕ} (c c' : Coch F (p + 1)) :
    tupleCechD res (c + c') = tupleCechD res c + tupleCechD res c' := by
  rw [tuple_eq_pull, tuple_eq_pull, tuple_eq_pull, pull_add_right]

theorem tuple_sub {p : ℕ} (c c' : Coch F (p + 1)) :
    tupleCechD res (c - c') = tupleCechD res c - tupleCechD res c' := by
  rw [tuple_eq_pull, tuple_eq_pull, tuple_eq_pull, pull_sub_right]

section Hyp

variable (hid : ∀ σ, res σ σ = AddMonoidHom.id (F σ))
  (hcomp : ∀ σ τ υ : Finset J, σ ⊆ τ → τ ⊆ υ → (res τ υ).comp (res σ τ) = res σ υ)

include hcomp in
theorem tuple_tuple {p : ℕ} (c : Coch F (p + 1)) :
    tupleCechD res (tupleCechD res c) = 0 := by
  rw [tuple_eq_pull, tuple_eq_pull, ← pull_comp res hcomp (bd_local _) (bd_local _), bd_bd,
    pull_zero]

include hcomp in
theorem tuple_pull_P {p : ℕ} (c : Coch F (p + 2)) :
    tupleCechD res (pull res (P (p + 2)) c) = pull res (P (p + 3)) (tupleCechD res c) := by
  rw [tuple_eq_pull, tuple_eq_pull, ← pull_comp res hcomp (P_local _) (bd_local _),
    ← pull_comp res hcomp (bd_local _) (P_local _)]
  congr 1
  exact LinearMap.ext fun z => (bd_P (p + 2) z).symm

include hid in
theorem pull_P_apply {n : ℕ} (c : Coch F n) (s : Fin n → J) (hs : StrictMono s) :
    pull res (P n) c s = c s := by
  simp [pull, P_single_pos n s hs, ev_single, hid]

theorem pull_P_eq_zero {n : ℕ} (c : Coch F n) (h : ∀ s, StrictMono s → c s = 0) :
    pull res (P n) c = 0 :=
  funext fun _ => ev_eq_zero res _ c {t | StrictMono t} h (P_mem_Inc n _)

include hid hcomp in
/-- The homotopy formula for unordered cochains. -/
theorem cech_htpy {p : ℕ} (c : Coch F (p + 2)) :
    c - pull res (P (p + 2)) c =
      tupleCechD res (pull res (H (p + 1)) c) + pull res (H (p + 2)) (tupleCechD res c) := by
  have h : bd (J := J) (p + 2) ∘ₗ H (p + 2) + H (p + 1) ∘ₗ bd (p + 1) =
      LinearMap.id - P (p + 2) := LinearMap.ext fun z => H_htpy (p + 1) z
  have h1 := congrArg (fun φ => pull res φ c) h
  simp only [pull_add, pull_sub, pull_id res hid] at h1
  rw [pull_comp res hcomp (bd_local _) (H_local _), pull_comp res hcomp (H_local _) (bd_local _),
    ← tuple_eq_pull, ← tuple_eq_pull] at h1
  rw [← h1]
  abel

end Hyp

end QHKernels.ProjCoh

end
