module

/-
Early/StackyFan/Box.lean — task T045: the half-open parallelotope of a linearly independent set of
lattice vectors has finitely many lattice points, and replacing one vector `u₀` by a lattice
vector `p` whose `u₀`-coordinate is positive and at most that of some lattice point of the
parallelotope strictly decreases the number of lattice points.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Early.StackyFan.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Abel

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

/-- The lattice points of the half-open parallelotope spanned by the vectors of `U`. -/
def box (U : Finset (Lat n)) : Set (Lat n) :=
  {x | ∃ a : Lat n → ℚ, (∀ u ∈ U, 0 ≤ a u ∧ a u < 1) ∧ toQ x = ∑ u ∈ U, a u • toQ u}

theorem boxPoints_eq (σ : Finset (Lat n)) : boxPoints σ = box (σ.image primPart) := rfl

theorem mult_eq_ncard (σ : Finset (Lat n)) : mult σ = (box (σ.image primPart)).ncard :=
  Nat.card_coe_set_eq _

theorem box_finite (U : Finset (Lat n)) : (box U).Finite := by
  refine (Set.finite_Icc (fun i => -∑ u ∈ U, |u i|) (fun i => ∑ u ∈ U, |u i|)).subset ?_
  rintro x ⟨a, ha, hx⟩
  have hxi : ∀ i, (x i : ℚ) = ∑ u ∈ U, a u * (u i : ℚ) := by
    intro i
    have := congrFun hx i
    simpa [toQ, Finset.sum_apply] using this
  have hb : ∀ i, ∀ u ∈ U, -((|u i| : ℤ) : ℚ) ≤ a u * (u i : ℚ) ∧
      a u * (u i : ℚ) ≤ ((|u i| : ℤ) : ℚ) := by
    intro i u hu
    obtain ⟨h0, h1⟩ := ha u hu
    have habs : |a u * (u i : ℚ)| ≤ |(u i : ℚ)| := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1.le
    rw [Int.cast_abs]
    exact abs_le.mp habs
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro i
    have h : ((-∑ u ∈ U, |u i| : ℤ) : ℚ) ≤ (x i : ℚ) := by
      rw [hxi i]
      push_cast
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun u hu => by simpa using (hb i u hu).1
    exact_mod_cast h
  · intro i
    have h : (x i : ℚ) ≤ ((∑ u ∈ U, |u i| : ℤ) : ℚ) := by
      rw [hxi i]
      push_cast
      exact Finset.sum_le_sum fun u hu => by simpa using (hb i u hu).2
    exact_mod_cast h

/-- Reduction of a lattice point modulo the lattice spanned by `U`, given coordinates `γ`. -/
def reduce (U : Finset (Lat n)) (γ : Lat n → ℚ) (y : Lat n) : Lat n :=
  y - ∑ u ∈ U, ⌊γ u⌋ • u

theorem toQ_reduce (U : Finset (Lat n)) {γ : Lat n → ℚ} {y : Lat n}
    (hy : toQ y = ∑ u ∈ U, γ u • toQ u) :
    toQ (reduce U γ y) = ∑ u ∈ U, Int.fract (γ u) • toQ u := by
  unfold reduce
  rw [toQ_sub, toQ_sum, hy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [toQ_zsmul, ← sub_smul]
  rfl

/-- Some coordinates of `y` with respect to `U` (junk if `y` is not in the span). -/
noncomputable def coef (U : Finset (Lat n)) (y : Lat n) : Lat n → ℚ :=
  open Classical in
  if h : ∃ γ : Lat n → ℚ, toQ y = ∑ u ∈ U, γ u • toQ u then h.choose else 0

theorem coef_spec {U : Finset (Lat n)} {y : Lat n} {γ : Lat n → ℚ}
    (hy : toQ y = ∑ u ∈ U, γ u • toQ u) : toQ y = ∑ u ∈ U, coef U y u • toQ u := by
  have h : ∃ γ : Lat n → ℚ, toQ y = ∑ u ∈ U, γ u • toQ u := ⟨γ, hy⟩
  unfold coef
  rw [dite_eq_left h]
  exact h.choose_spec

theorem toQ_reduce_coef {U : Finset (Lat n)} (hU : LI U) {γ : Lat n → ℚ} {y : Lat n}
    (hy : toQ y = ∑ u ∈ U, γ u • toQ u) :
    toQ (reduce U (coef U y) y) = ∑ u ∈ U, Int.fract (γ u) • toQ u := by
  rw [toQ_reduce U (coef_spec hy)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [li_unique hU ((coef_spec hy).symm.trans hy) u hu]

/-- The coordinates with respect to `U` of a lattice point of the parallelotope of
`insert p W`, `W ⊆ U`. -/
theorem box_insert_coef {U W : Finset (Lat n)} (hW : W ⊆ U) {p : Lat n} (hpW : p ∉ W)
    {μ : Lat n → ℚ} (hp : toQ p = ∑ u ∈ U, μ u • toQ u) {y : Lat n}
    (hy : y ∈ box (insert p W)) :
    ∃ (t : ℚ) (a : Lat n → ℚ), 0 ≤ t ∧ t < 1 ∧ (∀ w ∈ W, 0 ≤ a w ∧ a w < 1) ∧
      toQ y = ∑ u ∈ U, (t * μ u + if u ∈ W then a u else 0) • toQ u := by
  classical
  obtain ⟨a, ha, hy⟩ := hy
  refine ⟨a p, a, (ha p (Finset.mem_insert_self p W)).1, (ha p (Finset.mem_insert_self p W)).2,
    fun w hw => ha w (Finset.mem_insert_of_mem hw), ?_⟩
  rw [hy, Finset.sum_insert hpW, hp, Finset.smul_sum, sum_extend hW a, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_smul, ← add_smul]

theorem box_card_lt {U W : Finset (Lat n)} (hU : LI U) {u₀ p x : Lat n} (hu₀ : u₀ ∈ U)
    (hW : W ⊆ U.erase u₀) {μ lam : Lat n → ℚ} (hp : toQ p = ∑ u ∈ U, μ u • toQ u)
    (hμ : 0 < μ u₀) (hx : toQ x = ∑ u ∈ U, lam u • toQ u)
    (hlam : ∀ u ∈ U, 0 ≤ lam u ∧ lam u < 1) (hle : μ u₀ ≤ lam u₀) :
    (box (insert p W)).ncard < (box U).ncard := by
  classical
  have hWU : W ⊆ U := hW.trans (Finset.erase_subset _ _)
  have hu₀W : u₀ ∉ W := fun h => Finset.notMem_erase u₀ U (hW h)
  have hpW : p ∉ W := by
    intro hpW
    have hpU : p ∈ U := hWU hpW
    have h1 : toQ p = ∑ τ ∈ U, (if τ = p then (1 : ℚ) else 0) • toQ τ := by
      rw [sum_single_coef hpU, one_smul]
    have e := li_unique hU (hp.symm.trans h1) u₀ hu₀
    have hne : u₀ ≠ p := fun h => hu₀W (h ▸ hpW)
    rw [ite_eq_right hne] at e
    exact hμ.ne' e
  have hμ1 : μ u₀ < 1 := lt_of_le_of_lt hle (hlam u₀ hu₀).2
  have key : ∀ y ∈ box (insert p W), ∃ (t : ℚ) (a : Lat n → ℚ), 0 ≤ t ∧ t < 1 ∧
      (∀ w ∈ W, 0 ≤ a w ∧ a w < 1) ∧
      toQ y = ∑ u ∈ U, (t * μ u + if u ∈ W then a u else 0) • toQ u ∧
      toQ (reduce U (coef U y) y) =
        ∑ u ∈ U, Int.fract (t * μ u + if u ∈ W then a u else 0) • toQ u := by
    intro y hy
    obtain ⟨t, a, ht0, ht1, ha, hy'⟩ := box_insert_coef hWU hpW hp hy
    exact ⟨t, a, ht0, ht1, ha, hy', toQ_reduce_coef hU hy'⟩
  have fr0 : ∀ t : ℚ, 0 ≤ t → t < 1 → ∀ a : Lat n → ℚ,
      Int.fract (t * μ u₀ + if u₀ ∈ W then a u₀ else 0) = t * μ u₀ := by
    intro t ht0 ht1 a
    rw [ite_eq_right hu₀W, add_zero, Int.fract_eq_self]
    exact ⟨mul_nonneg ht0 hμ.le, by nlinarith⟩
  have hmaps : ∀ y ∈ box (insert p W), reduce U (coef U y) y ∈ box U \ {x} := by
    intro y hy
    obtain ⟨t, a, ht0, ht1, _, _, hf⟩ := key y hy
    refine ⟨⟨_, fun u _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hf⟩, fun hfx => ?_⟩
    rw [Set.mem_singleton_iff] at hfx
    have e := li_unique hU (hf.symm.trans (hfx ▸ hx)) u₀ hu₀
    rw [fr0 t ht0 ht1 a] at e
    nlinarith
  have hinj : Set.InjOn (fun y => reduce U (coef U y) y) (box (insert p W)) := by
    intro y hy y' hy' hfe
    obtain ⟨t, a, ht0, ht1, ha, hyq, hf⟩ := key y hy
    obtain ⟨t', a', ht0', ht1', ha', hyq', hf'⟩ := key y' hy'
    have hfe' : reduce U (coef U y) y = reduce U (coef U y') y' := hfe
    have e := li_unique hU (hf.symm.trans ((congrArg toQ hfe').trans hf'))
    have htt : t = t' := by
      have e0 := e u₀ hu₀
      rw [fr0 t ht0 ht1 a, fr0 t' ht0' ht1' a'] at e0
      exact mul_right_cancel₀ hμ.ne' e0
    subst htt
    apply toQ_injective
    rw [hyq, hyq']
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases huW : u ∈ W
    · rw [ite_eq_left huW, ite_eq_left huW]
      have eu := e u hu
      rw [ite_eq_left huW, ite_eq_left huW, Int.fract_eq_fract] at eu
      obtain ⟨z, hz⟩ := eu
      have hz' : a u - a' u = z := by linarith
      have h1 : (z : ℚ) < 1 := by linarith [(ha u huW).2, (ha' u huW).1]
      have h2 : (-1 : ℚ) < z := by linarith [(ha u huW).1, (ha' u huW).2]
      have h1' : z < 1 := by exact_mod_cast h1
      have h2' : -1 < z := by exact_mod_cast h2
      have hz0 : z = 0 := by omega
      rw [hz0, Int.cast_zero] at hz'
      rw [sub_eq_zero.mp hz']
    · rw [ite_eq_right huW, ite_eq_right huW]
  calc (box (insert p W)).ncard ≤ (box U \ {x}).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj ((box_finite U).subset Set.sdiff_subset)
    _ < (box U).ncard :=
        Set.ncard_sdiff_singleton_lt_of_mem ⟨lam, hlam, hx⟩ (box_finite U)

end QHKernels

end
