module

/-
OmegaDuality/Syzygy.lean — relations of a weakly regular sequence: if `F_1, …, F_c` is a weakly
regular sequence in a commutative ring `A` and `Σ a_j F_j = 0`, then every `a_j` lies in
`(F_1, …, F_c)`; hence `Σ a_j F_j ∈ I²` implies `a_j ∈ I` (the classes of the `F_j` are a basis of
the conormal module `I/I²` over `A/I`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace QHKernels.OmegaDuality

open Ideal

section

variable {A : Type*} [CommRing A] {c : ℕ} (F : Fin c → A)

/-- `(F_1, …, F_j)`. -/
noncomputable abbrev pre (j : ℕ) : Ideal A := Ideal.ofList ((List.ofFn F).take j)

theorem pre_zero : pre F 0 = ⊥ := by simp [pre]

theorem pre_succ {j : ℕ} (hj : j < c) : pre F (j + 1) = pre F j ⊔ Ideal.span {F ⟨j, hj⟩} := by
  simp only [pre, List.take_add_one, Ideal.ofList_append]
  rw [List.getElem?_ofFn]
  simp [hj]

theorem pre_full : pre F c = Ideal.span (Set.range F) := by
  rw [pre, List.take_of_length_le (by simp)]
  exact congrArg Ideal.span (Set.ext fun r => by simp [List.mem_ofFn])

theorem mem_pre {m : ℕ} (hm : m ≤ c) (j : Fin c) (hj : (j : ℕ) < m) : F j ∈ pre F m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pre_succ F (by omega : m < c)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact Ideal.mem_sup_left (ih (by omega) h)
    · have hF : F j = F ⟨m, by omega⟩ := congrArg F (Fin.ext h)
      rw [hF]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- An element of `(F_1, …, F_m)` is a combination of `F_1, …, F_m`. -/
theorem exists_of_mem_pre {m : ℕ} (hm : m ≤ c) {x : A} (hx : x ∈ pre F m) :
    ∃ b : Fin c → A, (∀ j : Fin c, m ≤ (j : ℕ) → b j = 0) ∧ ∑ j, b j * F j = x := by
  classical
  induction m generalizing x with
  | zero =>
    rw [pre_zero, Ideal.mem_bot] at hx
    exact ⟨0, fun _ _ => rfl, by simp [hx]⟩
  | succ m ih =>
    rw [pre_succ F (by omega : m < c)] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨b, hb, rfl⟩ := ih (by omega) hy
    refine ⟨b + Pi.single ⟨m, by omega⟩ r, fun j hj => ?_, ?_⟩
    · have hne : j ≠ ⟨m, by omega⟩ := fun h => by
        rw [h] at hj
        simp at hj
      rw [Pi.add_apply, hb j (by omega), Pi.single_eq_of_ne hne, add_zero]
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin c)]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h

variable (hreg : ∀ (j : ℕ) (hj : j < c) (a : A), a * F ⟨j, hj⟩ ∈ pre F j → a ∈ pre F j)

include hreg in
theorem syzygy_aux (m : ℕ) (hm : m ≤ c) (a : Fin c → A)
    (ha : ∀ j : Fin c, m ≤ (j : ℕ) → a j = 0) (hsum : ∑ j, a j * F j = 0) :
    ∀ j, a j ∈ pre F m := by
  classical
  induction m generalizing a with
  | zero =>
    intro j
    rw [ha j (Nat.zero_le _)]
    exact zero_mem _
  | succ m ih =>
    have hmc : m < c := by omega
    set t : Fin c := ⟨m, hmc⟩ with ht
    have hle : pre F m ≤ pre F (m + 1) := by
      rw [pre_succ F hmc]
      exact le_sup_left
    have ht_mem : F t ∈ pre F (m + 1) := mem_pre F hm t (by simp [ht])
    -- `a t * F t ∈ (F_1..F_m)`
    have h1 : a t * F t = -∑ j ∈ Finset.univ.erase t, a j * F j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have h2 : a t * F t ∈ pre F m := by
      rw [h1]
      refine neg_mem (sum_mem fun j hj => ?_)
      rcases lt_or_ge (j : ℕ) m with hjm | hjm
      · exact Ideal.mul_mem_left _ _ (mem_pre F (by omega) j hjm)
      · have hne : j ≠ t := Finset.ne_of_mem_erase hj
        have hjm' : m + 1 ≤ (j : ℕ) := by
          rcases Nat.lt_or_ge m (j : ℕ) with h | h
          · exact h
          · exact absurd (Fin.ext (by simp [ht]; omega)) hne
        rw [ha j hjm', zero_mul]
        exact zero_mem _
    have h3 : a t ∈ pre F m := hreg m hmc (a t) h2
    obtain ⟨b, hb, hbsum⟩ := exists_of_mem_pre F (by omega) h3
    set a' : Fin c → A := fun j => if (j : ℕ) < m then a j + b j * F t else 0 with ha'
    have hterm : ∀ j, a' j * F j =
        (a j * F j - if j = t then a t * F t else 0) + F t * (b j * F j) := by
      intro j
      rcases lt_trichotomy (j : ℕ) m with hjm | hjm | hjm
      · have hne : j ≠ t := fun h => by rw [h] at hjm; simp [ht] at hjm
        simp only [ha', hjm, hne, ↓reduceIte]
        ring
      · have hjt : j = t := Fin.ext (by simp [ht, hjm])
        have hlt : ¬ ((t : ℕ) < m) := by simp [ht]
        simp only [ha', hjt, hlt, ↓reduceIte, hb t (by simp [ht])]
        ring
      · have hne : j ≠ t := fun h => by rw [h] at hjm; simp [ht] at hjm
        have hlt : ¬ ((j : ℕ) < m) := by omega
        simp only [ha', hlt, hne, ↓reduceIte, hb j hjm.le, ha j (by omega)]
        ring
    have hsum' : ∑ j, a' j * F j = 0 := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum, hbsum]
      ring
    have h4 := ih (by omega) a' (fun j hj => by
      have hlt : ¬ ((j : ℕ) < m) := by omega
      simp only [ha', hlt, ↓reduceIte]) hsum'
    intro j
    rcases lt_trichotomy (j : ℕ) m with hjm | hjm | hjm
    · have h5 : a j = a' j - b j * F t := by
        simp only [ha', hjm, ↓reduceIte]
        ring
      rw [h5]
      exact sub_mem (hle (h4 j)) (Ideal.mul_mem_left _ _ ht_mem)
    · have hjt : j = t := Fin.ext (by simp [ht, hjm])
      rw [hjt]
      exact hle h3
    · rw [ha j (by omega)]
      exact zero_mem _

include hreg in
/-- Relations of a weakly regular sequence have coefficients in the ideal. -/
theorem syzygy_mem (a : Fin c → A) (hsum : ∑ j, a j * F j = 0) (j : Fin c) :
    a j ∈ Ideal.span (Set.range F) := by
  rw [← pre_full F]
  exact syzygy_aux F hreg c le_rfl a (fun j hj => absurd j.isLt (by omega)) hsum j

include hreg in
/-- `Σ a_j F_j ∈ I²` implies `a_j ∈ I`. -/
theorem mem_of_sum_mem_sq (a : Fin c → A)
    (hsum : ∑ j, a j * F j ∈ Ideal.span (Set.range F) ^ 2) (j : Fin c) :
    a j ∈ Ideal.span (Set.range F) := by
  rw [pow_two, ← Ideal.smul_eq_mul] at hsum
  obtain ⟨b, hb, hbsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ F _).mp hsum
  rw [Finsupp.sum_fintype b (fun i c => c • F i) (fun i => zero_smul _ _)] at hbsum
  have h0 : ∑ i, (a i - b i) * F i = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact hbsum.symm
  have h1 := syzygy_mem F hreg (fun i => a i - b i) h0 j
  have h2 : a j = (a j - b j) + b j := by ring
  rw [h2]
  exact add_mem h1 (hb j)

end

/-- The regularity hypothesis in the form used above, from `IsWeaklyRegular`. -/
theorem hreg_of_isWeaklyRegular {A : Type*} [CommRing A] {c : ℕ} (F : Fin c → A)
    (h : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn F)) (j : ℕ) (hj : j < c) (a : A)
    (ha : a * F ⟨j, hj⟩ ∈ pre F j) : a ∈ pre F j := by
  have h1 := h.regular_mod_prev j (by simp [hj])
  rw [Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_ofFn] at h1
  have h2 : F ⟨j, hj⟩ • (Ideal.Quotient.mk (pre F j) a) = F ⟨j, hj⟩ • (0 : A ⧸ pre F j) := by
    rw [smul_zero]
    change Ideal.Quotient.mk (pre F j) (F ⟨j, hj⟩ * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h1 h2)

end QHKernels.OmegaDuality

end
