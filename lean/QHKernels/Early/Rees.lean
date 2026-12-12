module

/-
Early/Rees.lean — proofs of the propositions in Spec/Rees.lean (task T005).

STATUS 2026-12-09: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.Rees
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

namespace QHKernels

open Polynomial DirectSum

universe u v

section

variable {R : Type u} {σ : Type v} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The degree-`k` component of the `a`-th coefficient of an element of `B_n`. -/
theorem rees_proj_coeff {n : ℤ} {h : R[X]} (hh : h ∈ Spec.reesPiece 𝒜 n) (a k : ℕ) :
    GradedRing.proj 𝒜 k (h.coeff a) = if (k : ℤ) = n + a then h.coeff a else 0 := by
  obtain ⟨h1, h2⟩ := hh a
  rw [GradedRing.proj_apply]
  by_cases hna : 0 ≤ n + a
  · have hm := h1 hna
    split_ifs with hk
    · have e : (n + a).toNat = k := by omega
      rw [← e]
      exact decompose_of_mem_same 𝒜 hm
    · have e : (n + a).toNat ≠ k := by omega
      exact decompose_of_mem_ne 𝒜 hm e
  · have h0 := h2 (by omega)
    simp [h0]

theorem rees_eval_one (p : R[X]) : p.eval 1 = ∑ a ∈ p.support, p.coeff a := by
  rw [eval_eq_sum, Polynomial.sum_def]
  simp

/-- The degree-`k` component of `p(1)` for `p ∈ B_n`. -/
theorem rees_proj_eval {n : ℤ} {p : R[X]} (hp : p ∈ Spec.reesPiece 𝒜 n) (k : ℕ) :
    GradedRing.proj 𝒜 k (p.eval 1) = if n ≤ k then p.coeff ((k : ℤ) - n).toNat else 0 := by
  rw [rees_eval_one, map_sum]
  simp only [rees_proj_coeff 𝒜 hp]
  split_ifs with hk
  · have : ∀ a : ℕ, ((k : ℤ) = n + a) ↔ a = ((k : ℤ) - n).toNat := by intro a; omega
    simp only [this, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h0
    · rfl
    · exact (notMem_support_iff.mp h0).symm
  · apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right (by omega)]

omit [GradedRing 𝒜] in
theorem zero_mem_reesPiece (n : ℤ) : (0 : R[X]) ∈ Spec.reesPiece 𝒜 n := by
  intro a
  exact ⟨fun _ => by simp [zero_mem], fun _ => by simp⟩

omit [GradedRing 𝒜] in
theorem add_mem_reesPiece {n : ℤ} {p q : R[X]} (hp : p ∈ Spec.reesPiece 𝒜 n)
    (hq : q ∈ Spec.reesPiece 𝒜 n) : p + q ∈ Spec.reesPiece 𝒜 n := by
  intro a
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [coeff_add]; exact add_mem ((hp a).1 h) ((hq a).1 h)
  · rw [coeff_add, (hp a).2 h, (hq a).2 h, add_zero]

omit [GradedRing 𝒜] in
theorem sum_mem_reesPiece {ι : Type*} {n : ℤ} (s : Finset ι) (f : ι → R[X])
    (h : ∀ i ∈ s, f i ∈ Spec.reesPiece 𝒜 n) : ∑ i ∈ s, f i ∈ Spec.reesPiece 𝒜 n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_reesPiece 𝒜 n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_reesPiece 𝒜 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [GradedRing 𝒜] in
theorem monomial_mem_reesPiece {m a : ℕ} {c : R} (hc : c ∈ 𝒜 m) :
    monomial a c ∈ Spec.reesPiece 𝒜 ((m : ℤ) - a) := by
  intro b
  rw [coeff_monomial_apply]
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · split_ifs with hab
    · have e : ((m : ℤ) - a + b).toNat = m := by omega
      rw [e]; exact hc
    · exact zero_mem _
  · rw [ite_eq_right (by omega)]

end

theorem rees1 : Spec.Rees1.{u, v} := by
  intro R σ _ _ _ 𝒜 _ n
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp m hm
    rw [rees_proj_eval 𝒜 hp, ite_eq_right (by omega)]
  · intro p hp q hq hpq
    ext a
    by_cases hna : 0 ≤ n + a
    · have h1 := rees_proj_eval 𝒜 hp (n + a).toNat
      have h2 := rees_proj_eval 𝒜 hq (n + a).toNat
      have e : (((n + a).toNat : ℤ) - n).toNat = a := by omega
      rw [ite_eq_left (by omega), e] at h1 h2
      rw [← h1, ← h2, hpq]
    · rw [(hp a).2 (by omega), (hq a).2 (by omega)]
  · intro r hr
    refine ⟨∑ m ∈ (decompose 𝒜 r).support,
      monomial ((m : ℤ) - n).toNat (decompose 𝒜 r m : R), ?_, ?_⟩
    · have key : ∀ m ∈ (decompose 𝒜 r).support,
          monomial ((m : ℤ) - n).toNat (decompose 𝒜 r m : R) ∈ Spec.reesPiece 𝒜 n := by
        intro m _
        by_cases hmn : (m : ℤ) < n
        · have h0 := hr m hmn
          rw [GradedRing.proj_apply] at h0
          rw [h0, map_zero]
          exact zero_mem_reesPiece 𝒜 n
        · have := monomial_mem_reesPiece 𝒜 (a := ((m : ℤ) - n).toNat)
            (SetLike.coe_mem (decompose 𝒜 r m))
          have e : (m : ℤ) - (((m : ℤ) - n).toNat : ℕ) = n := by omega
          rwa [e] at this
      exact sum_mem_reesPiece 𝒜 _ _ key
    · rw [eval_finsetSum]
      simp only [eval_monomial, one_pow, mul_one]
      exact sum_support_decompose 𝒜 r

theorem rees3 : Spec.Rees3.{u, v} := by
  intro R σ _ _ _ 𝒜 _
  refine ⟨?_, fun d r hr => ?_⟩
  · have h := monomial_mem_reesPiece 𝒜 (a := 1) (SetLike.one_mem_graded 𝒜)
    rw [monomial_one_one_eq_X] at h
    exact h
  · have h := monomial_mem_reesPiece 𝒜 (a := 0) hr
    rw [monomial_zero_left] at h
    simpa using h

theorem rees2 : Spec.Rees2.{u, v} := by
  intro R σ _ _ _ 𝒜 _
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h := monomial_mem_reesPiece 𝒜 (a := 0) (SetLike.one_mem_graded 𝒜)
    rw [monomial_zero_left] at h
    simpa using h
  · intro m n p q hp hq a
    rw [coeff_mul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine sum_mem fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      by_cases h1 : m + x.1 < 0
      · rw [(hp x.1).2 h1, zero_mul]; exact zero_mem _
      by_cases h2 : n + x.2 < 0
      · rw [(hq x.2).2 h2, mul_zero]; exact zero_mem _
      have e : (m + n + a).toNat = (m + x.1).toNat + (n + x.2).toNat := by omega
      rw [e]
      exact SetLike.mul_mem_graded ((hp x.1).1 (by omega)) ((hq x.2).1 (by omega))
    · refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      by_cases h1 : m + x.1 < 0
      · rw [(hp x.1).2 h1, zero_mul]
      · rw [(hq x.2).2 (by omega), mul_zero]
  · intro p
    -- every homogeneous component is determined by `p`
    have key : ∀ (f : ℤ →₀ R[X]), (∀ n, f n ∈ Spec.reesPiece 𝒜 n) →
        (f.sum fun _ q => q) = p → ∀ (n : ℤ) (a : ℕ),
        (f n).coeff a = if 0 ≤ n + a then
          GradedRing.proj 𝒜 (n + a).toNat (p.coeff a) else 0 := by
      intro f hf hfp n a
      split_ifs with hna
      · rw [← hfp, Finsupp.sum, finsetSum_coeff, map_sum]
        simp only [rees_proj_coeff 𝒜 (hf _)]
        have : ∀ x : ℤ, (((n + a).toNat : ℤ) = x + a) ↔ x = n := by intro x; omega
        simp only [this, Finset.sum_ite_eq', Finsupp.mem_support_iff]
        split_ifs with h0
        · rfl
        · rw [not_not.mp h0, coeff_zero]
      · exact (hf n a).2 (by omega)
    have hF1 : ∀ n : ℤ, (∑ a ∈ p.support, ∑ m ∈ (decompose 𝒜 (p.coeff a)).support,
        Finsupp.single ((m : ℤ) - a) (monomial a (decompose 𝒜 (p.coeff a) m : R))) n
        ∈ Spec.reesPiece 𝒜 n := by
      intro n
      rw [Finsupp.finsetSum_apply]
      refine sum_mem_reesPiece 𝒜 _ _ fun a _ => ?_
      rw [Finsupp.finsetSum_apply]
      refine sum_mem_reesPiece 𝒜 _ _ fun m _ => ?_
      rw [Finsupp.single_apply]
      split_ifs with h
      · rw [← h]
        exact monomial_mem_reesPiece 𝒜 (SetLike.coe_mem _)
      · exact zero_mem_reesPiece 𝒜 n
    have hF2 : ((∑ a ∈ p.support, ∑ m ∈ (decompose 𝒜 (p.coeff a)).support,
        Finsupp.single ((m : ℤ) - a) (monomial a (decompose 𝒜 (p.coeff a) m : R))).sum
        fun _ q => q) = p := by
      rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
      conv_rhs => rw [p.as_sum_support]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
      simp only [Finsupp.sum_single_index]
      rw [← map_sum, sum_support_decompose 𝒜 (p.coeff a)]
    refine ⟨_, ⟨hF1, hF2⟩, ?_⟩
    rintro g ⟨hg, hgp⟩
    ext n a
    rw [key g hg hgp n a, key _ hF1 hF2 n a]

end QHKernels

end
