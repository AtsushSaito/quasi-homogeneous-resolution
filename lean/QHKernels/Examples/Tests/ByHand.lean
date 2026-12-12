module

/-
Examples/Tests/ByHand.lean — test T3 of Spec/Tests.lean: for the `A_1` cone `x y = z²` with weights
`(1, 1, 1)`, the Čech complex of `R` on the two elements `x, y` is exact in degrees `n ≥ 0` at the
positions `≥ 2`, BY HAND.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Argument.  (1) `R_q` is spanned over `k` by the classes of `x^a y^b z^e`, `e ≤ 1`, `a + b + e = q`
(induction on a polynomial; `z · z = x y`).  (2) If `q = n + 2K`, such a monomial has `a ≥ K` or
`b ≥ K`; so every `m ∈ R_{n+2K}` is `x^K u + y^K v` with `u, v ∈ R_{n+K}`.  (3) Hence
`m/(x y)^K = u/y^K + v/x^K` in `R[1/(x y)]`: every cochain of position `2` and degree `n` is a
coboundary.  There are no cochains of position `≥ 3`.

This file does not import the hypersurface computation of local cohomology
(StructureSheaf/HypCech.lean) nor Theorem O.
-/
public import QHKernels.Spec.Tests
public import QHKernels.Foundations.CechRees.Complex
public import QHKernels.StructureSheaf.Bridge
public import QHKernels.Examples.Basic.A1Charts

@[expose] public section

namespace QHKernels.Tests

open QHKernels.Spec QHKernels.Examples QHKernels.CechRees QHKernels.RationalO DirectSum

universe u

section Algebra

variable {k : Type u} [Field k]

/-- The `k`-span of the classes of the monomials `x^a y^b z^e`, `e ≤ 1`, of degree `q`. -/
noncomputable def a1Mon (k : Type u) [Field k] (q : ℕ) : Submodule k (A1Cone k) :=
  Submodule.span k {m | ∃ a b e : ℕ, e ≤ 1 ∧ a + b + e = q ∧
    m = a1Gen k 0 ^ a * a1Gen k 1 ^ b * a1Gen k 2 ^ e}

theorem a1Mon_mul_gen (l : Fin 3) {q : ℕ} {m : A1Cone k} (hm : m ∈ a1Mon k q) :
    m * a1Gen k l ∈ a1Mon k (q + 1) := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨a, b, e, he, hq, rfl⟩ := h
    fin_cases l
    · exact Submodule.subset_span ⟨a + 1, b, e, he, by omega, by
        change _ * a1Gen k 0 = _
        ring⟩
    · exact Submodule.subset_span ⟨a, b + 1, e, he, by omega, by
        change _ * a1Gen k 1 = _
        ring⟩
    · interval_cases e
      · exact Submodule.subset_span ⟨a, b, 1, le_rfl, by omega, by
          change _ * a1Gen k 2 = _
          ring⟩
      · refine Submodule.subset_span ⟨a + 1, b + 1, 0, by omega, by omega, ?_⟩
        change _ * a1Gen k 2 = _
        have h := a1Gen_mul k
        linear_combination (-(a1Gen k 0 ^ a * a1Gen k 1 ^ b)) * h
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

variable (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] (h𝒜 : IsA1Grading 𝒜 1 1 1)
include h𝒜

omit [GradedAlgebra 𝒜] in
theorem a1Gen_mem_one (l : Fin 3) : a1Gen k l ∈ 𝒜 1 := by
  obtain ⟨-, -, -, h0, h1, h2⟩ := h𝒜
  fin_cases l
  · exact h0
  · exact h1
  · exact h2

theorem a1_monomial_mem (a b e : ℕ) :
    a1Gen k 0 ^ a * a1Gen k 1 ^ b * a1Gen k 2 ^ e ∈ 𝒜 (a + b + e) := by
  have h0 := SetLike.pow_mem_graded a (a1Gen_mem_one 𝒜 h𝒜 0)
  have h1 := SetLike.pow_mem_graded b (a1Gen_mem_one 𝒜 h𝒜 1)
  have h2 := SetLike.pow_mem_graded e (a1Gen_mem_one 𝒜 h𝒜 2)
  rw [smul_eq_mul, mul_one] at h0 h1 h2
  exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h0 h1) h2

/-- Every homogeneous component is a combination of the monomials of its degree. -/
theorem decompose_mem_a1Mon (p : MvPolynomial (Fin 3) k) (q : ℕ) :
    (decompose 𝒜 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) p) q : A1Cone k) ∈ a1Mon k q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    have h : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.C c) =
        algebraMap k (A1Cone k) c := rfl
    rw [h]
    by_cases hq : 0 = q
    · subst hq
      rw [decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 c),
        Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, 0, 0, by omega, rfl, by simp⟩)
    · rw [decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 c) hq]
      exact zero_mem _
  | add p p' hp hp' =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem (hp q) (hp' q)
  | mul_X p l hp =>
    have hX : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X l) = a1Gen k l := rfl
    rw [map_mul, hX]
    by_cases hle : 1 ≤ q
    · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 (a1Gen_mem_one 𝒜 h𝒜 l) hle]
      have := a1Mon_mul_gen l (hp (q - 1))
      rwa [Nat.sub_add_cancel hle] at this
    · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 (a1Gen_mem_one 𝒜 h𝒜 l) hle]
      exact zero_mem _

theorem mem_a1Mon_of_mem {q : ℕ} {m : A1Cone k} (hm : m ∈ 𝒜 q) : m ∈ a1Mon k q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
  have h := decompose_mem_a1Mon 𝒜 h𝒜 p q
  rwa [decompose_of_mem_same 𝒜 hm] at h

/-- `R_{n+2K} = x^K R_{n+K} + y^K R_{n+K}`. -/
theorem a1_split (n K : ℕ) {m : A1Cone k} (hm : m ∈ 𝒜 (n + 2 * K)) :
    ∃ u ∈ 𝒜 (n + K), ∃ v ∈ 𝒜 (n + K), m = a1Gen k 0 ^ K * u + a1Gen k 1 ^ K * v := by
  have hm' := mem_a1Mon_of_mem 𝒜 h𝒜 hm
  clear hm
  induction hm' using Submodule.span_induction with
  | mem m h =>
    obtain ⟨a, b, e, he, hq, rfl⟩ := h
    by_cases ha : K ≤ a
    · refine ⟨a1Gen k 0 ^ (a - K) * a1Gen k 1 ^ b * a1Gen k 2 ^ e, ?_, 0, zero_mem _, ?_⟩
      · have := a1_monomial_mem 𝒜 h𝒜 (a - K) b e
        rwa [show a - K + b + e = n + K by omega] at this
      · rw [mul_zero, add_zero, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha]
    · have hb : K ≤ b := by omega
      refine ⟨0, zero_mem _, a1Gen k 0 ^ a * a1Gen k 1 ^ (b - K) * a1Gen k 2 ^ e, ?_, ?_⟩
      · have := a1_monomial_mem 𝒜 h𝒜 a (b - K) e
        rwa [show a + (b - K) + e = n + K by omega] at this
      · rw [mul_zero, zero_add]
        have : a1Gen k 1 ^ b = a1Gen k 1 ^ K * a1Gen k 1 ^ (b - K) := by
          rw [← pow_add, Nat.add_sub_cancel' hb]
        rw [this]
        ring
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨u', hu', v', hv', rfl⟩ := hy
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨c • u, Submodule.smul_mem _ c hu, c • v, Submodule.smul_mem _ c hv, by
      rw [smul_add, mul_smul_comm, mul_smul_comm]⟩

end Algebra

section Cech

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)

/-- `P^N · (w / P^N)|_τ = w / 1` for `P = x_σ`, `σ ⊆ τ`. -/
theorem smul_locCechRes_mk {σ τ : Finset J} (h : σ ⊆ τ) (w : R) (N : ℕ) (P : R)
    (hP : ∏ i ∈ σ, x i = P) :
    P ^ N • locCechRes x R σ τ
        (LocalizedModule.mk w ⟨(∏ i ∈ σ, x i) ^ N, N, rfl⟩) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ τ, x i)) R w := by
  subst hP
  rw [← map_smul, LocalizedModule.smul'_mk]
  have h1 := LocalizedModule.mk_cancel
    (⟨(∏ i ∈ σ, x i) ^ N, N, rfl⟩ : Submonoid.powers (∏ i ∈ σ, x i)) w
  have h2 := locCechRes_mk x R h w
  rw [LocalizedModule.mkLinearMap_apply] at h2
  rw [← h2, ← h1]
  rfl

omit [LinearOrder J] in
/-- `w / P^N` is of degree `n` if `w` is of degree `n + N · deg P`. -/
theorem mk_mem_locCechPiece (𝒢 : ℤ → AddSubgroup R) (e : J → ℤ) (n : ℤ) (σ : Finset J) (w : R)
    (N : ℕ) (hw : w ∈ 𝒢 (n + N * ∑ i ∈ σ, e i)) :
    LocalizedModule.mk w (⟨(∏ i ∈ σ, x i) ^ N, N, rfl⟩ : Submonoid.powers (∏ i ∈ σ, x i)) ∈
      locCechPiece x R 𝒢 e n σ := by
  refine AddSubgroup.subset_closure ⟨N, w, hw, ?_⟩
  rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
  exact LocalizedModule.mk_cancel
    (⟨(∏ i ∈ σ, x i) ^ N, N, rfl⟩ : Submonoid.powers (∏ i ∈ σ, x i)) w

theorem smul_pow_injective (τ : Finset J) (N : ℕ) {z z' : LocCechObj x R τ}
    (h : (∏ i ∈ τ, x i) ^ N • z = (∏ i ∈ τ, x i) ^ N • z') : z = z' := by
  have hu := isUnit_of_subset x R (Finset.Subset.refl τ)
    (⟨(∏ i ∈ τ, x i) ^ N, N, rfl⟩ : Submonoid.powers (∏ i ∈ τ, x i))
  exact ((Module.End.isUnit_iff _).mp hu).injective h

end Cech

section Main

variable {k : Type u} [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜]
  (h𝒜 : IsA1Grading 𝒜 1 1 1)
include h𝒜

/-- Position `2`: an element of degree `n ≥ 0` of `R[1/(x y)]` is a difference of elements of
degree `n` of `R[1/y]` and `R[1/x]`. -/
theorem a1_top_split (n : ℕ)
    (z : LocCechObj (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k) Finset.univ)
    (hz : z ∈ locCechPiece (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k)
      (natPieceInt 𝒜) (fun _ => (1 : ℤ)) (n : ℤ) Finset.univ) :
    ∃ b0 ∈ locCechPiece (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k)
        (natPieceInt 𝒜) (fun _ => (1 : ℤ)) (n : ℤ) {0},
      ∃ b1 ∈ locCechPiece (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k)
        (natPieceInt 𝒜) (fun _ => (1 : ℤ)) (n : ℤ) {1},
      z = locCechRes _ (A1Cone k) {1} Finset.univ b1 -
        locCechRes _ (A1Cone k) {0} Finset.univ b0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem z h =>
    obtain ⟨K, m, hm, hmz⟩ := h
    have hdeg : ((n : ℤ) + (K : ℤ) * ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 : ℤ)) =
        ((n + 2 * K : ℕ) : ℤ) := by
      simp
      ring
    rw [hdeg, mem_natPieceInt_natCast] at hm
    obtain ⟨u, hu, v, hv, rfl⟩ := a1_split 𝒜 h𝒜 n K hm
    have hdeg1 : ∀ j : Fin 2, ((n : ℤ) + (K : ℤ) * ∑ _i ∈ ({j} : Finset (Fin 2)), (1 : ℤ)) =
        ((n + K : ℕ) : ℤ) := by
      intro j
      simp
    refine ⟨-LocalizedModule.mk v (⟨(∏ i ∈ ({0} : Finset (Fin 2)), a1Gen k (Fin.castSucc i)) ^ K,
        K, rfl⟩ : Submonoid.powers (∏ i ∈ ({0} : Finset (Fin 2)), a1Gen k (Fin.castSucc i))),
      neg_mem (mk_mem_locCechPiece _ _ _ _ _ v K ?_),
      LocalizedModule.mk u (⟨(∏ i ∈ ({1} : Finset (Fin 2)), a1Gen k (Fin.castSucc i)) ^ K,
        K, rfl⟩ : Submonoid.powers (∏ i ∈ ({1} : Finset (Fin 2)), a1Gen k (Fin.castSucc i))),
      mk_mem_locCechPiece _ _ _ _ _ u K ?_, ?_⟩
    · rw [hdeg1, mem_natPieceInt_natCast]
      exact hv
    · rw [hdeg1, mem_natPieceInt_natCast]
      exact hu
    · refine smul_pow_injective _ Finset.univ K (hmz.trans ?_)
      have hprod : (∏ i : Fin 2, a1Gen k (Fin.castSucc i)) ^ K =
          a1Gen k 0 ^ K * a1Gen k 1 ^ K := by
        rw [Fin.prod_univ_two, mul_pow]
        rfl
      have h1 := smul_locCechRes_mk (fun j : Fin 2 => a1Gen k (Fin.castSucc j))
        (Finset.subset_univ ({1} : Finset (Fin 2))) u K (a1Gen k 1) (Finset.prod_singleton _ _)
      have h0 := smul_locCechRes_mk (fun j : Fin 2 => a1Gen k (Fin.castSucc j))
        (Finset.subset_univ ({0} : Finset (Fin 2))) v K (a1Gen k 0) (Finset.prod_singleton _ _)
      symm
      rw [map_neg, sub_neg_eq_add, smul_add]
      change (∏ i : Fin 2, a1Gen k (Fin.castSucc i)) ^ K • _ +
        (∏ i : Fin 2, a1Gen k (Fin.castSucc i)) ^ K • _ = _
      rw [hprod, mul_smul, h1, mul_comm (a1Gen k 0 ^ K) (a1Gen k 1 ^ K), mul_smul, h0,
        ← map_smul, ← map_smul, ← map_add, smul_eq_mul, smul_eq_mul]
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨b0, hb0, b1, hb1, rfl⟩ := hz
    obtain ⟨b0', hb0', b1', hb1', rfl⟩ := hz'
    exact ⟨b0 + b0', add_mem hb0 hb0', b1 + b1', add_mem hb1 hb1', by
      rw [map_add, map_add]
      abel⟩
  | neg z _ hz =>
    obtain ⟨b0, hb0, b1, hb1, rfl⟩ := hz
    exact ⟨-b0, neg_mem hb0, -b1, neg_mem hb1, by
      rw [map_neg, map_neg]
      abel⟩

end Main

/-- Target for `Spec.A1StdCechByHand`. -/
theorem a1StdCechByHand : Spec.A1StdCechByHand.{u} := by
  intro k _ 𝒜 _ h𝒜 n p hp c hc hsupp _
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨b0, hb0, b1, hb1, hz⟩ := a1_top_split 𝒜 h𝒜 n (c Finset.univ) (hc Finset.univ)
    have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    refine ⟨Function.update (Function.update 0 {0} b0) {1} b1, fun σ => ?_, fun σ hσ => ?_, ?_⟩
    · by_cases h1 : σ = {1}
      · subst h1
        rw [Function.update_self]
        exact hb1
      · rw [Function.update_of_ne h1]
        by_cases h0 : σ = {0}
        · subst h0
          rw [Function.update_self]
          exact hb0
        · rw [Function.update_of_ne h0]
          exact zero_mem _
    · have h1 : σ ≠ {1} := by
        rintro rfl
        exact hσ rfl
      have h0 : σ ≠ {0} := by
        rintro rfl
        exact hσ rfl
      rw [Function.update_of_ne h1, Function.update_of_ne h0]
      rfl
    · funext τ
      rw [locCechD_apply]
      by_cases hτ : τ = Finset.univ
      · subst hτ
        have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        have s0 : locCechSign (0 : Fin 2) Finset.univ = 1 := by decide
        have s1 : locCechSign (1 : Fin 2) Finset.univ = -1 := by decide
        rw [Fin.sum_univ_two, e0, e1, s0, s1, Function.update_self,
          Function.update_of_ne h01, Function.update_self, one_smul, neg_one_smul, hz]
        abel
      · have hcard : τ.card ≠ 2 := by
          intro h
          exact hτ ((Finset.card_eq_iff_eq_univ τ).mp (by rw [h, Fintype.card_fin]))
        rw [hsupp τ hcard]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : ∀ j : Fin 2, τ.erase i ≠ {j} := by
          rintro j h
          have := Finset.card_erase_of_mem hi
          rw [h, Finset.card_singleton] at this
          have hpos := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        rw [Function.update_of_ne (hne 1), Function.update_of_ne (hne 0)]
        change _ • (locCechRes _ _ _ _) 0 = 0
        rw [map_zero]
        simp
  · have hc0 : c = 0 := by
      funext σ
      refine hsupp σ ?_
      have := Finset.card_le_univ σ
      rw [Fintype.card_fin] at this
      omega
    exact ⟨0, fun σ => zero_mem _, fun _ _ => rfl, by rw [map_zero, hc0]⟩

end QHKernels.Tests

end
