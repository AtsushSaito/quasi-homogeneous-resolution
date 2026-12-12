module

/-
Examples/Independent/A1.lean — the `A_1` cone (L2 of Spec/TestsIndependent.lean): the two-chart Čech
computation on the named `X′` and `H^i(X′, O) = 0` with affine vanishing as a hypothesis.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Mathlib, Spec definitions and Examples/Independent/{Proj, Ray}.lean only.
-/
public import QHKernels.Examples.Independent.Proj
public import QHKernels.Examples.Independent.Ray
public import Mathlib.Algebra.DualNumber

@[expose] public section

namespace QHKernels.TestsIndependent

open QHKernels.Spec HomogeneousLocalization AlgebraicGeometry

universe u

section

variable (k : Type u) [Field k]

theorem a1_rel : a1Gen k 2 ^ 2 = a1Gen k 0 * a1Gen k 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (a1Eq k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have e : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (a1Eq k) =
      a1Gen k 0 * a1Gen k 1 - a1Gen k 2 ^ 2 := by
    unfold a1Gen
    rw [← map_mul, ← map_pow, ← map_sub]
    rfl
  rw [e] at h
  exact (sub_eq_zero.1 h).symm

variable {k} (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜]

theorem a1_monomial_mem (h : IsA1Grading 𝒜 1 1 1) (a b c : ℕ) :
    a1Gen k 0 ^ a * a1Gen k 1 ^ b * a1Gen k 2 ^ c ∈ 𝒜 (a + b + c) := by
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.pow_mem_graded a h.2.2.2.1)
    (SetLike.pow_mem_graded b h.2.2.2.2.1)) (SetLike.pow_mem_graded c h.2.2.2.2.2)
  simpa using this

/-- A monomial `x^a y^b z^c` of degree `2 n + m` is `y^n u + x^n v` with `u, v` of degree
`n + m` (use `z² = x y` while `a, b < n`). -/
theorem a1_monomial_split (h : IsA1Grading 𝒜 1 1 1) (n m : ℕ) : ∀ c a b : ℕ,
    a + b + c = 2 * n + m → ∃ u ∈ 𝒜 (n + m), ∃ v ∈ 𝒜 (n + m),
      a1Gen k 0 ^ a * a1Gen k 1 ^ b * a1Gen k 2 ^ c =
        a1Gen k 1 ^ n * u + a1Gen k 0 ^ n * v := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b hab
    by_cases ha : n ≤ a
    · refine ⟨0, zero_mem _, a1Gen k 0 ^ (a - n) * a1Gen k 1 ^ b * a1Gen k 2 ^ c, ?_, ?_⟩
      · have := a1_monomial_mem 𝒜 h (a - n) b c
        have e : a - n + b + c = n + m := by omega
        rwa [e] at this
      · have e : a = n + (a - n) := by omega
        conv_lhs => rw [e, pow_add]
        ring
    · by_cases hb : n ≤ b
      · refine ⟨a1Gen k 0 ^ a * a1Gen k 1 ^ (b - n) * a1Gen k 2 ^ c, ?_, 0, zero_mem _, ?_⟩
        · have := a1_monomial_mem 𝒜 h a (b - n) c
          have e : a + (b - n) + c = n + m := by omega
          rwa [e] at this
        · have e : b = n + (b - n) := by omega
          conv_lhs => rw [e, pow_add]
          ring
      · obtain ⟨u, hu, v, hv, e⟩ := ih (c - 2) (by omega) (a + 1) (b + 1) (by omega)
        refine ⟨u, hu, v, hv, ?_⟩
        rw [← e]
        have e2 : c = (c - 2) + 2 := by omega
        conv_lhs => rw [e2, pow_add, a1_rel]
        ring

end

/-- Target for `Spec.A1ConeDegreeSplit`. -/
theorem a1ConeDegreeSplit : Spec.A1ConeDegreeSplit.{u} := by
  intro k _ 𝒜 _ h n m r hr
  let G : Submodule k (A1Cone k) :=
    (𝒜 (n + m)).map (LinearMap.mulLeft k (a1Gen k 1 ^ n)) ⊔
      (𝒜 (n + m)).map (LinearMap.mulLeft k (a1Gen k 0 ^ n))
  have key : ∀ P : MvPolynomial (Fin 3) k,
      (DirectSum.decompose 𝒜 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) P) (2 * n + m) :
        A1Cone k) ∈ G := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      have h0 : (MvPolynomial.monomial s c : MvPolynomial (Fin 3) k) =
          c • (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 * MvPolynomial.X 2 ^ s 2) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
          Fin.prod_univ_three, MvPolynomial.C_mul']
      have hmono : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.monomial s c) =
          c • (a1Gen k 0 ^ s 0 * a1Gen k 1 ^ s 1 * a1Gen k 2 ^ s 2) := by
        rw [h0, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul, map_mul, map_mul, map_pow, map_pow,
          map_pow]
        rfl
      have hmem := (𝒜 _).smul_mem c (a1_monomial_mem 𝒜 h (s 0) (s 1) (s 2))
      rw [hmono]
      by_cases hd : s 0 + s 1 + s 2 = 2 * n + m
      · rw [hd] at hmem
        rw [DirectSum.decompose_of_mem_same 𝒜 hmem]
        obtain ⟨u, hu, v, hv, e⟩ := a1_monomial_split 𝒜 h n m (s 2) (s 0) (s 1) hd
        rw [e]
        exact G.smul_mem c (Submodule.add_mem_sup (Submodule.mem_map_of_mem hu)
          (Submodule.mem_map_of_mem hv))
      · rw [DirectSum.decompose_of_mem_ne 𝒜 hmem hd]
        exact zero_mem _
    | add p q hp hq =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      exact add_mem hp hq
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h1 := key P
  rw [DirectSum.decompose_of_mem_same 𝒜 hr] at h1
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, e⟩ := Submodule.mem_sup.1 h1
  exact ⟨u, hu, v, hv, e.symm⟩

/-- Target for `Spec.A1ConeDegreeMinusOneClass`. -/
theorem a1ConeDegreeMinusOneClass : Spec.A1ConeDegreeMinusOneClass.{u} := by
  intro k _ u v h
  have h0 : MvPolynomial.eval₂Hom (algebraMap k (DualNumber k))
      ![0, 0, DualNumber.eps] (a1Eq k) = 0 := by
    simp [a1Eq]
  let ρ : A1Cone k →+* DualNumber k := Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom (algebraMap k (DualNumber k)) ![0, 0, DualNumber.eps])
    (fun a ha => (Ideal.span_le.2 (by rintro _ rfl; exact h0) :
      Ideal.span {a1Eq k} ≤ RingHom.ker _) ha)
  have hρ : ∀ i, ρ (a1Gen k i) = (![0, 0, DualNumber.eps] : Fin 3 → DualNumber k) i := by
    intro i
    change MvPolynomial.eval₂Hom (algebraMap k (DualNumber k)) ![0, 0, DualNumber.eps]
      (MvPolynomial.X i) = _
    simp
  have h1 := congrArg ρ h
  rw [map_add, map_mul, map_mul, hρ, hρ, hρ] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

/-- Target for `Spec.A1StartTwoChartCech`. -/
theorem a1StartTwoChartCech : Spec.A1StartTwoChartCech.{u} := by
  intro k _ 𝒜 _ h s hs S _ _ ℬ _ φ hray
  obtain ⟨φ', hR⟩ := exists_isStartRay 𝒜 s hs ℬ φ hray
  have hx : ∀ i, a1Gen k i ∈ 𝒜 1 := by
    intro i
    fin_cases i
    exacts [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  choose F hF hφF using fun i => hR.exists_lift_C (hx i)
  have hspan : ∀ {j : ℕ}, 0 < j → ∀ {b : S}, b ∈ ℬ j → b ∈ Ideal.span (Set.range F) :=
    fun hj _ hb => hR.mem_span (a1Gen k) F hφF (exists_decomp _ 𝒜 hx) hj hb
  have hZ : F 2 ^ 2 = F 0 * F 1 := by
    apply hR.1
    rw [map_mul, map_pow, hφF, hφF, hφF, ← map_pow, ← map_mul]
    exact congrArg _ (a1_rel k)
  have hirr : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {F 0, F 1}).radical := by
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro b hb
    obtain ⟨j, hj, hbj⟩ := Set.mem_iUnion₂.1 hb
    refine (Ideal.span_le.2 ?_ : Ideal.span (Set.range F) ≤ _) (hspan hj hbj)
    rintro _ ⟨i, rfl⟩
    have h0 : F 0 ∈ Ideal.span {F 0, F 1} := Ideal.subset_span (by simp)
    have h1 : F 1 ∈ Ideal.span {F 0, F 1} := Ideal.subset_span (by simp)
    fin_cases i
    · exact Ideal.le_radical h0
    · exact Ideal.le_radical h1
    · refine ⟨2, ?_⟩
      change F 2 ^ 2 ∈ _
      rw [hZ]
      exact Ideal.mul_mem_right _ _ h0
  refine ⟨F 0, F 1, hF 0, hF 1, hirr, fun c => ?_⟩
  obtain ⟨n, W, hW, rfl⟩ := Away.mk_surjective ℬ (SetLike.mul_mem_graded (hF 0) (hF 1)) c
  have hp : φ' W ∈ reesPiece 𝒜 ((n • (1 + 1) : ℕ) : ℤ) := (hR.2 _ _).1 ⟨W, hW, rfl⟩
  have hterm : ∀ e : ℕ, ∃ A ∈ ℬ n, ∃ B ∈ ℬ n,
      φ' (F 1 ^ n * A + F 0 ^ n * B) = Polynomial.C ((φ' W).coeff e) * Polynomial.X ^ e := by
    intro e
    have hc : (φ' W).coeff e ∈ 𝒜 (2 * n + e) := by
      have := (hp e).1 (by positivity)
      have h2 : (((n • (1 + 1) : ℕ) : ℤ) + (e : ℤ)).toNat = 2 * n + e := by
        rw [smul_eq_mul]; omega
      rwa [h2] at this
    obtain ⟨u, hu, v, hv, hr⟩ := a1ConeDegreeSplit k 𝒜 h n e _ hc
    obtain ⟨A, hA, hφA⟩ := hR.exists_lift hu
    obtain ⟨B, hB, hφB⟩ := hR.exists_lift hv
    refine ⟨A, hA, B, hB, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hφF, hφF, hφA, hφB, hr]
    simp only [map_add, map_mul, map_pow]
    ring
  choose A hA B hB hφ using hterm
  have hsum : φ' (F 1 ^ n * ∑ e ∈ (φ' W).support, A e + F 0 ^ n * ∑ e ∈ (φ' W).support, B e) =
      φ' W := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
    conv_rhs => rw [(φ' W).as_sum_support_C_mul_X_pow]
    exact Finset.sum_congr rfl fun e _ => hφ e
  obtain ⟨A', hA', B', hB', hWeq⟩ : ∃ A' ∈ ℬ n, ∃ B' ∈ ℬ n, F 1 ^ n * A' + F 0 ^ n * B' = W :=
    ⟨_, sum_mem fun e _ => hA e, _, sum_mem fun e _ => hB e, hR.1 hsum⟩
  refine ⟨Away.mk ℬ (hF 0) n A' (by simpa using hA'),
    Away.mk ℬ (hF 1) n (-B') (by simpa using neg_mem hB'), ?_⟩
  rw [awayMap_mk, awayMap_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_sub, Away.val_mk, Away.val_mk, Away.val_mk, sub_eq_iff_eq_add,
    Localization.add_mk_self]
  congr 1
  rw [← hWeq]
  ring

/-- Target for `Spec.A1StartVanishingOfAffine`. -/
theorem a1StartVanishingOfAffine : Spec.A1StartVanishingOfAffine.{u} := by
  intro k _ 𝒜 _ h s hs S _ _ ℬ _ φ hray haff
  obtain ⟨F, G, hF, hG, hirr, hc⟩ := a1StartTwoChartCech k 𝒜 h s hs S ℬ φ hray
  exact projTwoChartsVanishing S _ ℬ F G 1 1 hF hG one_pos one_pos hirr haff hc

end QHKernels.TestsIndependent

end
