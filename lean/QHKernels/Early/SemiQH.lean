/-
Early/SemiQH.lean — proofs of the propositions in Spec/SemiQH.lean (task T012).

STATUS 2026-12-09: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
import QHKernels.Spec.SemiQH

namespace QHKernels

open MvPolynomial

universe u v w

section

variable {K : Type u} {σ : Type v} [CommRing K]

/-- The exponent of `s^{wt m} u^m`. -/
noncomputable abbrev liftExp (w : σ → ℕ) (m : σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.optionElim (Finsupp.weight w m)

theorem weightedSubst_monomial_one (w : σ → ℕ) (m : σ →₀ ℕ) :
    Spec.weightedSubst w (monomial m (1 : K)) = monomial (liftExp w m) 1 := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp [liftExp]
  | add m₁ m₂ h₁ h₂ =>
    have e : liftExp w (m₁ + m₂) = liftExp w m₁ + liftExp w m₂ := by
      simp [liftExp, map_add]
    rw [e, ← one_mul (1 : K), ← monomial_mul_monomial, ← monomial_mul_monomial, map_mul, h₁, h₂]
  | single i k =>
    have e : liftExp w (Finsupp.single i k) =
        Finsupp.single none (w i * k) + Finsupp.single (some i) k := by
      ext o
      cases o with
      | none => simp [liftExp, Finsupp.weight_apply, mul_comm]
      | some j => simp [liftExp, Finsupp.single_apply]
    rw [e, ← X_pow_eq_monomial, Spec.weightedSubst, map_pow, aeval_X, mul_pow, ← pow_mul,
      X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem weightedSubst_monomial (w : σ → ℕ) (m : σ →₀ ℕ) (c : K) :
    Spec.weightedSubst w (monomial m c) = monomial (liftExp w m) c := by
  have h : monomial m c = C c * monomial m (1 : K) := by
    rw [C_mul_monomial, mul_one]
  rw [h, map_mul, weightedSubst_monomial_one, Spec.weightedSubst, aeval_C, algebraMap_eq,
    C_mul_monomial, mul_one]

theorem weightedSubst_eq_sum (w : σ → ℕ) (f : MvPolynomial σ K) :
    Spec.weightedSubst w f = ∑ m ∈ f.support, monomial (liftExp w m) (f.coeff m) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => weightedSubst_monomial w m _

theorem liftExp_eq_iff (w : σ → ℕ) (m : σ →₀ ℕ) (n : Option σ →₀ ℕ) :
    liftExp w m = n ↔ m = n.some ∧ n none = Finsupp.weight w n.some := by
  constructor
  · rintro rfl
    simp [liftExp, Finsupp.some_optionElim]
  · rintro ⟨rfl, h⟩
    rw [liftExp, ← h, Finsupp.optionElim_some]

/-- The coefficients of `f(s^w u)`. -/
theorem coeff_weightedSubst (w : σ → ℕ) (f : MvPolynomial σ K) (n : Option σ →₀ ℕ) :
    (Spec.weightedSubst w f).coeff n =
      if n none = Finsupp.weight w n.some then f.coeff n.some else 0 := by
  classical
  rw [weightedSubst_eq_sum, coeff_sum]
  simp only [coeff_monomial, liftExp_eq_iff]
  split_ifs with h
  · simp only [h, and_true]
    rw [Finset.sum_ite_eq']
    split_ifs with h0
    · rfl
    · exact (notMem_support_iff.mp h0).symm
  · simp [h]

/-- The coefficients of `s^d · F`. -/
theorem coeff_X_none_pow_mul (d : ℕ) (F : MvPolynomial (Option σ) K) (n : Option σ →₀ ℕ) :
    (X none ^ d * F).coeff (Finsupp.single none d + n) = F.coeff n := by
  rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]

theorem setSZero_monomial (n : Option σ →₀ ℕ) (c : K) :
    Spec.setSZero (monomial n c) = if n none = 0 then monomial n.some c else 0 := by
  rw [Spec.setSZero, aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [Option.elim_none, Option.elim_some, algebraMap_eq]
  split_ifs with h
  · rw [h, pow_zero, one_mul, monomial_eq]
  · rw [zero_pow h, zero_mul, mul_zero]

end

theorem semiQH4 : Spec.SemiQH4.{u, v} := by
  intro K σ _ d F G h
  ext n
  rw [← coeff_X_none_pow_mul d F n, ← coeff_X_none_pow_mul d G n, h]

theorem semiQH1 : Spec.SemiQH1.{u, v} := by
  intro K σ _ w d f
  classical
  constructor
  · intro h
    refine ⟨∑ m ∈ f.support, monomial (m.optionElim (Finsupp.weight w m - d)) (f.coeff m), ?_⟩
    rw [weightedSubst_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd := h m hm
    have e : Finsupp.single none d + m.optionElim (Finsupp.weight w m - d) = liftExp w m := by
      ext o
      cases o with
      | none => simp [liftExp]; omega
      | some j => simp [liftExp]
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, e]
  · rintro ⟨F, hF⟩ m hm
    by_contra hlt
    have h1 : (Spec.weightedSubst w f).coeff (liftExp w m) = f.coeff m := by
      rw [coeff_weightedSubst]
      simp [liftExp, Finsupp.some_optionElim]
    rw [hF, X_pow_eq_monomial, coeff_monomial_mul'] at h1
    have hle : ¬ (Finsupp.single none d ≤ liftExp w m) := by
      intro hle
      have := hle none
      simp [liftExp] at this
      exact hlt this
    rw [ite_eq_right hle] at h1
    exact (mem_support_iff.mp hm) h1.symm

theorem semiQH2 : Spec.SemiQH2.{u, v} := by
  intro K σ _ w d f F hF
  classical
  ext m
  have h1 : (Spec.setSZero F).coeff m = F.coeff (m.optionElim 0) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum, coeff_sum]
    simp only [setSZero_monomial]
    rw [Finset.sum_eq_single (m.optionElim 0)]
    · simp [Finsupp.some_optionElim]
    · intro n _ hn
      split_ifs with h0
      · rw [coeff_monomial, ite_eq_right]
        intro hnm
        apply hn
        rw [← hnm, ← h0, Finsupp.optionElim_some]
      · simp
    · intro h0
      rw [notMem_support_iff.mp h0]
      simp
  rw [h1, ← coeff_X_none_pow_mul d F, ← hF, coeff_weightedSubst,
    coeff_weightedHomogeneousComponent]
  have e : (Finsupp.single none d + m.optionElim 0).some = m := by
    ext j
    simp
  rw [e]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.optionElim_apply_none, add_zero]
  by_cases hd : d = Finsupp.weight w m
  · rw [ite_eq_left hd, ite_eq_left hd.symm]
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd)]

theorem setSZero_pderiv {K : Type u} {σ : Type v} [CommRing K] (i : σ)
    (F : MvPolynomial (Option σ) K) :
    Spec.setSZero (pderiv (some i) F) = pderiv i (Spec.setSZero F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [Spec.setSZero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Spec.setSZero, pderiv_X]
    | some j =>
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
      simp [Spec.setSZero, pderiv_X, Pi.single_apply, mul_comm]
      ring

theorem semiQH3 : Spec.SemiQH3.{u, v} := by
  intro K σ _ w d f F hF i
  rw [setSZero_pderiv, semiQH2 K σ w d f F hF]

theorem semiQH5 : Spec.SemiQH5.{u, v, w} := by
  intro K σ _ A _ _ w d f F hF u
  have hcomp : ∀ G : MvPolynomial (Option σ) K,
      aeval (fun o => Option.elim o 0 u) G = aeval u (Spec.setSZero G) := by
    intro G
    have : (aeval (fun o => Option.elim o 0 u) : MvPolynomial (Option σ) K →ₐ[K] A) =
        (aeval u).comp Spec.setSZero := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [Spec.setSZero]
    rw [this, AlgHom.comp_apply]
  refine ⟨?_, fun i => ?_⟩
  · rw [hcomp, semiQH2 K σ w d f F hF]
  · rw [hcomp, semiQH3 K σ w d f F hF i]

end QHKernels
