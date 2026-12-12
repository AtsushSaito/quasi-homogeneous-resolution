module

/-
Examples/Rational/Charts.lean — the charts `D(x_i)` of `R = k[x] / (∑ x_j ^ a_j)` are smooth over
`k` when `a_i ≠ 0` in `k`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Argument, `i = 0`.  With `P' = k[x_1..x_n]`, `f = T ^ a_0 + g ∈ P'[T]`: `R ≅ P'[T] / (f)` and
`R[1/x_0] ≅ (P'[T] / (f))[1/T]`, which is the standard etale algebra of the pair `(f, T)`
(`f' · (a_0⁻¹ T) = T ^ a_0`), hence etale over `P'`, hence smooth over `k`.
General `i`: permute the variables.
-/
public import QHKernels.Examples.Rational.Domain
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

namespace QHKernels.ExamplesRational

open QHKernels.Spec

universe u

variable (k : Type u) [Field k]

section Zero

variable {n : ℕ} (a : Fin (n + 1) → ℕ)

/-- `T ^ a_0 + g`. -/
noncomputable def fermatPoly : Polynomial (MvPolynomial (Fin n) k) :=
  Polynomial.X ^ a 0 + Polynomial.C (fermatEq k fun i : Fin n => a i.succ)

/-- The standard etale pair `(T ^ a_0 + g, T)`. -/
noncomputable def fermatPair (ha : (a 0 : k) ≠ 0) :
    StandardEtalePair (MvPolynomial (Fin n) k) where
  f := fermatPoly k a
  monic_f := Polynomial.monic_X_pow_add_C _ (by intro h; exact ha (by rw [h, Nat.cast_zero]))
  g := Polynomial.X
  cond := by
    refine ⟨Polynomial.C (MvPolynomial.C (a 0 : k)⁻¹) * Polynomial.X, 0, a 0, ?_⟩
    have h0 : a 0 ≠ 0 := by intro h; exact ha (by rw [h, Nat.cast_zero])
    have h1 : Polynomial.C ((a 0 : ℕ) : MvPolynomial (Fin n) k) *
        Polynomial.C (MvPolynomial.C (a 0 : k)⁻¹) = 1 := by
      rw [← map_mul, ← map_natCast MvPolynomial.C, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
    have h2 : (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) ^ (a 0 - 1) * Polynomial.X =
        Polynomial.X ^ a 0 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    rw [fermatPoly, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
      Polynomial.derivative_X_pow, mul_zero, add_zero, ← h2]
    linear_combination (Polynomial.X ^ (a 0 - 1) * Polynomial.X) * h1

/-- `k[x_0..x_n] / (∑ x_i ^ a_i) ≅ P'[T] / (T ^ a_0 + g)`. -/
noncomputable def fermatAdjoinEquiv : FermatRing k a ≃ₐ[k] AdjoinRoot (fermatPoly k a) :=
  Ideal.quotientEquivAlg (Ideal.span {fermatEq k a}) (Ideal.span {fermatPoly k a})
    (MvPolynomial.finSuccEquiv k n) (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2
      exact (finSuccEquiv_fermatEq k a).symm)

theorem fermatAdjoinEquiv_gen_zero :
    fermatAdjoinEquiv k a (fermatGen k a 0) = AdjoinRoot.mk (fermatPoly k a) Polynomial.X := by
  change Ideal.Quotient.mk _ (MvPolynomial.finSuccEquiv k n (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero]
  rfl

/-- The chart `R[1 / x_0]` is smooth over `k`. -/
theorem smooth_away_fermatGen_zero (ha : (a 0 : k) ≠ 0) :
    Algebra.Smooth k (Localization.Away (fermatGen k a 0)) := by
  have h1 : Algebra.Smooth (MvPolynomial (Fin n) k)
      (Localization.Away (AdjoinRoot.mk (fermatPoly k a) Polynomial.X)) :=
    Algebra.Smooth.of_equiv (fermatPair k a ha).equivAwayAdjoinRoot
  have h2 : Algebra.Smooth k
      (Localization.Away (AdjoinRoot.mk (fermatPoly k a) Polynomial.X)) :=
    Algebra.Smooth.comp k (MvPolynomial (Fin n) k) _
  have H : Submonoid.map (fermatAdjoinEquiv k a) (Submonoid.powers (fermatGen k a 0)) =
      Submonoid.powers (AdjoinRoot.mk (fermatPoly k a) Polynomial.X) := by
    rw [Submonoid.map_powers]
    congr 1
    exact fermatAdjoinEquiv_gen_zero k a
  exact Algebra.Smooth.of_equiv (IsLocalization.algEquivOfAlgEquiv
    (Localization.Away (fermatGen k a 0))
    (Localization.Away (AdjoinRoot.mk (fermatPoly k a) Polynomial.X))
    (fermatAdjoinEquiv k a) H).symm

end Zero

section Perm

variable {N : ℕ} (a : Fin N → ℕ) (σ : Equiv.Perm (Fin N))

theorem rename_fermatEq :
    MvPolynomial.renameEquiv k σ (fermatEq k a) = fermatEq k fun l => a (σ.symm l) := by
  change MvPolynomial.rename σ (fermatEq k a) = _
  rw [fermatEq, map_sum, fermatEq, ← Equiv.sum_comp σ
    (fun l => (MvPolynomial.X l : MvPolynomial (Fin N) k) ^ a (σ.symm l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, MvPolynomial.rename_X, Equiv.symm_apply_apply]

/-- Permuting the variables. -/
noncomputable def fermatPermEquiv : FermatRing k a ≃ₐ[k] FermatRing k fun l => a (σ.symm l) :=
  Ideal.quotientEquivAlg (Ideal.span {fermatEq k a})
    (Ideal.span {fermatEq k fun l => a (σ.symm l)}) (MvPolynomial.renameEquiv k σ) (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2
      exact (rename_fermatEq k a σ).symm)

theorem fermatPermEquiv_gen (i : Fin N) :
    fermatPermEquiv k a σ (fermatGen k a i) = fermatGen k (fun l => a (σ.symm l)) (σ i) := by
  change Ideal.Quotient.mk _ (MvPolynomial.rename σ (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]
  rfl

end Perm

/-- The chart `R[1 / x_i]` is smooth over `k` if `a_i ≠ 0` in `k`. -/
theorem smooth_away_fermatGen {N : ℕ} (a : Fin N → ℕ) (i : Fin N) (ha : (a i : k) ≠ 0) :
    Algebra.Smooth k (Localization.Away (fermatGen k a i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i 0
  have hσ : σ i = 0 := Equiv.swap_apply_left i 0
  have hσ' : σ.symm 0 = i := by rw [Equiv.symm_apply_eq, hσ]
  have h0 : Algebra.Smooth k
      (Localization.Away (fermatGen k (fun l => a (σ.symm l)) 0)) :=
    smooth_away_fermatGen_zero k _ (by rw [hσ']; exact ha)
  have H : Submonoid.map (fermatPermEquiv k a σ) (Submonoid.powers (fermatGen k a i)) =
      Submonoid.powers (fermatGen k (fun l => a (σ.symm l)) 0) := by
    rw [Submonoid.map_powers]
    congr 1
    rw [← hσ]
    exact fermatPermEquiv_gen k a σ i
  exact Algebra.Smooth.of_equiv (IsLocalization.algEquivOfAlgEquiv
    (Localization.Away (fermatGen k a i))
    (Localization.Away (fermatGen k (fun l => a (σ.symm l)) 0))
    (fermatPermEquiv k a σ) H).symm

end QHKernels.ExamplesRational

end
