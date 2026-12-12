module

/-
Examples/Rational/Domain.lean — `k[x_0..x_n] / (∑ x_i ^ a_i)` is a domain for `n ≥ 2` and exponents
non-zero in `k`; the classes of the variables are non-zero.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Argument.  Under `MvPolynomial.finSuccEquiv k n` the equation becomes `T ^ a_0 + C g`,
`g = ∑_{i ≥ 1} x_i ^ a_i` in `n ≥ 2` variables.  `g` is neither zero nor a unit, so it has an
irreducible factor `p`.  `p² ∤ g`: otherwise `p` divides `∂g/∂x_1 = a_1 x_1 ^ (a_1 - 1)`, so `p`
is associated to `x_1`, so `x_1 ∣ g`, but `g(0, 1, 0, …) = 1`.  Eisenstein's criterion at `(p)`.
-/
public import QHKernels.Examples.Rational.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace QHKernels.ExamplesRational

open QHKernels.Spec

universe u

variable (k : Type u) [Field k]

theorem finSuccEquiv_fermatEq {n : ℕ} (a : Fin (n + 1) → ℕ) :
    MvPolynomial.finSuccEquiv k n (fermatEq k a) =
      Polynomial.X ^ a 0 + Polynomial.C (fermatEq k fun i : Fin n => a i.succ) := by
  rw [fermatEq, Fin.sum_univ_succ, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero, map_sum,
    fermatEq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, map_pow]

theorem ne_zero_of_natCast_ne_zero {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, (a i : k) ≠ 0) (i : Fin N) :
    a i ≠ 0 := by
  intro h
  exact ha i (by rw [h, Nat.cast_zero])

theorem pderiv_fermatEq {N : ℕ} (a : Fin N → ℕ) (j : Fin N) :
    MvPolynomial.pderiv j (fermatEq k a) =
      MvPolynomial.C (a j : k) * MvPolynomial.X j ^ (a j - 1) := by
  rw [fermatEq, map_sum, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_natCast]
  · intro l _ hl
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hl, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- No variable divides `∑ X i ^ a i` when there are at least two variables. -/
theorem not_X_dvd_fermatEq {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, a i ≠ 0) {i j : Fin N}
    (hij : i ≠ j) : ¬ (MvPolynomial.X i : MvPolynomial (Fin N) k) ∣ fermatEq k a := by
  intro h
  have h' := map_dvd (MvPolynomial.aeval (coordPt k j)) h
  rw [aeval_coordPt_fermatEq k a ha j, MvPolynomial.aeval_X] at h'
  have h0 : coordPt k j i = 0 := by simp [coordPt, hij]
  rw [h0, zero_dvd_iff] at h'
  exact one_ne_zero h'

theorem not_isUnit_fermatEq {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, a i ≠ 0) :
    ¬ IsUnit (fermatEq k a) := by
  intro h
  have h' := h.map (MvPolynomial.aeval (fun _ : Fin N => (0 : k)))
  have h0 : MvPolynomial.aeval (fun _ : Fin N => (0 : k)) (fermatEq k a) = 0 := by
    rw [fermatEq, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X, zero_pow (ha i)]
  rw [h0] at h'
  exact not_isUnit_zero h'

/-- A prime `p` with `p ∣ g`, `p² ∤ g` for `g = ∑ X i ^ a i` in at least two variables. -/
theorem exists_prime_dvd_fermatEq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (ha : ∀ i, (a i : k) ≠ 0) :
    ∃ p : MvPolynomial (Fin n) k, Prime p ∧ p ∣ fermatEq k a ∧ ¬ p ^ 2 ∣ fermatEq k a := by
  have ha' := ne_zero_of_natCast_ne_zero k ha
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [j0, j1])
  obtain ⟨p, hpirr, hpg⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_fermatEq k a ha')
    (fermatEq_ne_zero k a ha' j0)
  have hp : Prime p := hpirr.prime
  refine ⟨p, hp, hpg, ?_⟩
  rintro ⟨h, hh⟩
  have hd : p ∣ MvPolynomial.pderiv j0 (fermatEq k a) := by
    rw [hh, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
    refine ⟨2 * MvPolynomial.pderiv j0 p * h + p * MvPolynomial.pderiv j0 h, ?_⟩
    push_cast
    ring
  rw [pderiv_fermatEq, IsUnit.dvd_mul_left
    ((isUnit_iff_ne_zero.mpr (ha j0)).map MvPolynomial.C)] at hd
  have hX : p ∣ MvPolynomial.X j0 := hp.dvd_of_dvd_pow hd
  have hass : Associated p (MvPolynomial.X j0) :=
    hpirr.associated_of_dvd (MvPolynomial.prime_X (R := k) (i := j0)).irreducible hX
  exact not_X_dvd_fermatEq k a ha' h01 (hass.symm.dvd.trans hpg)

theorem prime_fermatEq_succ {n : ℕ} (hn : 2 ≤ n) (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, (a i : k) ≠ 0) : Prime (fermatEq k a) := by
  have ha' := ne_zero_of_natCast_ne_zero k ha
  obtain ⟨p, hp, hpg, hp2⟩ := exists_prime_dvd_fermatEq k hn (fun i : Fin n => a i.succ)
    fun i => ha i.succ
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmonic := Polynomial.monic_X_pow_add_C (fermatEq k fun i : Fin n => a i.succ) (ha' 0)
  have hirr : Irreducible (MvPolynomial.finSuccEquiv k n (fermatEq k a)) := by
    rw [finSuccEquiv_fermatEq]
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact (Ideal.ne_top_iff_one _).mp hP.ne_top
    · intro m hm
      rw [Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero (ha' 0))] at hm
      have hm' : m ≠ a 0 := (Nat.cast_lt.mp hm).ne
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm', zero_add,
        Polynomial.coeff_C]
      split_ifs
      · exact Ideal.mem_span_singleton.mpr hpg
      · exact zero_mem _
    · rw [Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero (ha' 0))]
      exact_mod_cast Nat.pos_of_ne_zero (ha' 0)
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ha' 0).symm, zero_add,
        Polynomial.coeff_C_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hp2
  exact (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv k n)).mp hirr.prime

theorem prime_fermatEq {N : ℕ} (hN : 3 ≤ N) (a : Fin N → ℕ) (ha : ∀ i, (a i : k) ≠ 0) :
    Prime (fermatEq k a) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact prime_fermatEq_succ k (by omega) a ha

/-- Target for `Spec.FermatIsDomain`. -/
theorem fermatIsDomain : Spec.FermatIsDomain.{u} := by
  intro k _ N a hN ha
  have hp := prime_fermatEq k hN a ha
  have : (Ideal.span {fermatEq k a}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact Ideal.Quotient.isDomain _

/-- Target for `Spec.FermatGenNeZero`. -/
theorem fermatGenNeZero : Spec.FermatGenNeZero.{u} := by
  intro k _ N a hN ha i h
  have hp := prime_fermatEq k hN a ha
  have ha' := ne_zero_of_natCast_ne_zero k ha
  have hdvd : fermatEq k a ∣ MvPolynomial.X i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hass : Associated (fermatEq k a) (MvPolynomial.X i) :=
    hp.irreducible.associated_of_dvd (MvPolynomial.prime_X (R := k) (i := i)).irreducible hdvd
  obtain ⟨j, hj⟩ : ∃ j : Fin N, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h'; exact absurd (congrArg Fin.val h') (by simp)⟩
    · exact ⟨_, h0⟩
  exact not_X_dvd_fermatEq k a ha' hj hass.symm.dvd

end QHKernels.ExamplesRational

end
