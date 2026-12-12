module

/-
Examples/Basic/A1Domain.lean — proofs for task T059, part 1: `k[x, y, z] / (x y − z²)` is a domain.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Under `MvPolynomial.finSuccEquiv k 2 : k[X 0, X 1, X 2] ≃ k[X 0, X 1][T]` (`X 0 ↦ T`,
`X (i+1) ↦ C (X i)`) the equation becomes `C (X 0) * T + C (-(X 1)²)`, a polynomial of degree 1
in `T` with relatively prime coefficients, hence irreducible, hence prime (`k[X 0, X 1][T]` is a
unique factorisation domain).
-/
public import QHKernels.Spec.Examples
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec

universe u

variable (k : Type u) [Field k]

theorem finSuccEquiv_a1Eq :
    MvPolynomial.finSuccEquiv k 2 (a1Eq k) =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (-(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2) := by
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  rw [a1Eq, map_sub, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, h1, h2,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, map_neg, map_pow]
  ring

theorem prime_a1Eq : Prime (a1Eq k) := by
  have hirr : Irreducible (MvPolynomial.finSuccEquiv k 2 (a1Eq k)) := by
    rw [finSuccEquiv_a1Eq]
    refine Polynomial.irreducible_C_mul_X_add_C (MvPolynomial.X_ne_zero 0) ?_
    rw [(MvPolynomial.prime_X (R := k) (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd]
    intro h
    have h' := (MvPolynomial.prime_X (R := k) (i := (0 : Fin 2))).dvd_of_dvd_pow ((dvd_neg).mp h)
    rw [MvPolynomial.X_dvd_X] at h'
    exact absurd h' (by decide)
  exact (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv k 2)).mp hirr.prime

theorem a1Eq_ne_zero : a1Eq k ≠ 0 := (prime_a1Eq k).ne_zero

/-- Target for `Spec.A1ConeIsDomain`. -/
theorem a1ConeIsDomain : Spec.A1ConeIsDomain.{u} := by
  intro k _
  have : (Ideal.span {a1Eq k}).IsPrime :=
    (Ideal.span_singleton_prime (a1Eq_ne_zero k)).mpr (prime_a1Eq k)
  exact Ideal.Quotient.isDomain _

instance : IsDomain (A1Cone k) := a1ConeIsDomain k

end QHKernels.Examples

end
