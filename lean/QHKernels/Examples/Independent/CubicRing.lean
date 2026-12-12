module

/-
Examples/Independent/CubicRing.lean — `z² x^p y^q ∉ (x^{p+1}, y^{q+1})` in `k[x, y, z]/(x³ + y³ + z³)`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Method: the ring maps to `k[x, y][z]/(z³ + x³ + y³)` (`AdjoinRoot` of a monic polynomial), which
has the power basis `1, z, z²` over `k[x, y]`; take the coefficient of `z²`; in `k[x, y]` compare
the coefficients of `x^p y^q`.  Mathlib only (and the definitions `fermatEq`, `FermatRing`,
`fermatGen` of Spec/ExamplesRational.lean).
-/
public import QHKernels.Spec.TestsIndependent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace QHKernels.TestsIndependent

open QHKernels.Spec

universe u

variable (k : Type u) [Field k]

/-- `z³ + (x³ + y³)` as a polynomial in `z` over `k[x, y]`. -/
noncomputable def cubicPoly : Polynomial (MvPolynomial (Fin 2) k) :=
  Polynomial.X ^ 3 + Polynomial.C (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3)

theorem cubicPoly_monic : (cubicPoly k).Monic :=
  Polynomial.monic_X_pow_add_C _ (by norm_num)

theorem cubicPoly_natDegree : (cubicPoly k).natDegree = 3 :=
  Polynomial.natDegree_X_pow_add_C

theorem eval₂_cubicPoly {B : Type*} [CommRing B] (f : MvPolynomial (Fin 2) k →+* B) (r : B) :
    (cubicPoly k).eval₂ f r = r ^ 3 + (f (MvPolynomial.X 0) ^ 3 + f (MvPolynomial.X 1) ^ 3) := by
  simp [cubicPoly, Polynomial.eval₂_pow]

/-- The cubic cone `→ k[x, y][z] / (z³ + x³ + y³)`. -/
noncomputable def cubicToAdjoin : FermatRing k ![3, 3, 3] →+* AdjoinRoot (cubicPoly k) :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom ((AdjoinRoot.of (cubicPoly k)).comp MvPolynomial.C)
      ![AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 0),
        AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 1), AdjoinRoot.root (cubicPoly k)])
    (by
      have h0 : MvPolynomial.eval₂Hom ((AdjoinRoot.of (cubicPoly k)).comp MvPolynomial.C)
          ![AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 0),
            AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 1), AdjoinRoot.root (cubicPoly k)]
          (fermatEq k ![3, 3, 3]) = 0 := by
        have h := AdjoinRoot.eval₂_root (cubicPoly k)
        rw [eval₂_cubicPoly] at h
        simp only [fermatEq, Fin.sum_univ_three, map_add, map_pow, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← h]; ring
      intro a ha
      have hle : Ideal.span {fermatEq k ![3, 3, 3]} ≤ RingHom.ker
          (MvPolynomial.eval₂Hom ((AdjoinRoot.of (cubicPoly k)).comp MvPolynomial.C)
          ![AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 0),
            AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 1), AdjoinRoot.root (cubicPoly k)]) :=
        Ideal.span_le.2 (by rintro _ rfl; exact h0)
      exact hle ha)

theorem cubicToAdjoin_gen (i : Fin 3) : cubicToAdjoin k (fermatGen k ![3, 3, 3] i) =
    ![AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 0),
      AdjoinRoot.of (cubicPoly k) (MvPolynomial.X 1), AdjoinRoot.root (cubicPoly k)] i := by
  simp [cubicToAdjoin, fermatGen]

/-- The coefficient of `z²`. -/
noncomputable def cubicCoeffTwo : AdjoinRoot (cubicPoly k) →ₗ[MvPolynomial (Fin 2) k]
    MvPolynomial (Fin 2) k :=
  (AdjoinRoot.powerBasis' (cubicPoly_monic k)).basis.coord
    ⟨2, by rw [AdjoinRoot.powerBasis'_dim, cubicPoly_natDegree]; norm_num⟩

theorem cubicCoeffTwo_root_sq :
    cubicCoeffTwo k (AdjoinRoot.root (cubicPoly k) ^ 2) = 1 := by
  have h : AdjoinRoot.root (cubicPoly k) ^ 2 =
      (AdjoinRoot.powerBasis' (cubicPoly_monic k)).basis
        ⟨2, by rw [AdjoinRoot.powerBasis'_dim, cubicPoly_natDegree]; norm_num⟩ := by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rw [cubicCoeffTwo, h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- In `k[x, y]`: `x^p y^q ∉ (x^{p+1}, y^{q+1})`. -/
theorem monomial_not_mem (p q : ℕ) (a b : MvPolynomial (Fin 2) k) :
    (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) k) ≠
      MvPolynomial.X 0 ^ (p + 1) * a + MvPolynomial.X 1 ^ (q + 1) * b := by
  classical
  intro h
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial] at h
  have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single 0 p + Finsupp.single 1 q)) h
  rw [map_add] at hc
  simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial_mul'] at hc
  have h1 : ¬ (Finsupp.single (0 : Fin 2) (p + 1) ≤ Finsupp.single 0 p + Finsupp.single 1 q) := by
    intro hle
    have := hle 0
    simp at this
  have h2 : ¬ (Finsupp.single (1 : Fin 2) (q + 1) ≤ Finsupp.single 0 p + Finsupp.single 1 q) := by
    intro hle
    have := hle 1
    simp at this
  simp only [h1, h2, ↓reduceIte] at hc
  simp at hc

/-- Target for `Spec.CubicConeClassNotSum`. -/
theorem cubicConeClassNotSum : Spec.CubicConeClassNotSum.{u} := by
  intro k _ p q α β h
  have h1 := congrArg (cubicToAdjoin k) h
  simp only [map_add, map_mul, map_pow, cubicToAdjoin_gen] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  have h2 : (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) k) •
      AdjoinRoot.root (cubicPoly k) ^ 2 =
      (MvPolynomial.X 0 ^ (p + 1) : MvPolynomial (Fin 2) k) • cubicToAdjoin k α +
      (MvPolynomial.X 1 ^ (q + 1) : MvPolynomial (Fin 2) k) • cubicToAdjoin k β := by
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow]
    linear_combination h1
  have h3 := congrArg (cubicCoeffTwo k) h2
  simp only [map_add, map_smul, cubicCoeffTwo_root_sq, smul_eq_mul, mul_one] at h3
  exact monomial_not_mem k p q _ _ h3

end QHKernels.TestsIndependent

end
