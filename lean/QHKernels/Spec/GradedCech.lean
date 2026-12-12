module

/-
Spec/GradedCech.lean — statement drafts for the work packages G1, G3, G4 of
lean/PLAN-rationality.md: graded pieces of local cohomology in Čech form, the polynomial ring
and hypersurfaces.

STATUS: drafted by AI, unreviewed.  Compiles.  Proof drafts are in QHKernels/Foundations/GradedCech/*.lean
(they compile locally; draft, not verified).

Definitions (from §4.1 and the appendix of the plan).
* `cechPiece 𝒜 x e n s` — the degree-`n` part of `R[1/∏ x (s i)]`, as an additive subgroup of
  the fraction field of `R` (meaningful for a domain `R` and `x j ≠ 0`).
* `cechD` — the alternating sum over faces, on functions `(Fin p → J) → K` (all tuples, not only
  increasing ones).  Change against the plan: the group of values `K` is any additive commutative
  group, not only `FractionRing R` (the proofs use it for Laurent polynomials as well).
* `LocalCohPieceVanishes 𝒜 x e p n` — every degree-`n` Čech cocycle on `(p+1)`-tuples is
  `cechD` of a degree-`n` cochain on `p`-tuples.  For generators `x` of the irrelevant ideal up
  to radical this is the Čech form of `[H^{p+1}_m(R)]_n = 0`.  That it agrees with Mathlib's
  `localCohomology` is NOT stated (plan, package G6).
* `IsHomogeneousSystem` — with the correction announced in the plan: `x j ≠ 0` for all `j`.
* `GradedCM`, `AInvariantNeg` — as in the plan.

Statements.
* `CechDSq`, `CechPieceFace` — `cechD ∘ cechD = 0`, and the pieces grow along faces, so that the
  cochains with values in the pieces form a complex.
* `PolynomialLocalCohomology` — `k[x_1..x_N]`, any weights: vanishing for `p + 1 < N`; for
  `p + 1 = N` the piece of degree `n` vanishes iff no monomial with all exponents negative has
  degree `n`.
* `HypersurfaceLocalCohomology` — `k[x]/(f)`.  CORRECTED against the plan.  The plan's clause
  "`[H^{N-1}_m(R)]_n = 0 ⇔ n > d − Σ w`" is false: for `N = 2`, `w = (2, 3)`, `f = x³ − y²`
  (`R = k[t², t³]`, `d − Σ w = 1`) the piece of degree `0` vanishes (`H^1_m(R) = k[t, t⁻¹]/R`
  lives in degrees `1` and `≤ −1`).  In general the piece of degree `n` is dual to
  `R_{d − Σ w − n}`, which can be zero for `n < d − Σ w`.  Stated here: vanishing for
  `n > d − Σ w`, and non-vanishing for `n = d − Σ w`.
  Further changes: the hypothesis `x̄_i ≠ 0` in `R` is added (if `f` is a multiple of a variable
  the pieces `cechPiece` are not the localisations; see the plan, §4.1); the hypothesis
  `0 < w i` is dropped (not needed).
* `HypersurfaceCMAndAInvariant` — the consequence used for rationality: `GradedCM` in dimension
  `N − 1`, and `AInvariantNeg ⇔ d < Σ w`.

Not stated: the sharp description of the top piece (duality with `R_{d − Σ w − n}`), independence
of the generators (G2), depth (G5), the comparison with `localCohomology` (G6).
-/
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace QHKernels.Spec

universe u

/-- The Čech differential on functions of tuples (all tuples, with repetitions): the alternating
sum over the faces `t ∘ i.succAbove`. -/
def cechD {K : Type*} [AddCommGroup K] {J : Type*} {p : ℕ} (c : (Fin p → J) → K) :
    (Fin (p + 1) → J) → K :=
  fun t => ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • c (t ∘ i.succAbove)

section Cech
variable {R : Type u} [CommRing R] {τ : Type*} [SetLike τ R] (𝒜 : ℕ → τ)
  {J : Type} (x : J → R) (e : J → ℕ)

/-- Degree-`n` part of the localisation `R[1/∏_{i} x (s i)]`, as a subgroup of the fraction
field (so `R` should be a domain): fractions `a / (∏ x (s i))^m` with `a ∈ 𝒜 j`,
`j = n + m * Σ e (s i)`. -/
def cechPiece (n : ℤ) {p : ℕ} (s : Fin p → J) : AddSubgroup (FractionRing R) :=
  AddSubgroup.closure {z | ∃ (m j : ℕ) (a : R), a ∈ 𝒜 j ∧ (j : ℤ) = n + m * ∑ i, (e (s i) : ℤ) ∧
    z * algebraMap R (FractionRing R) ((∏ i, x (s i)) ^ m) = algebraMap R (FractionRing R) a}

/-- `[H^{p+1}_m(R)]_n = 0`, in Čech form on the homogeneous elements `x j ∈ 𝒜 (e j)`:
every degree-`n` Čech cocycle on `(p+1)`-tuples is the differential of a degree-`n` cochain on
`p`-tuples (for `p = 0`: is the image of an element of `𝒜 n`). -/
def LocalCohPieceVanishes (p : ℕ) (n : ℤ) : Prop :=
  ∀ c : (Fin (p + 1) → J) → FractionRing R, (∀ s, c s ∈ cechPiece 𝒜 x e n s) → cechD c = 0 →
    ∃ b : (Fin p → J) → FractionRing R, (∀ s, b s ∈ cechPiece 𝒜 x e n s) ∧ cechD b = c

/-- `x` is a system of non-zero homogeneous generators of positive degrees of the irrelevant
ideal (up to radical). -/
def IsHomogeneousSystem [AddSubgroupClass τ R] [GradedRing 𝒜] : Prop :=
  (∀ j, x j ∈ 𝒜 (e j)) ∧ (∀ j, 0 < e j) ∧ (∀ j, x j ≠ 0) ∧
  (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range x)).radical

/-- Cohen–Macaulay at the vertex, Čech form: `H^j_m(R) = 0` for `1 ≤ j < D`. -/
def GradedCM (D : ℕ) : Prop := ∀ p : ℕ, p + 1 < D → ∀ n : ℤ, LocalCohPieceVanishes 𝒜 x e p n

/-- `a(R) < 0`: `[H^D_m(R)]_n = 0` for `n ≥ 0`. -/
def AInvariantNeg (D : ℕ) : Prop := ∀ n : ℤ, 0 ≤ n → LocalCohPieceVanishes 𝒜 x e (D - 1) n

end Cech

/-- (G1) `cechD ∘ cechD = 0`. -/
def CechDSq : Prop :=
  ∀ (K : Type u) [AddCommGroup K] (J : Type) (p : ℕ) (c : (Fin p → J) → K),
    cechD (cechD c) = 0

/-- (G1) the pieces grow along faces: the degree-`n` part of `R[1/∏ x (t ∘ i.succAbove)]` is
contained in that of `R[1/∏ x t]`.  With `CechDSq`: the cochains with values in the pieces form
a complex. -/
def CechPieceFace : Prop :=
  ∀ (R : Type u) [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] (J : Type) (x : J → R)
    (e : J → ℕ), (∀ j, x j ∈ 𝒜 (e j)) →
    ∀ (n : ℤ) (p : ℕ) (t : Fin (p + 1) → J) (i : Fin (p + 1)),
      cechPiece 𝒜 x e n (t ∘ i.succAbove) ≤ cechPiece 𝒜 x e n t

/-- (G3) the polynomial ring `k[x_1..x_N]` with `x_i` of degree `w i`, any field, any grading
`𝒜` with `x_i ∈ 𝒜 (w i)`: `H^j_m = 0` for `j < N`, and `[H^N_m]_n = 0` iff there is no monomial
`x^{-a}`, all `a i > 0`, of degree `n`. -/
def PolynomialLocalCohomology : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), 1 ≤ N →
    ∀ (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k)) [GradedAlgebra 𝒜],
      (∀ i, (MvPolynomial.X i : MvPolynomial (Fin N) k) ∈ 𝒜 (w i)) →
      (∀ p : ℕ, p + 1 < N → ∀ n : ℤ,
        LocalCohPieceVanishes 𝒜 (fun i => (MvPolynomial.X i : MvPolynomial (Fin N) k)) w p n) ∧
      (∀ n : ℤ,
        LocalCohPieceVanishes 𝒜 (fun i => (MvPolynomial.X i : MvPolynomial (Fin N) k)) w
          (N - 1) n ↔
        ¬ ∃ a : Fin N → ℕ, (∀ i, 0 < a i) ∧ n = -∑ i, (w i : ℤ) * (a i : ℤ))

/-- (G4) the hypersurface computation, corrected (see the header).  `N ≥ 2` variables of weights
`w i`, `f ≠ 0` weighted homogeneous of degree `d > 0`, `R = k[x]/(f)` a domain in which no `x_i`
is zero, graded by `𝒜` with `x_i ∈ 𝒜 (w i)`.  Then `H^j_m(R) = 0` for `j < N - 1`,
`[H^{N-1}_m(R)]_n = 0` for `n > d - Σ w`, and `[H^{N-1}_m(R)]_{d - Σ w} ≠ 0`. -/
def HypersurfaceLocalCohomology : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 2 ≤ N →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0) →
      (∀ p : ℕ, p + 2 < N → ∀ n : ℤ, LocalCohPieceVanishes 𝒜
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w p n) ∧
      (∀ n : ℤ, (d : ℤ) - ∑ i, (w i : ℤ) < n → LocalCohPieceVanishes 𝒜
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w (N - 2) n) ∧
      ¬ LocalCohPieceVanishes 𝒜
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w (N - 2)
        ((d : ℤ) - ∑ i, (w i : ℤ))

/-- (G4, consequence) in the situation of `HypersurfaceLocalCohomology`: `R` is Cohen–Macaulay
in the Čech form (dimension `N - 1`), and `a(R) < 0` iff `d < Σ w`. -/
def HypersurfaceCMAndAInvariant : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 2 ≤ N →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0) →
      GradedCM 𝒜 (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w (N - 1) ∧
      (AInvariantNeg 𝒜 (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w
        (N - 1) ↔ d < ∑ i, w i)

end QHKernels.Spec
