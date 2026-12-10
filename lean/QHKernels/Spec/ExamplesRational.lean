module

/-
Spec/ExamplesRational.lean — statement drafts: instances of `HypersurfaceRationalO`
(Spec/RationalO.lean) on BOTH sides of the inequality `d < Σ w_i`.

STATUS: drafted by AI, unreviewed.

Why this file exists.  `HypersurfaceRationalO` is a statement with many hypotheses (domain,
grading, `QHSetting`, classes of the variables non-zero).  The statements below say that these
hypotheses hold for the Fermat-type (Brieskorn–Pham) hypersurfaces
`k[x_1..x_N] / (x_1^{a_1} + … + x_N^{a_N})`, `N ≥ 3`, when no `a_i` is zero in `k`, and they
record closed instances: the cubic cone `x³ + y³ + z³` (`d = 3 = Σ w`: NOT all higher cohomology
groups of `O` vanish on the resolution), `x² + y³ + z⁷` (`d = 42 ≥ 41`: the same), `E_8`
`x² + y³ + z⁵` (`d = 30 < 31`: vanishing), and the `A_1` cone `x y − z²` of Spec/Examples.lean
(`d = 2 < 3`: vanishing, any field).

Reviewing burden.  Three definitions (`fermatEq`, `FermatRing`, `fermatGen`); every other `def`
is a `Prop`.

Design notes (for the reviewer).
* `fermatEq k a = ∑ i, X i ^ a i` in `k[X 0, …, X (N-1)]`; `FermatRing k a` is the quotient by it;
  `fermatGen k a i` is the class of `X i`.  For the closed instances the exponents are given by
  the vector notation `![3, 3, 3]` etc., so e.g. `fermatEq k ![3, 3, 3] = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3`
  after unfolding the sum over `Fin 3` (this unfolding is not stated).
* The hypothesis on the characteristic is `∀ i, (a i : k) ≠ 0` (it implies `a i ≠ 0`); in the
  closed instances `(3 : k) ≠ 0` etc.
* As in Spec/Examples.lean the grading is not defined here.  `FermatGradingExists` says that a
  grading with `x_i ∈ 𝒜 (w i)` exists when `a i * w i = d` for all `i`; `FermatQHSetting` and
  `FermatRationalO` are quantified over ALL such gradings; the closed instances are existential
  in the grading (`∃ 𝒜, …`), so that they are self-contained.
* What is NOT stated: that these rings are not smooth over `k` (for `A_1`: `A1ConeNotSmooth`);
  that the cohomology of `O` of EVERY resolution behaves in the same way (the statements are
  existential in `X′`, like `HypersurfaceRationalO`), hence NOT "the singularity is (not)
  rational" in the usual sense, which needs independence of the resolution and normality;
  which `i > 0` has `H^i(X′, O) ≠ 0`; anything in characteristics dividing an exponent.
-/
public import QHKernels.Spec.RationalO
public import QHKernels.Spec.Examples

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- The Fermat-type equation `∑ i, X i ^ a i` in `k[X 0, …, X (N-1)]`. -/
noncomputable def fermatEq (k : Type u) [CommRing k] {N : ℕ} (a : Fin N → ℕ) :
    MvPolynomial (Fin N) k :=
  ∑ i, MvPolynomial.X i ^ a i

/-- The coordinate ring `k[x_1..x_N] / (∑ x_i ^ a_i)`. -/
abbrev FermatRing (k : Type u) [CommRing k] {N : ℕ} (a : Fin N → ℕ) : Type u :=
  MvPolynomial (Fin N) k ⧸ Ideal.span {fermatEq k a}

/-- The class of the variable `X i` in `FermatRing k a`. -/
noncomputable def fermatGen (k : Type u) [CommRing k] {N : ℕ} (a : Fin N → ℕ) (i : Fin N) :
    FermatRing k a :=
  Ideal.Quotient.mk (Ideal.span {fermatEq k a}) (MvPolynomial.X i)

/-- For a field `k`, `N ≥ 3` and exponents `a i` that are non-zero in `k`, the ring
`k[x] / (∑ x_i ^ a_i)` is an integral domain. -/
def FermatIsDomain : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a : Fin N → ℕ), 3 ≤ N → (∀ i, (a i : k) ≠ 0) →
    IsDomain (FermatRing k a)

/-- Under the same hypotheses no class of a variable is zero in `k[x] / (∑ x_i ^ a_i)`. -/
def FermatGenNeZero : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a : Fin N → ℕ), 3 ≤ N → (∀ i, (a i : k) ≠ 0) →
    ∀ i, fermatGen k a i ≠ 0

/-- If `a i * w i = d` for all `i`, then `∑ X i ^ a i` is weighted homogeneous of degree `d` for
the weights `w`, and there is an ℕ-grading of the `k`-algebra `k[x] / (∑ x_i ^ a_i)` with `x_i` of
degree `w i`.  It does not say which submodules the pieces are.  No hypothesis on `N`, `k`. -/
def FermatGradingExists : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a w : Fin N → ℕ) (d : ℕ), (∀ i, a i * w i = d) →
    MvPolynomial.IsWeightedHomogeneous w (fermatEq k a) d ∧
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k a)) (_ : GradedAlgebra 𝒜),
      ∀ i, fermatGen k a i ∈ 𝒜 (w i)

/-- `k[x] / (∑ x_i ^ a_i)`, with exponents non-zero in `k` and with any grading in which the
`x_i` are homogeneous of positive degrees, is in the setting `QHSetting`: finite type over `k`,
`R_0 = k`, and the punctured cone is smooth over `k`.  No hypothesis on `N`. -/
def FermatQHSetting : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a : Fin N → ℕ), (∀ i, (a i : k) ≠ 0) →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k a)) [GradedAlgebra 𝒜] (w : Fin N → ℕ),
      (∀ i, 0 < w i) → (∀ i, fermatGen k a i ∈ 𝒜 (w i)) → QHSetting k (FermatRing k a) 𝒜

/-- (`HypersurfaceRationalO` for Fermat-type hypersurfaces, all hypotheses discharged.)
`N ≥ 3`, exponents `a i` non-zero in `k`, weights `w i` with `a i * w i = d > 0`, and any grading
`𝒜` of `R = k[x] / (∑ x_i ^ a_i)` with `x_i ∈ 𝒜 (w i)`.  Then there are `X′` smooth over `k` and
`π : X′ → Spec R` proper, birational, an isomorphism over the punctured cone, such that
`H^i(X′, O) = 0` for all `i > 0`  iff  `d < Σ w_i`. -/
def FermatRationalO : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a w : Fin N → ℕ) (d : ℕ), 3 ≤ N → (∀ i, (a i : k) ≠ 0) →
    0 < d → (∀ i, a i * w i = d) →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k a)) [GradedAlgebra 𝒜],
      (∀ i, fermatGen k a i ∈ 𝒜 (w i)) →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (FermatRing k a))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k a)))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (FermatRing k a)))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ↔ d < ∑ i, w i)

/-- (NON-vanishing side.)  The cubic cone `R = k[x, y, z] / (x³ + y³ + z³)` over a field in which
`3 ≠ 0`: there are a grading of `R` with `x, y, z` of degree `1`, a scheme `X′` smooth over `k`
and `π : X′ → Spec R` proper, birational, an isomorphism over the punctured cone, such that NOT
all `H^i(X′, O)`, `i > 0`, vanish.  (`d = 3 = 1 + 1 + 1`.)  It does not say which `i`. -/
def CubicConeNotRationalO : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) ∧
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (FermatRing k ![3, 3, 3]))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k ![3, 3, 3])))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (FermatRing k ![3, 3, 3])))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ¬ ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤

/-- (NON-vanishing side, weighted.)  `R = k[x, y, z] / (x² + y³ + z⁷)` over a field in which
`2, 3, 7 ≠ 0`, weights `(21, 14, 6)`, `d = 42 ≥ 41`: the conclusion of `CubicConeNotRationalO`. -/
def Brieskorn237NotRationalO : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 → (3 : k) ≠ 0 → (7 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![2, 3, 7])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![2, 3, 7] i ∈ 𝒜 ((![21, 14, 6] : Fin 3 → ℕ) i)) ∧
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (FermatRing k ![2, 3, 7]))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k ![2, 3, 7])))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (FermatRing k ![2, 3, 7])))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ¬ ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤

/-- (Vanishing side.)  `E_8`: `R = k[x, y, z] / (x² + y³ + z⁵)` over a field in which
`2, 3, 5 ≠ 0`, weights `(15, 10, 6)`, `d = 30 < 31`: there are a grading, `X′` smooth over `k` and
`π : X′ → Spec R` proper, birational, an isomorphism over the punctured cone, with
`H^i(X′, O) = 0` for all `i > 0`. -/
def E8RationalO : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 → (3 : k) ≠ 0 → (5 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![2, 3, 5])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![2, 3, 5] i ∈ 𝒜 ((![15, 10, 6] : Fin 3 → ℕ) i)) ∧
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (FermatRing k ![2, 3, 5]))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k ![2, 3, 5])))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (FermatRing k ![2, 3, 5])))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤

/-- (Vanishing side, any field.)  The `A_1` cone `R = k[x, y, z] / (x y − z²)` with any grading
as in `IsA1Grading` (weights `a, b, c > 0`; then `d = a + b = 2 c < a + b + c`): there are `X′`
smooth over `k` and `π : X′ → Spec R` proper, birational, an isomorphism over the punctured cone,
with `H^i(X′, O) = 0` for all `i > 0`.  Any characteristic. -/
def A1ConeRationalO : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] (a b c : ℕ),
    IsA1Grading 𝒜 a b c →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (A1Cone k))),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A1Cone k)))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (A1Cone k)))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜) ∧
      ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤

end QHKernels.Spec

end
