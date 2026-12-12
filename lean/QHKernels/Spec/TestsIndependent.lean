module

/-
Spec/TestsIndependent.lean — TESTS OF THE MEANING of the headline statements: the same
cohomology groups computed a second way, on concrete schemes, WITHOUT the general machinery of
this repository (Foundations/SchemeCoh/, Foundations/ProjCoh/, Foundations/CechRees/, StructureSheaf/).  The aim is to detect a wrong
index or degree convention, or a wrong notion of cohomology, in the general theorems
(`RouteCTheoremO`, `ProjCohVanishingIffAway`, `HypersurfaceRationalO`); one of the answers is
NOT zero, so a predicate that is always true would not pass.

STATUS: drafted by AI, unreviewed.

Reviewing burden.  Only `def … : Prop`.  No auxiliary definition.

What Mathlib provides (and what is used):
* `CategoryTheory.Sheaf.H'` = `Ext` from the free abelian sheaf on an open (the definition behind
  `CohomologyVanishesOn`), and `Ext.homEquiv₀` (`Ext⁰ = Hom`);
* the Mayer–Vietoris long exact sequence of `Sheaf.H'` for a Mayer–Vietoris square
  (`GrothendieckTopology.MayerVietorisSquare.sequence_exact`) and the square of two opens of a
  topological space (`Opens.mayerVietorisSquare`);
* sheafification ⊣ inclusion, free ⊣ forget and Yoneda (they give `H⁰(U, F) = F(U)`; this
  identification is not in Mathlib and is proved in Examples/Independent/MayerVietoris.lean);
* for `Proj`: `Proj.basicOpen`, `Proj.basicOpen_mul`, `Proj.basicOpenIsoAway`
  (`Γ(D₊(f), O) = (S_f)_0`), `Proj.awayMap_awayToSection` (restriction = `awayMap`),
  `Proj.isAffineOpen_basicOpen`.
What Mathlib does NOT provide: the vanishing of `Sheaf.H'` in positive degrees on affine opens
(for `O` or for quasi-coherent modules; the statement `AffineVanishingStructure` of
Spec/SchemeCoh.lean), any Čech-to-derived comparison, any computed cohomology group of a scheme.
Consequence: NON-vanishing of `H¹` is obtained from Mathlib alone (it needs only the exact
sequence and `H⁰`), VANISHING of `H^i` is obtained only up to this one bridge, which is an
explicit hypothesis below.

L1 (the predicate `CohomologyVanishesOn` against Mathlib).
* `H0VanishesIff` — `H⁰(U, M) = 0` iff `M(U)` has one element.
* `StructureH0Nonvanishing` — `H⁰(X, O_X) ≠ 0` for a non-empty scheme: the predicate is not
  always true.
* `MayerVietorisH1Necessary`, `MayerVietorisH1Iff`, `MayerVietorisHigher` — Mayer–Vietoris for two
  opens of a scheme, in terms of sections.
* `ProjH1NecessaryAway`, `ProjH1IffAway`, `ProjHigherOfCharts`, `ProjTwoChartsVanishing` — the
  same for two charts `D₊(f)`, `D₊(g)` covering a `Proj`, in terms of the rings `(S_f)_0`,
  `(S_g)_0`, `(S_{fg})_0` and Mathlib's `awayMap`.

L3 (a NON-zero answer: the cubic cone `x³ + y³ + z³`).
* `CubicConeClassNotSum` — in `R = k[x, y, z]/(x³ + y³ + z³)`:
  `z² x^p y^q ∉ (x^{p+1}, y^{q+1})`, i.e. `z²/(x y) ∉ R[1/x] + R[1/y]` (an element of degree `0`).
* `CubicStartH1Nonvanishing` — `H¹(X′, O) ≠ 0` for `X′ = Proj` of ANY ray subring of the starting
  stage `R[s]` (the scheme of `RouteCTheoremO` with `t = s`; it is the blow-up of the vertex).
  Any field (characteristic 3 included: no hypothesis `3 ≠ 0`, no validity of the stage).
* `CubicStartAgreesWithTheoremO` — comparison: for the same `X′`, `RouteCTheoremO` at `i = 0`
  turns this into: the Čech complex of `R` on `x, y, z` is not exact at the position `2` in some
  degree `n ≥ 0`.  (Its proof uses the general theorem; it is not an independent computation.)

L2 (a ZERO answer: the `A_1` cone `x y = z²`, weights `(1, 1, 1)`).
* `A1ConeDegreeSplit` — `R_{2n+m} = y^n R_{n+m} + x^n R_{n+m}`: every element of
  `R[1/(x y)]` of degree `≥ 0` is in `R[1/x]_{≥ 0} + R[1/y]_{≥ 0}`.
* `A1ConeDegreeMinusOneClass` — `z ∉ (x, y)`: the element `z/(x y)` of degree `−1` is NOT in
  `R[1/x] + R[1/y]`.  So the restriction to degrees `n ≥ 0` in `RouteCTheoremO` matters for this
  ring: with `n ≥ −1` the criterion would predict `H¹(X′, O) ≠ 0`.
* `A1StartTwoChartCech` — for `X′ = Proj` of any ray subring of the starting stage: two charts
  `D₊(F)`, `D₊(G)` cover `X′` and `(S_F)_0 ⊕ (S_G)_0 → (S_{FG})_0` is surjective.
* `A1StartVanishingOfAffine` — hence `H^i(X′, O) = 0`, `i > 0`, IF `H^i(U, O) = 0` (`i > 0`) for
  the affine opens `U` of `X′` (the bridge that Mathlib lacks).
* `A1StartVanishingTwoCharts` — the same without the hypothesis; its proof takes the bridge from
  the repository (`affineVanishingStructure`), and nothing else from the general machinery.

The cubic cone tests that degree `0` is included in the criterion, the `A_1` cone that degree
`−1` is not; both test `H^{i+1}(X′, O)` ↔ position `i + 2` at `i = 0`.

What is NOT tested: `H^i` for `i ≥ 2` with a non-zero answer; stages after a step of route C
(`t ≠ s`); the `ω` side; that the groups are isomorphic (only vanishing / non-vanishing).
-/
public import QHKernels.Spec.Tests

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

/-! ### L1: `CohomologyVanishesOn` against Mathlib -/

/-- `H⁰(U, M) = 0` (in the sense of `CohomologyVanishesOn`) iff the group of sections `M(U)` has
exactly one element.  Any scheme, any `O_X`-module, any open. -/
def H0VanishesIff : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U : X.Opens),
    CohomologyVanishesOn M 0 U ↔ Subsingleton Γ(M, U)

/-- For a non-empty scheme `H⁰(X, O_X) ≠ 0`.  (So `CohomologyVanishesOn` is not always true.) -/
def StructureH0Nonvanishing : Prop :=
  ∀ (X : Scheme.{u}) [Nonempty X], ¬ CohomologyVanishesOn (structureModule X) 0 ⊤

/-- (Mayer–Vietoris, one direction, no hypothesis on the opens.)  If `H¹(U ∪ V, M) = 0`, then
every section of `M` on `U ∩ V` is `a|_{U ∩ V} − b|_{U ∩ V}` with `a ∈ M(U)`, `b ∈ M(V)`. -/
def MayerVietorisH1Necessary : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U V : X.Opens), CohomologyVanishesOn M 1 (U ⊔ V) →
    ∀ s : Γ(M, U ⊓ V), ∃ (a : Γ(M, U)) (b : Γ(M, V)),
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a -
        M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = s

/-- (Mayer–Vietoris in degree 1.)  If `H¹(U, M) = 0` and `H¹(V, M) = 0`, then
`H¹(U ∪ V, M) = 0` iff every section on `U ∩ V` is a difference of restrictions from `U` and
`V`. -/
def MayerVietorisH1Iff : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U V : X.Opens),
    CohomologyVanishesOn M 1 U → CohomologyVanishesOn M 1 V →
    (CohomologyVanishesOn M 1 (U ⊔ V) ↔
      ∀ s : Γ(M, U ⊓ V), ∃ (a : Γ(M, U)) (b : Γ(M, V)),
        M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a -
          M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = s)

/-- (Mayer–Vietoris in higher degrees.)  `H^i(U ∩ V, M) = 0`, `H^{i+1}(U, M) = 0` and
`H^{i+1}(V, M) = 0` imply `H^{i+1}(U ∪ V, M) = 0`.  Any `i` (for `i = 0` the first hypothesis
says `M(U ∩ V) = 0`). -/
def MayerVietorisHigher : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U V : X.Opens) (i : ℕ),
    CohomologyVanishesOn M i (U ⊓ V) → CohomologyVanishesOn M (i + 1) U →
    CohomologyVanishesOn M (i + 1) V → CohomologyVanishesOn M (i + 1) (U ⊔ V)

/-- (Two charts of a `Proj`, one direction.)  `S` an ℕ-graded ring, `f ∈ S_m`, `g ∈ S_n`,
`m, n > 0`, `S_+ ⊆ rad (f, g)` (so `D₊(f) ∪ D₊(g) = Proj S`).  If `H¹(Proj S, O) = 0`, then every
element of `(S_{fg})_0` is `a − b` with `a` from `(S_f)_0` and `b` from `(S_g)_0` (Mathlib's
`awayMap`).  No vanishing on the charts is assumed. -/
def ProjH1NecessaryAway : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (f g : S) (m n : ℕ) (hf : f ∈ ℬ m) (hg : g ∈ ℬ n),
    0 < m → 0 < n →
    (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical →
    CohomologyVanishesOn (structureModule (Proj ℬ)) 1 ⊤ →
    ∀ c : Away ℬ (f * g), ∃ (a : Away ℬ f) (b : Away ℬ g),
      awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b = c

/-- (Two charts of a `Proj`, degree 1.)  As above; if moreover `H¹(D₊(f), O) = 0` and
`H¹(D₊(g), O) = 0`, then `H¹(Proj S, O) = 0` iff `(S_f)_0 ⊕ (S_g)_0 → (S_{fg})_0`,
`(a, b) ↦ a − b`, is surjective. -/
def ProjH1IffAway : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (f g : S) (m n : ℕ) (hf : f ∈ ℬ m) (hg : g ∈ ℬ n),
    0 < m → 0 < n →
    (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical →
    CohomologyVanishesOn (structureModule (Proj ℬ)) 1 (Proj.basicOpen ℬ f) →
    CohomologyVanishesOn (structureModule (Proj ℬ)) 1 (Proj.basicOpen ℬ g) →
    (CohomologyVanishesOn (structureModule (Proj ℬ)) 1 ⊤ ↔
      ∀ c : Away ℬ (f * g), ∃ (a : Away ℬ f) (b : Away ℬ g),
        awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b = c)

/-- (Two charts of a `Proj`, higher degrees.)  If `S_+ ⊆ rad (f, g)`, then
`H^i(D₊(f g), O) = 0`, `H^{i+1}(D₊(f), O) = 0` and `H^{i+1}(D₊(g), O) = 0` imply
`H^{i+1}(Proj S, O) = 0`.  No hypothesis on the degrees of `f`, `g`. -/
def ProjHigherOfCharts : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (f g : S),
    (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical →
    ∀ i : ℕ, CohomologyVanishesOn (structureModule (Proj ℬ)) i (Proj.basicOpen ℬ (f * g)) →
      CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) (Proj.basicOpen ℬ f) →
      CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) (Proj.basicOpen ℬ g) →
      CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) ⊤

/-! ### L3: the cubic cone (a non-zero answer) -/

/-- (Ring side, non-zero class.)  In `R = k[x, y, z]/(x³ + y³ + z³)`, for all `p, q` and all
`α, β ∈ R`: `z² x^p y^q ≠ α x^{p+1} + β y^{q+1}`.  Equivalently `z²/(x y)` is not in
`R[1/x] + R[1/y]` inside `R[1/(x y)]`: a non-zero class of degree `0` in `H²_{(x, y)}(R)`.
Any field (`R` is free over `k[x, y]` with basis `1, z, z²` in every characteristic). -/
def CubicConeClassNotSum : Prop :=
  ∀ (k : Type u) [Field k] (p q : ℕ) (α β : FermatRing k ![3, 3, 3]),
    fermatGen k ![3, 3, 3] 2 ^ 2 * fermatGen k ![3, 3, 3] 0 ^ p * fermatGen k ![3, 3, 3] 1 ^ q ≠
      α * fermatGen k ![3, 3, 3] 0 ^ (p + 1) + β * fermatGen k ![3, 3, 3] 1 ^ (q + 1)

/-- (`H¹ ≠ 0`, from Mathlib's Mayer–Vietoris sequence alone.)  `k` any field,
`R = k[x, y, z]/(x³ + y³ + z³)` graded with `x, y, z` of degree `1`, `s` a starting stage
(`s.A = R[s]`), `(S, ℬ, φ)` ANY ray subring of `s`, `X′ = Proj ℬ`.  Then `H¹(X′, O_{X′}) ≠ 0`.

This is the scheme of `RouteCTheoremO` for `t = s`.  Validity of the stage is not assumed and
`3 ≠ 0` is not assumed.  Not stated: `H¹` for a stage `t ≠ s`; the dimension of `H¹`. -/
def CubicStartH1Nonvanishing : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) [GradedAlgebra 𝒜],
    (∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) →
    ∀ s : RouteCStage k (FermatRing k ![3, 3, 3]), s.IsStart 𝒜 →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) →
      ¬ CohomologyVanishesOn (structureModule (Proj ℬ)) 1 ⊤

/-- (Two charts of a `Proj`, all degrees, with the bridge as a hypothesis.)  `f ∈ S_m`,
`g ∈ S_n`, `m, n > 0`, `S_+ ⊆ rad (f, g)`.  IF `H^i(U, O) = 0` for every affine open `U` of
`Proj S` and every `i > 0` (the statement `AffineVanishingStructure` for `Proj S`; not in Mathlib)
and `(S_f)_0 ⊕ (S_g)_0 → (S_{fg})_0` is surjective, then `H^i(Proj S, O) = 0` for all `i > 0`. -/
def ProjTwoChartsVanishing : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (f g : S) (m n : ℕ) (hf : f ∈ ℬ m) (hg : g ∈ ℬ n),
    0 < m → 0 < n →
    (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical →
    (∀ U : (Proj ℬ).Opens, IsAffineOpen U → ∀ i : ℕ, 0 < i →
      CohomologyVanishesOn (structureModule (Proj ℬ)) i U) →
    (∀ c : Away ℬ (f * g), ∃ (a : Away ℬ f) (b : Away ℬ g),
      awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b = c) →
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤

/-! ### L2: the `A_1` cone (a zero answer, up to affine vanishing) -/

/-- (Ring side, by hand.)  The `A_1` cone `R = k[x, y, z]/(x y − z²)` with `x, y, z` of degree
`1`: every `r ∈ R_{2n+m}` is `y^n u + x^n v` with `u, v ∈ R_{n+m}`.  (A monomial `x^a y^b z^c` of
degree `≥ 2n` with `a, b < n` has `c ≥ 2`; replace `z²` by `x y`.)  So every element of
`R[1/(x y)]` of degree `m ≥ 0` is a sum of elements of `R[1/x]` and `R[1/y]` of degree `m`. -/
def A1ConeDegreeSplit : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ (n m : ℕ) (r : A1Cone k), r ∈ 𝒜 (2 * n + m) →
      ∃ u ∈ 𝒜 (n + m), ∃ v ∈ 𝒜 (n + m), r = a1Gen k 1 ^ n * u + a1Gen k 0 ^ n * v

/-- (Ring side, the degree `−1`.)  In the `A_1` cone `z ≠ y u + x v` for all `u, v ∈ R`:
`z/(x y)`, of degree `−1`, is NOT in `R[1/x] + R[1/y]`.  (`A1ConeDegreeSplit` fails for
`2n + m = 1`, `n = 1`, i.e. `m = −1`.) -/
def A1ConeDegreeMinusOneClass : Prop :=
  ∀ (k : Type u) [Field k] (u v : A1Cone k), a1Gen k 2 ≠ a1Gen k 1 * u + a1Gen k 0 * v

/-- (Two-chart Čech computation on the named `X′`.)  The `A_1` cone with `x, y, z` of degree `1`,
`s` a starting stage, `(S, ℬ, φ)` any ray subring of `s`.  Then there are `F, G ∈ ℬ_1` with
`S_+ ⊆ rad (F, G)` (two charts cover `Proj ℬ`) such that every element of `(S_{FG})_0` is `a − b`
with `a` from `(S_F)_0` and `b` from `(S_G)_0`.  (In the proof `φ F = x`, `φ G = y`.) -/
def A1StartTwoChartCech : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ s : RouteCStage k (A1Cone k), s.IsStart 𝒜 →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) →
      ∃ (F G : S) (hF : F ∈ ℬ 1) (hG : G ∈ ℬ 1),
        (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {F, G}).radical ∧
        ∀ c : Away ℬ (F * G), ∃ (a : Away ℬ F) (b : Away ℬ G),
          awayMap ℬ hG (rfl : F * G = F * G) a - awayMap ℬ hF (mul_comm F G) b = c

/-- (`H^i(X′, O) = 0`, with the bridge as a hypothesis.)  Same data.  IF `H^i(U, O) = 0` for
every affine open `U` of `X′ = Proj ℬ` and every `i > 0`, then `H^i(X′, O_{X′}) = 0` for all
`i > 0`.  The proof uses Mathlib and `A1StartTwoChartCech` only. -/
def A1StartVanishingOfAffine : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ s : RouteCStage k (A1Cone k), s.IsStart 𝒜 →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) →
      (∀ U : (Proj ℬ).Opens, IsAffineOpen U → ∀ i : ℕ, 0 < i →
        CohomologyVanishesOn (structureModule (Proj ℬ)) i U) →
      ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤

/-- (`H^i(X′, O) = 0`, `i > 0`, for the `A_1` cone and `X′ = Proj` of any ray subring of the
starting stage.)  This is `A1StdVanishingByHand` of Spec/Tests.lean for `t = s`, without the
validity hypothesis.  In the proof: `A1StartVanishingOfAffine` and the affine vanishing of
Foundations/SchemeCoh/ (one theorem of the repository); `RouteCTheoremO`, the Čech comparison and the Rees
computations are not used. -/
def A1StartVanishingTwoCharts : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ s : RouteCStage k (A1Cone k), s.IsStart 𝒜 →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) →
      ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤

/-! ### Comparison with `RouteCTheoremO` -/

/-- (Comparison with the general theorem on the same `X′`.)  `3 ≠ 0`, the cubic cone with
`x, y, z` of degree `1`, `s` a VALID starting stage, `(S, ℬ, φ)` any ray subring of `s`.  Then
`H¹(Proj ℬ, O) ≠ 0` (independent computation) and, by `RouteCTheoremO` at `i = 0`, the Čech
complex of `R` on `x, y, z` is NOT exact at the position `2` in every degree `n ≥ 0`.
(`[H²_m(R)]_n ≠ 0` for some `n ≥ 0`; by `CubicConeClassNotSum` the degree is `n = 0`, the class
of `z²/(x y)`.  That the degree is `0` is not part of this statement.) -/
def CubicStartAgreesWithTheoremO : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) ≠ 0 →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) [GradedAlgebra 𝒜],
    (∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) →
    ∀ s : RouteCStage k (FermatRing k ![3, 3, 3]), s.IsStart 𝒜 →
    s.Valid {ρ : FermatRing k ![3, 3, 3] | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) →
      ¬ CohomologyVanishesOn (structureModule (Proj ℬ)) 1 ⊤ ∧
      ¬ ∀ n : ℕ, LocCechExactAt (fermatGen k ![3, 3, 3]) (FermatRing k ![3, 3, 3])
        (locCechPiece (fermatGen k ![3, 3, 3]) (FermatRing k ![3, 3, 3]) (natPieceInt 𝒜)
          (fun _ : Fin 3 => (1 : ℤ)) (n : ℤ)) 2

end QHKernels.Spec

end
