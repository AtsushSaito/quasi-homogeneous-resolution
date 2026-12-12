module

/-
Spec/Tests.lean — TESTS of the general theorems (`HypersurfaceRationalBoth`, `RouteCTheoremO`,
`RouteCTheoremOmegaHypersurface`, the loop of route C), in the sense of unit / integration tests
of a program: closed instances whose answer is known in advance, on both sides of the criterion,
at the boundary, and in bad characteristic.

STATUS: drafted by AI, unreviewed.

Reviewing burden.  One definition that is not a statement: `ResolutionBothWith k R 𝒜 D P`
(a `Prop` with parameters, an abbreviation of the conclusion of `HypersurfaceRationalBoth`).
Every other `def` is a `Prop` statement.

T1 (unit tests of `HypersurfaceRationalBoth`).
* `FermatAlmostIsDomain`, `FermatAlmostQHSetting`, `FermatAlmostBoth` — the Fermat lemma of
  Spec/ExamplesRational.lean with the hypothesis "no exponent is zero in `k`" weakened to
  "AT MOST ONE exponent is zero in `k`" (and none is the number `0`), and with the conclusion for
  `O` and `ω` together.  This reaches bad characteristic.
* `E8AnyFieldBoth`, `E8BadCharBoth` — `x² + y³ + z⁵`, weights `(15, 10, 6)`, `d = 30 < 31`, over
  EVERY field (characteristics 2, 3, 5 included): vanishing for `O` and for `ω`.
* `CubicConeBoth` — `x³ + y³ + z³`, `3 ≠ 0`: `d = 3 = Σw`; not all `H^i(O)` vanish, all `H^i(ω)` do.
* `QuarticWeightedBoth` — `x⁴ + y⁴ + z²`, weights `(1, 1, 2)`, `2 ≠ 0` (so characteristic 3 is
  allowed): `d = 4 = Σw`, non-vanishing for `O`.
* `FermatConeBoth` — `x_1^a + … + x_N^a`, all weights `1`: vanishing for `O` iff `a < N`.  The
  boundary `d = Σw − 1`, `d = Σw`, `d = Σw + 1` is `a = N − 1, N, N + 1`; closed instances
  `ConicConeBoth` (`N = 3`, `a = 2`), `CubicConeBoth` (`a = 3`), `QuarticConeBoth` (`a = 4`), and
  for threefolds (`N = 4`) `CubicThreefoldBoth` (`a = 3`), `QuarticThreefoldBoth` (`a = 4`).
* `CubicConeChar3NotReduced` — a NEGATIVE test of a hypothesis: in characteristic 3 the ring
  `k[x, y, z]/(x³ + y³ + z³)` is not reduced (so not a domain, and the theorems do not apply).

T2 (integration tests: one singularity through the whole chain, concrete intermediate statements).
* `A1WeightedChain` — the `A_1` cone `x y = z²` with weights `(1, 3, 2)`, any field.
* `CubicConeChain` — the cubic cone, ending in non-vanishing.

T3 (a computation that does not use the hypersurface computation of local cohomology).
* `A1StdCechByHand` — for the `A_1` cone with weights `(1, 1, 1)` the Čech complex of `R` on the
  TWO elements `x, y` (they generate `R_+` up to radical, `z² = x y`) is exact in all degrees
  `n ≥ 0` at all positions `≥ 2`.  (Proof by hand: monomials.)
* `A1StdVanishingByHand` — hence `H^i(X′, O) = 0`, `i > 0`, for the named `X′`, through
  `RouteCTheoremO` applied to the family `(x, y)` instead of `(x, y, z)`.

What is NOT tested here: the meaning of `CohomologyVanishesOn` itself (no cohomology group of a
resolution is computed from the definition of sheaf cohomology; T3 is a second computation of the
ring side only); `H^0`; independence of the resolution; non-hypersurface rings; the semi-
quasi-homogeneous case.
-/
public import QHKernels.Spec.RationalOmega
public import QHKernels.Spec.ExamplesRational
public import QHKernels.Spec.RouteCM5

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- The conclusion of `HypersurfaceRationalBoth`, with the right-hand side of the criterion
replaced by a proposition `P`: there are a scheme `X′` and `π : X′ → Spec R` such that `X′` is
smooth over `k`, `π` is proper, birational and an isomorphism over the punctured cone,
(`H^i(X′, O) = 0` for all `i > 0`) iff `P`, and `H^i(X′, ⋀^D Ω_{X′/k}) = 0` for all `i > 0`.

`P = True`: all higher cohomology groups of `O` vanish.  `P = False`: not all of them vanish. -/
def ResolutionBothWith (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ) (P : Prop) : Prop :=
  ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
    Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
    IsProper π ∧
    Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
    IsIso (π ∣_ puncturedSpec 𝒜) ∧
    ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ↔ P) ∧
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
      (CommRingCat.ofHom (algebraMap k R))) D) i ⊤

/-! ### T1: unit tests of `HypersurfaceRationalBoth` -/

/-- `k` a field, `N ≥ 3`, exponents `a i ≥ 1` of which AT MOST ONE is zero in `k`.  Then
`k[x] / (∑ x_i ^ a_i)` is an integral domain and no class of a variable is zero in it.
(Example: `x² + y³ + z⁵` in characteristic 2, 3 or 5.) -/
def FermatAlmostIsDomain : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a : Fin N → ℕ), 3 ≤ N → (∀ i, a i ≠ 0) →
    (∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0) →
    IsDomain (FermatRing k a) ∧ ∀ i, fermatGen k a i ≠ 0

/-- `k` a field, exponents `a i ≥ 1` of which at most one is zero in `k`, and any grading of
`R = k[x] / (∑ x_i ^ a_i)` in which the `x_i` are homogeneous of positive degrees.  Then `R` is in
the setting `QHSetting`: finite type, `R_0 = k`, and the punctured cone is smooth over `k`.
No hypothesis on `N`.  (If `a_j = 0` in `k`, then `∂f/∂x_j = 0`, but the punctured cone is covered
by the `D(x_i)`, `i ≠ j`, since `x_j ^ a_j = − ∑_{i ≠ j} x_i ^ a_i`.) -/
def FermatAlmostQHSetting : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a : Fin N → ℕ), (∀ i, a i ≠ 0) →
    (∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0) →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k a)) [GradedAlgebra 𝒜] (w : Fin N → ℕ),
      (∀ i, 0 < w i) → (∀ i, fermatGen k a i ∈ 𝒜 (w i)) → QHSetting k (FermatRing k a) 𝒜

/-- (`HypersurfaceRationalBoth` for Fermat-type hypersurfaces, all hypotheses discharged, bad
characteristic allowed.)  `N ≥ 3`, at most one exponent `a i` is zero in `k`, weights `w i` with
`a i * w i = d > 0`, any grading `𝒜` of `R = k[x] / (∑ x_i ^ a_i)` with `x_i ∈ 𝒜 (w i)`.  Then
there is a resolution `X′ → Spec R` (smooth over `k`, proper, birational, an isomorphism off the
vertex) with: `H^i(X′, O) = 0` for all `i > 0` iff `d < Σ w_i`; and `H^i(X′, ω) = 0` for all
`i > 0`, `ω = ⋀^{N-1} Ω_{X′/k}`. -/
def FermatAlmostBoth : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (a w : Fin N → ℕ) (d : ℕ), 3 ≤ N →
    (∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0) → 0 < d → (∀ i, a i * w i = d) →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k a)) [GradedAlgebra 𝒜],
      (∀ i, fermatGen k a i ∈ 𝒜 (w i)) →
      ResolutionBothWith k (FermatRing k a) 𝒜 (N - 1) (d < ∑ i, w i)

/-- (`E_8`, EVERY field.)  `R = k[x, y, z] / (x² + y³ + z⁵)` over any field `k` — characteristics
2, 3 and 5 included: there are a grading of `R` with `x, y, z` of degrees `15, 10, 6`
(`d = 30 < 31`) and a resolution `X′ → Spec R` (smooth over `k`, proper, birational, an
isomorphism off the vertex) with `H^i(X′, O) = 0` and `H^i(X′, ⋀² Ω_{X′/k}) = 0` for all `i > 0`. -/
def E8AnyFieldBoth : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![2, 3, 5])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![2, 3, 5] i ∈ 𝒜 ((![15, 10, 6] : Fin 3 → ℕ) i)) ∧
      ResolutionBothWith k (FermatRing k ![2, 3, 5]) 𝒜 2 True

/-- (`E_8`, bad characteristic, explicitly.)  The conclusion of `E8AnyFieldBoth` for a field in
which `2 = 0` or `3 = 0` or `5 = 0`. -/
def E8BadCharBoth : Prop :=
  ∀ (k : Type u) [Field k], ((2 : k) = 0 ∨ (3 : k) = 0 ∨ (5 : k) = 0) →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![2, 3, 5])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![2, 3, 5] i ∈ 𝒜 ((![15, 10, 6] : Fin 3 → ℕ) i)) ∧
      ResolutionBothWith k (FermatRing k ![2, 3, 5]) 𝒜 2 True

/-- (Cubic cone, `O` and `ω`.)  `R = k[x, y, z] / (x³ + y³ + z³)`, `3 ≠ 0` in `k`, `x, y, z` of
degree `1` (`d = 3 = Σw`): there is a resolution `X′ → Spec R` such that NOT all `H^i(X′, O)`,
`i > 0`, vanish, while `H^i(X′, ⋀² Ω_{X′/k}) = 0` for all `i > 0`. -/
def CubicConeBoth : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k ![3, 3, 3]) 𝒜 2 False

/-- (A non-vanishing example that exists in characteristic 3.)  `R = k[x, y, z] / (x⁴ + y⁴ + z²)`,
`2 ≠ 0` in `k`, weights `(1, 1, 2)` (`d = 4 = Σw`): not all `H^i(X′, O)`, `i > 0`, vanish; all
`H^i(X′, ⋀² Ω_{X′/k})`, `i > 0`, vanish. -/
def QuarticWeightedBoth : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![4, 4, 2])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![4, 4, 2] i ∈ 𝒜 ((![1, 1, 2] : Fin 3 → ℕ) i)) ∧
      ResolutionBothWith k (FermatRing k ![4, 4, 2]) 𝒜 2 False

/-- (The boundary family.)  `R = k[x_1..x_N] / (x_1^a + … + x_N^a)`, `N ≥ 3`, `a ≠ 0` in `k`, all
weights `1` (`d = a`, `Σw = N`): there is a resolution `X′ → Spec R` with
`H^i(X′, O) = 0` for all `i > 0` iff `a < N`, and `H^i(X′, ⋀^{N-1} Ω_{X′/k}) = 0` for all `i > 0`.
(`a = N − 1`: vanishing; `a = N` and `a = N + 1`: not.) -/
def FermatConeBoth : Prop :=
  ∀ (k : Type u) [Field k] (N a : ℕ), 3 ≤ N → (a : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k fun _ : Fin N => a)) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k (fun _ : Fin N => a) i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k fun _ : Fin N => a) 𝒜 (N - 1) (a < N)

/-- (`d = Σw − 1`.)  `x² + y² + z²`, `2 ≠ 0`, weights `1`: vanishing for `O` and `ω`. -/
def ConicConeBoth : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![2, 2, 2])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![2, 2, 2] i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k ![2, 2, 2]) 𝒜 2 True

/-- (`d = Σw + 1`.)  `x⁴ + y⁴ + z⁴`, `2 ≠ 0`, weights `1`: non-vanishing for `O`, vanishing for
`ω`. -/
def QuarticConeBoth : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![4, 4, 4])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![4, 4, 4] i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k ![4, 4, 4]) 𝒜 2 False

/-- (A threefold on the vanishing side.)  `x³ + y³ + z³ + t³`, `3 ≠ 0`, weights `1`
(`d = 3 < 4`): `H^i(X′, O) = 0` and `H^i(X′, ⋀³ Ω_{X′/k}) = 0` for all `i > 0`. -/
def CubicThreefoldBoth : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3, 3])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![3, 3, 3, 3] i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k ![3, 3, 3, 3]) 𝒜 3 True

/-- (A threefold on the other side.)  `x⁴ + y⁴ + z⁴ + t⁴`, `2 ≠ 0`, weights `1` (`d = 4 = Σw`):
not all `H^i(X′, O)`, `i > 0`, vanish; all `H^i(X′, ⋀³ Ω_{X′/k})`, `i > 0`, vanish. -/
def QuarticThreefoldBoth : Prop :=
  ∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
    ∃ (𝒜 : ℕ → Submodule k (FermatRing k ![4, 4, 4, 4])) (_ : GradedAlgebra 𝒜),
      (∀ i, fermatGen k ![4, 4, 4, 4] i ∈ 𝒜 1) ∧
      ResolutionBothWith k (FermatRing k ![4, 4, 4, 4]) 𝒜 3 False

/-- (Negative test of a hypothesis.)  In characteristic 3 the ring `k[x, y, z] / (x³ + y³ + z³)`
is not reduced (`x³ + y³ + z³ = (x + y + z)³`).  So it is not a domain and
`HypersurfaceRationalBoth` says nothing about it. -/
def CubicConeChar3NotReduced : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) = 0 → ¬ IsReduced (FermatRing k ![3, 3, 3])

/-! ### T2: integration tests -/

/-- (Integration test: the `A_1` cone with weights `(1, 3, 2)` through the whole chain.)
`k` any field, `R = k[x, y, z] / (x y − z²)` graded by `𝒜` with `x, y, z` of degrees `1, 3, 2`,
`Ρ` = the non-zero homogeneous elements of positive degree.  Then there are, in this order:

1. a starting stage `s` (`B = R[s]`), valid for `Ρ`, which is NOT free on its good set;
2. a step datum `D` from `s` whose largest stabiliser index is `n = 3` and whose cyclic quotient
   has order `r = 3`; the stage `D.next` after the step is valid, its stabiliser indices are
   `≤ 3`, and every index value `n′` on its good set has `(n′, |𝒩′_{n′}|) < (3, |𝒩_3|)`
   lexicographically (the measure drops);
3. a stage `t` reachable from `D.next`, valid and free on its good set;
4. a ray subring `(S, ℬ, φ)` of `t` and `ψ : R → ℬ_0` with `φ ∘ ψ = θ`; put `X′ = Proj ℬ`,
   `π = rayProjMap ℬ ψ`;
5. `X′` is smooth over `k`; `π` is proper, birational, and an isomorphism over the punctured cone;
6. ring side for `O`: the degree-`n` part of the Čech complex of `R` on `x, y, z` is exact at
   every position `p ≥ 2`, for every `n ≥ 0`;
7. `H^i(X′, O) = 0` for all `i > 0`;
8. ring side for `ω`: the degree-`n` part of the Čech complex of `⋀² Ω_{R/k}` on `x, y, z` is
   exact at every position `p ≥ 2`, for every `n > 0`;
9. `H^i(X′, ⋀² Ω_{X′/k}) = 0` for all `i > 0`. -/
def A1WeightedChain : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 3 2 →
    ∃ s : RouteCStage k (A1Cone k),
      s.IsStart 𝒜 ∧
      s.Valid {ρ : A1Cone k | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
      ¬ s.Free ∧
      ∃ D : RouteCStep s,
        D.n = 3 ∧ D.r = 3 ∧
        D.next.Valid {ρ : A1Cone k | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
        (∀ P' ∈ D.next.G, (stabLattice D.next.𝒜 P').index ≤ 3) ∧
        (∀ n' : ℕ, (∃ P' ∈ D.next.G, (stabLattice D.next.𝒜 P').index = n') →
          Prod.Lex (· < ·) (· < ·) (n', (stepExtremal D.next.𝒜 D.next.G n').ncard)
            (3, (stepExtremal s.𝒜 s.G 3).ncard)) ∧
        ∃ t : RouteCStage k (A1Cone k),
          RouteCReach D.next t ∧
          t.Valid {ρ : A1Cone k | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
          t.Free ∧
          ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S)
            (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A) (ψ : A1Cone k →+* ℬ 0),
            IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) ∧
            (∀ ρ : A1Cone k, φ (ψ ρ : S) = t.θ ρ) ∧
            Smooth (rayProjMap ℬ ψ ≫
              Spec.map (CommRingCat.ofHom (algebraMap k (A1Cone k)))) ∧
            IsProper (rayProjMap ℬ ψ) ∧
            Scheme.BirationalOver (rayProjMap ℬ ψ) (𝟙 (Spec (CommRingCat.of (A1Cone k)))) ∧
            IsIso (rayProjMap ℬ ψ ∣_ puncturedSpec 𝒜) ∧
            (∀ (n : ℕ) (p : ℕ), 2 ≤ p →
              LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i))
                (A1Cone k)
                (locCechPiece
                  (fun i => Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i))
                  (A1Cone k) (natPieceInt 𝒜)
                  (fun i => (((![1, 3, 2] : Fin 3 → ℕ) i : ℕ) : ℤ)) (n : ℤ)) p) ∧
            (∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤) ∧
            (∀ (n : ℤ), 0 < n → ∀ p : ℕ, 2 ≤ p →
              LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i))
                (⋀[A1Cone k]^2 Ω[(A1Cone k)⁄k])
                (locCechPiece
                  (fun i => Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i)) _
                  (hypOmegaPiece (M := 2) (f := a1Eq k) 𝒜 ![1, 3, 2])
                  (fun i => (((![1, 3, 2] : Fin 3 → ℕ) i : ℕ) : ℤ)) n) p) ∧
            ∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (rayProjMap ℬ ψ ≫
              Spec.map (CommRingCat.ofHom (algebraMap k (A1Cone k)))) 2) i ⊤

/-- (Integration test on the non-vanishing side: the cubic cone.)  `k` a field with `3 ≠ 0`,
`R = k[x, y, z] / (x³ + y³ + z³)` graded by `𝒜` with `x, y, z` of degree `1`.  Then there are:
a starting stage `s`, valid; a stage `t` reachable from `s`, valid and free on its good set; a ray
subring `(S, ℬ, φ)` of `t` and `ψ` with `φ ∘ ψ = θ`; `X′ = Proj ℬ` is smooth over `k` and
`π = rayProjMap ℬ ψ` is proper, birational, an isomorphism over the punctured cone;
ring side for `O`: NOT every degree-`n` part (`n ≥ 0`) of the Čech complex of `R` on `x, y, z` is
exact at every position `p ≥ 2`; NOT all `H^i(X′, O)`, `i > 0`, vanish;
ring side for `ω`: exactness for all `n > 0`, `p ≥ 2`; and `H^i(X′, ⋀² Ω_{X′/k}) = 0`, `i > 0`.

It does NOT say how many steps lead from `s` to `t` (for these weights: none is needed). -/
def CubicConeChain : Prop :=
  ∀ (k : Type u) [Field k], (3 : k) ≠ 0 →
    ∀ (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) [GradedAlgebra 𝒜],
    (∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) →
    ∃ s : RouteCStage k (FermatRing k ![3, 3, 3]),
      s.IsStart 𝒜 ∧
      s.Valid {ρ : FermatRing k ![3, 3, 3] | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
      ∃ t : RouteCStage k (FermatRing k ![3, 3, 3]),
        RouteCReach s t ∧
        t.Valid {ρ : FermatRing k ![3, 3, 3] | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
        t.Free ∧
        ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S)
          (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A) (ψ : FermatRing k ![3, 3, 3] →+* ℬ 0),
          IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) ∧
          (∀ ρ : FermatRing k ![3, 3, 3], φ (ψ ρ : S) = t.θ ρ) ∧
          Smooth (rayProjMap ℬ ψ ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k ![3, 3, 3])))) ∧
          IsProper (rayProjMap ℬ ψ) ∧
          Scheme.BirationalOver (rayProjMap ℬ ψ)
            (𝟙 (Spec (CommRingCat.of (FermatRing k ![3, 3, 3])))) ∧
          IsIso (rayProjMap ℬ ψ ∣_ puncturedSpec 𝒜) ∧
          (¬ ∀ (n : ℕ) (p : ℕ), 2 ≤ p →
            LocCechExactAt
              (fun i => Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]}) (MvPolynomial.X i))
              (FermatRing k ![3, 3, 3])
              (locCechPiece
                (fun i => Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]})
                  (MvPolynomial.X i))
                (FermatRing k ![3, 3, 3]) (natPieceInt 𝒜)
                (fun _ : Fin 3 => (1 : ℤ)) (n : ℤ)) p) ∧
          (¬ ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤) ∧
          (∀ (n : ℤ), 0 < n → ∀ p : ℕ, 2 ≤ p →
            LocCechExactAt
              (fun i => Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]}) (MvPolynomial.X i))
              (⋀[FermatRing k ![3, 3, 3]]^2 Ω[(FermatRing k ![3, 3, 3])⁄k])
              (locCechPiece
                (fun i => Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]})
                  (MvPolynomial.X i)) _
                (hypOmegaPiece (M := 2) (f := fermatEq k ![3, 3, 3]) 𝒜 (fun _ => 1))
                (fun _ : Fin 3 => (1 : ℤ)) n) p) ∧
          ∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (rayProjMap ℬ ψ ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (FermatRing k ![3, 3, 3])))) 2) i ⊤

/-! ### T3: a computation by hand -/

/-- (By hand.)  `k` any field, `R = k[x, y, z] / (x y − z²)` graded with `x, y, z` of degree `1`.
For every degree `n ≥ 0` and every position `p ≥ 2` the degree-`n` part of the augmented Čech
complex of `R` on the TWO elements `x, y` is exact at `p`.

(Position `2`: `R[1/(x y)]_n = R[1/x]_n + R[1/y]_n` for `n ≥ 0` — a monomial
`x^a y^b z^e / (x y)^m` of degree `a + b + e − 2 m ≥ 0` can be rewritten, using `z² = x y`, with
`a ≥ m` or `b ≥ m`.  Positions `≥ 3`: there are no cochains.)  The proof does not use
`HypersurfaceLocCechIff` or any other computation of local cohomology. -/
def A1StdCechByHand : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ (n : ℕ) (p : ℕ), 2 ≤ p →
      LocCechExactAt (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k)
        (locCechPiece (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (A1Cone k) (natPieceInt 𝒜)
          (fun _ => (1 : ℤ)) (n : ℤ)) p

/-- (`H^i(X′, O) = 0` for the `A_1` cone, through the family `(x, y)`.)  `k` any field, the `A_1`
cone with `x, y, z` of degree `1`, `s` a starting stage valid for the non-zero homogeneous
elements of positive degree, `t` ANY stage reachable from `s`, `(S, ℬ, φ)` any ray subring of
`t`, `X′ = Proj ℬ`.  Then `H^i(X′, O_{X′}) = 0` for all `i > 0`.

In the proof: `RouteCTheoremO` for the family `(x, y)` and `A1StdCechByHand`; the hypersurface
computation `HypersurfaceLocCechIff` is not used. -/
def A1StdVanishingByHand : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 1 1 → ∀ (s t : RouteCStage k (A1Cone k)),
    s.IsStart 𝒜 → s.Valid {ρ : A1Cone k | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} → RouteCReach s t →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] t.A), IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) →
      ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤

end QHKernels.Spec

end
