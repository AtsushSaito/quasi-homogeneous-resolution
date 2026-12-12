module

/-
Spec/GradedDuality.lean — statement drafts for graded local duality over a weighted polynomial
ring, at the level of graded pieces and dimensions (docs/notes-ja/rationality-route-c-2026-12-10.md,
T4, T7, (S-Hyp); lean/PLAN-rationality.md, package W4 and the sharp form of G3/G4).

STATUS: drafted by AI, unreviewed.  Compiles.  Proof drafts are in QHKernels/Foundations/GradedDuality/*.lean
(they compile locally; draft, not verified).

Setting.  `k` a field (any characteristic), `P = k[x_1..x_N] = MvPolynomial (Fin N) k`,
`deg x_i = w i`, `σ = Σ w i`, `m = (x_1..x_N)`.

Model.  Everything is written inside the Laurent polynomial ring
`L = k[x_1^{±1}..x_N^{±1}] = AddMonoidAlgebra k (Fin N → ℤ)` (`Laurent k N`), with the inclusion
`polyToLaurent : P → L`, `x_i ↦ x_i`.
* `laurentPiece k w S n` — the `k`-span of the Laurent monomials `x^a` with `a i ≥ 0` for
  `i ∉ S` and `Σ w i * a i = n`: the degree-`n` part of the localisation `P[x_i⁻¹ : i ∈ S]`.
  That `L` is the localisation of `P` at `x_1⋯x_N` is the statement `LaurentIsLocalization`;
  the same for the intermediate rings `P[x_i⁻¹ : i ∈ S]` is NOT stated (it is used only as the
  reading of the definition).
* The augmented Čech complex of `P` on `x_1..x_N` ends with
  `⊕_{i<j} P[x_l⁻¹ : l ≠ i, j] → ⊕_i P[x_l⁻¹ : l ≠ i] → L`.
  Only these last two differentials are defined: `cechTopD` (`g ↦ Σ_i (-1)^i g_i`) and
  `cechPrevD` (sign of the entry `{i, j}` in the component `i`: `(-1)^(number of l ≠ i, j below j)`),
  the standard signs of the alternating Čech complex.
* `topBoundary k w n` — the sum of the pieces `laurentPiece k w {i}ᶜ n`, i.e. the image of the
  last differential in degree `n`; `[H^N_m(P)]_n` is `laurentPiece k w univ n` modulo it.
* For `f ∈ P` the Čech complex of `R = P/(f)` on the classes of the `x_i` is taken to be
  `Č(x; P) ⊗_P P/(f) = Č(x; P) / f·Č(x; P)` (the definition of the Čech complex of a module
  as `Č(x; P) ⊗_P M`).  `hypCocycles`, `hypCoboundaries` are the cocycles and coboundaries of
  that quotient complex in cohomological degree `N - 1` and internal degree `n`, pulled back
  to `⊕_i P[x_l⁻¹ : l ≠ i]`.  That `P[x_S⁻¹]/f` is the localisation of `R` is NOT stated.

Statements.
* `LaurentIsLocalization` — `L` is the localisation of `P` at `x_1⋯x_N`.
* `PolyTopLocalCohBasis` — `[H^N_m(P)]_n` has the basis of the classes of the monomials `x^a`
  with all `a i ≤ -1`, `Σ w i * a i = n` (any weights).
* `PolyTopLocalCohFinrank` — for positive weights it is finite-dimensional, of dimension the
  number of such monomials.
* `PolyTopLocalDuality` — the residue pairing `P_e × [H^N_m(P)]_{-σ-e} → k`,
  `(p, z) ↦ coefficient of x_1⁻¹⋯x_N⁻¹ in p·z`, is well defined and perfect (positive weights).
* `HypersurfaceTopLocalCohDim` — `f ≠ 0` weighted homogeneous of degree `d`, positive weights:
  `dim_k [H^{N-1}_m(P/(f))]_n = dim_k (P/(f))_{d-σ-n}`, both finite.
* `HypersurfaceAInvariant` — consequence: `[H^{N-1}_m(P/(f))]_n = 0` for `n > d - σ`, and for
  `d > 0` the piece of degree `d - σ` is one-dimensional: `a(R) = d - σ`.
* `HypersurfaceResidueDuality` — the same with the pairing: `R_e × [H^{N-1}_m(R)]_{d-σ-e} → k`,
  `⟨p, [g]⟩ = Res (p · (Σ (-1)^i g_i) / f)`, is well defined and perfect.
* `HypersurfaceTopCechVanishes` — `[H^N_m(P/(f))]_n = 0` in the same Čech form.

Not stated: the lower local cohomology of `P` and of `P/(f)` (packages G3, G4, in
Spec/GradedCech.lean, with a different presentation of the Čech complex: unordered cochains in
the fraction field of a domain; no comparison between the two presentations is stated);
`ω_R ≅ R(d - σ)` as an isomorphism of graded modules (only the dimensions of the pieces);
duality for modules with a finite free resolution (T7 in general); any comparison with Mathlib's
`localCohomology`.  No hypothesis that `P/(f)` is a domain, reduced, or that `N ≥ 1`.
-/
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace QHKernels.Spec

universe u

/-- The Laurent polynomial ring `k[x_1^{±1}..x_N^{±1}]`: the group algebra of `ℤ^N`.
`AddMonoidAlgebra.single a c` is the monomial `c x^a`. -/
abbrev Laurent (k : Type u) [CommRing k] (N : ℕ) : Type u := AddMonoidAlgebra k (Fin N → ℤ)

/-- The inclusion `k[x_1..x_N] → k[x_1^{±1}..x_N^{±1}]`, `x_i ↦ x_i`. -/
noncomputable def polyToLaurent (k : Type u) [CommRing k] (N : ℕ) :
    MvPolynomial (Fin N) k →ₐ[k] Laurent k N :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (Pi.single i 1) 1

/-- The weighted degree `Σ w i * a i` of the Laurent monomial `x^a`. -/
def laurentDeg {N : ℕ} (w : Fin N → ℕ) (a : Fin N → ℤ) : ℤ := ∑ i, (w i : ℤ) * a i

/-- Degree-`n` part of `k[x_1..x_N][x_i⁻¹ : i ∈ S]` inside the Laurent polynomial ring: the
`k`-span of the monomials `x^a` with `a i ≥ 0` for `i ∉ S` and weighted degree `n`. -/
noncomputable def laurentPiece (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ)
    (S : Set (Fin N)) (n : ℤ) : Submodule k (Laurent k N) :=
  Submodule.span k ((fun a => AddMonoidAlgebra.single a (1 : k)) ''
    {a | (∀ i, i ∉ S → 0 ≤ a i) ∧ laurentDeg w a = n})

/-- The exponents of the monomials `x^a` with all `a i ≤ -1` and weighted degree `n`. -/
def negExponents {N : ℕ} (w : Fin N → ℕ) (n : ℤ) : Set (Fin N → ℤ) :=
  {a | (∀ i, a i ≤ -1) ∧ laurentDeg w a = n}

/-- Degree-`n` part of the image of the last differential of the augmented Čech complex of
`k[x_1..x_N]` on `x_1..x_N`: the sum over `i` of the degree-`n` parts of
`k[x][x_l⁻¹ : l ≠ i]`.  `[H^N_m(P)]_n = laurentPiece k w univ n / topBoundary k w n`. -/
noncomputable def topBoundary (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ) (n : ℤ) :
    Submodule k (Laurent k N) :=
  ⨆ i : Fin N, laurentPiece k w {i}ᶜ n

/-- The residue: the coefficient of `x_1⁻¹⋯x_N⁻¹`. -/
noncomputable def laurentResidue {k : Type u} [CommRing k] {N : ℕ} (z : Laurent k N) : k :=
  z.coeff fun _ => -1

/-- The last differential of the augmented Čech complex, `⊕_i P[x_l⁻¹ : l ≠ i] → L`:
`g ↦ Σ_i (-1)^i g_i` (the component `i` is the one where `x_i` is not inverted). -/
noncomputable def cechTopD (k : Type u) [CommRing k] (N : ℕ) :
    (Fin N → Laurent k N) →ₗ[k] Laurent k N :=
  ∑ i : Fin N, ((-1 : ℤ) ^ (i : ℕ)) • LinearMap.proj i

/-- The sign with which the entry `{i, j}` (neither `x_i` nor `x_j` inverted) enters the
component `i` of the differential `cechPrevD`: `(-1)^(number of l ≠ i, j with l < j)`, which is
`(-1)^j` for `j < i` and `(-1)^(j-1)` for `i < j`; `0` for `i = j`. -/
def cechPrevSign {N : ℕ} (i j : Fin N) : ℤ :=
  if j < i then (-1) ^ (j : ℕ) else if i < j then -(-1) ^ (j : ℕ) else 0

/-- The last but one differential of the augmented Čech complex,
`⊕_{i<j} P[x_l⁻¹ : l ≠ i, j] → ⊕_i P[x_l⁻¹ : l ≠ i]`.  A cochain is written as a function
`h : Fin N → Fin N → L` of which only the entries `h i j` with `i < j` are used. -/
noncomputable def cechPrevD (k : Type u) [CommRing k] (N : ℕ) :
    (Fin N → Fin N → Laurent k N) →ₗ[k] (Fin N → Laurent k N) :=
  LinearMap.pi fun i => ∑ j : Fin N,
    cechPrevSign i j •
      ((LinearMap.proj (max i j) : (Fin N → Laurent k N) →ₗ[k] Laurent k N).comp
        (LinearMap.proj (min i j) : (Fin N → Fin N → Laurent k N) →ₗ[k] (Fin N → Laurent k N)))

/-- Cocycles of `Č(x; P)/f·Č(x; P)` in cohomological degree `N - 1` and internal degree `n`,
as a subspace of `⊕_i P[x_l⁻¹ : l ≠ i]_n`: the `g` with `Σ_i (-1)^i g_i ∈ f·L_{n-d}`.
(`d` is the degree of `f`.) -/
noncomputable def hypCocycles (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (d : ℕ) (n : ℤ) : Submodule k (Fin N → Laurent k N) :=
  Submodule.pi Set.univ (fun i : Fin N => laurentPiece k w {i}ᶜ n) ⊓
    Submodule.comap (cechTopD k N)
      (Submodule.map (LinearMap.mulLeft k (polyToLaurent k N f)) (laurentPiece k w Set.univ (n - d)))

/-- Coboundaries of `Č(x; P)/f·Č(x; P)` in cohomological degree `N - 1` and internal degree
`n`, pulled back to `⊕_i P[x_l⁻¹ : l ≠ i]_n`: the `cechPrevD h + f·g'` with
`h i j ∈ P[x_l⁻¹ : l ≠ i, j]_n` and `g' i ∈ P[x_l⁻¹ : l ≠ i]_{n-d}`. -/
noncomputable def hypCoboundaries (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (d : ℕ) (n : ℤ) : Submodule k (Fin N → Laurent k N) :=
  Submodule.map (cechPrevD k N)
      (Submodule.pi Set.univ fun i : Fin N =>
        Submodule.pi Set.univ fun j : Fin N => laurentPiece k w {i, j}ᶜ n) ⊔
    Submodule.map (LinearMap.pi fun i : Fin N =>
        (LinearMap.mulLeft k (polyToLaurent k N f)).comp (LinearMap.proj i))
      (Submodule.pi Set.univ fun i : Fin N => laurentPiece k w {i}ᶜ (n - d))

/-- `[H^{N-1}_m(P/(f))]_n` in the Čech form of the header: cocycles modulo coboundaries. -/
abbrev HypTopLocalCoh (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (d : ℕ) (n : ℤ) : Type u :=
  ↥(hypCocycles k w f d n) ⧸
    Submodule.comap (hypCocycles k w f d n).subtype (hypCoboundaries k w f d n)

/-- The degree-`j` part of `k[x_1..x_N]/(f)` (`j ∈ ℤ`): the image of the weighted homogeneous
polynomials of degree `j`; zero for `j < 0`. -/
noncomputable def hypPiece (k : Type u) [CommRing k] {N : ℕ} (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (j : ℤ) :
    Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
  if 0 ≤ j then
    Submodule.map (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap
      (MvPolynomial.weightedHomogeneousSubmodule k w j.toNat)
  else ⊥

/-- The Laurent polynomial ring is the localisation of `k[x_1..x_N]` at `x_1⋯x_N` (via
`polyToLaurent`).  `k` any commutative ring. -/
def LaurentIsLocalization : Prop :=
  ∀ (k : Type u) [CommRing k] (N : ℕ),
    @IsLocalization.Away (MvPolynomial (Fin N) k) _
      (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) k)) (Laurent k N) _
      (polyToLaurent k N).toRingHom.toAlgebra

/-- (T4, top degree) `[H^N_m(P)]_n` has the basis of the classes of the monomials `x^a`, all
`a i ≤ -1`, of weighted degree `n`: every Laurent polynomial of degree `n` is congruent modulo
`topBoundary` to exactly one `k`-linear combination of these monomials.  Any weights (zero
allowed), any `N` (for `N = 0`: `H^0_m(k) = k`). -/
def PolyTopLocalCohBasis : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (n : ℤ),
    ∀ z ∈ laurentPiece k w Set.univ n,
      ∃! c : (Fin N → ℤ) →₀ k, (↑c.support ⊆ negExponents w n) ∧
        z - c.sum (fun a r => AddMonoidAlgebra.single a r) ∈ topBoundary k w n

/-- For positive weights `[H^N_m(P)]_n` is finite-dimensional and its dimension is the number of
exponents `a` with all `a i ≤ -1` and `Σ w i * a i = n`. -/
def PolyTopLocalCohFinrank : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) → ∀ n : ℤ,
    (negExponents w n).Finite ∧
    Module.Finite k (↥(laurentPiece k w Set.univ n) ⧸
      Submodule.comap (laurentPiece k w Set.univ n).subtype (topBoundary k w n)) ∧
    Module.finrank k (↥(laurentPiece k w Set.univ n) ⧸
      Submodule.comap (laurentPiece k w Set.univ n).subtype (topBoundary k w n)) =
      Nat.card ↥(negExponents w n)

/-- (T7 (i)) The residue pairing `P_e × [H^N_m(P)]_{-σ-e} → k`, `⟨p, z⟩ = Res (p·z)`,
`σ = Σ w i`, weights positive.
1. It is defined on the quotient: the residue vanishes on `topBoundary` in every degree, and
   `topBoundary` is stable under multiplication by homogeneous polynomials.
2. `z ↦ ⟨·, z⟩` is onto the dual of `P_e`.
3. Its kernel on Laurent polynomials of degree `-σ-e` is `topBoundary`.
4. No non-zero `p ∈ P_e` pairs to zero with everything.
So `[H^N_m(P)]_{-σ-e} ≅ Hom_k(P_e, k)`, compatibly with multiplication by polynomials. -/
def PolyTopLocalDuality : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) →
    ((∀ (m : ℤ), ∀ z ∈ topBoundary k w m, laurentResidue z = 0) ∧
      (∀ (m : ℤ) (e : ℕ), ∀ p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e,
        ∀ z ∈ topBoundary k w m, polyToLaurent k N p * z ∈ topBoundary k w (m + e))) ∧
    ∀ e : ℕ,
      (∀ φ : Module.Dual k ↥(MvPolynomial.weightedHomogeneousSubmodule k w e),
        ∃ z ∈ laurentPiece k w Set.univ (-(∑ i, (w i : ℤ)) - e),
          ∀ p, φ p = laurentResidue (polyToLaurent k N p.1 * z)) ∧
      (∀ z ∈ laurentPiece k w Set.univ (-(∑ i, (w i : ℤ)) - e),
        (∀ p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e,
          laurentResidue (polyToLaurent k N p * z) = 0) ↔
        z ∈ topBoundary k w (-(∑ i, (w i : ℤ)) - e)) ∧
      (∀ p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e,
        (∀ z ∈ laurentPiece k w Set.univ (-(∑ i, (w i : ℤ)) - e),
          laurentResidue (polyToLaurent k N p * z) = 0) → p = 0)

/-- ((S-Hyp), sharp form of G4 in top degree) `f ≠ 0` weighted homogeneous of degree `d` in
`k[x_1..x_N]`, weights positive, `R = k[x]/(f)`:
`dim_k [H^{N-1}_m(R)]_n = dim_k R_{d-σ-n}`, and both are finite.  `[H^{N-1}_m(R)]_n` is
`HypTopLocalCoh` (see the header for what this is and is not).  No hypothesis on `R` (domain,
reduced, isolated singularity), on the characteristic, on `N` or on `d` (`d = 0`: `R = 0`,
both sides are `0`). -/
def HypersurfaceTopLocalCohDim : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) →
    ∀ (d : ℕ) (f : MvPolynomial (Fin N) k), MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 →
    ∀ n : ℤ,
      Module.Finite k (HypTopLocalCoh k w f d n) ∧
      Module.Finite k ↥(hypPiece k w f ((d : ℤ) - ∑ i, (w i : ℤ) - n)) ∧
      Module.finrank k (HypTopLocalCoh k w f d n) =
        Module.finrank k ↥(hypPiece k w f ((d : ℤ) - ∑ i, (w i : ℤ) - n))

/-- (`a(R) = d - σ`) In the situation of `HypersurfaceTopLocalCohDim`:
`[H^{N-1}_m(R)]_n = 0` for `n > d - σ` (every cocycle is a coboundary), and if `d > 0` the piece
of degree `d - σ` has dimension `1`. -/
def HypersurfaceAInvariant : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) →
    ∀ (d : ℕ) (f : MvPolynomial (Fin N) k), MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 →
      (∀ n : ℤ, (d : ℤ) - ∑ i, (w i : ℤ) < n →
        hypCocycles k w f d n ≤ hypCoboundaries k w f d n) ∧
      (0 < d → Module.finrank k (HypTopLocalCoh k w f d ((d : ℤ) - ∑ i, (w i : ℤ))) = 1)

/-- (Graded local duality for the hypersurface, with the pairing.)  In the situation of
`HypersurfaceTopLocalCohDim`, for `e ≥ 0` and `n = d - σ - e`: the pairing
`R_e × [H^{N-1}_m(R)]_n → k`, `⟨p, [g]⟩ = Res (p · u)` with `u = (Σ_i (-1)^i g_i) / f`, is
well defined and perfect.
1. For a cocycle `g` the quotient `u` exists and is unique.
2. `Res (p · u) = 0` for every multiple `p` of `f` (so the pairing is defined on `R = P/(f)`),
   and `Res (p · u) = 0` for all homogeneous `p` of degree `e` iff `g` is a coboundary (so it is
   defined on cohomology, with zero kernel there).
3. Every linear form on `P_e` that kills the multiples of `f` is `⟨·, [g]⟩` for a cocycle `g`.
So `[H^{N-1}_m(R)]_n ≅ Hom_k(R_{d-σ-n}, k)`.  Multiplying `g` by a polynomial `r` multiplies `u`
by `r`, so `⟨p, r·[g]⟩ = ⟨p·r, [g]⟩` is visible from the formula; it is not a separate clause.
For `d - σ - n < 0` see `HypersurfaceAInvariant`.  Not stated: any identification of the
canonical module with differential forms. -/
def HypersurfaceResidueDuality : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) →
    ∀ (d : ℕ) (f : MvPolynomial (Fin N) k), MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 →
    ∀ (n : ℤ) (e : ℕ), (e : ℤ) = (d : ℤ) - ∑ i, (w i : ℤ) - n →
      (∀ g ∈ hypCocycles k w f d n, ∃! u, polyToLaurent k N f * u = cechTopD k N g) ∧
      (∀ g ∈ hypCocycles k w f d n, ∀ u, polyToLaurent k N f * u = cechTopD k N g →
        (∀ p ∈ Ideal.span {f}, laurentResidue (polyToLaurent k N p * u) = 0) ∧
        ((∀ p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e,
            laurentResidue (polyToLaurent k N p * u) = 0) ↔
          g ∈ hypCoboundaries k w f d n)) ∧
      (∀ φ : Module.Dual k ↥(MvPolynomial.weightedHomogeneousSubmodule k w e),
        (∀ p : ↥(MvPolynomial.weightedHomogeneousSubmodule k w e),
          p.1 ∈ Ideal.span {f} → φ p = 0) →
        ∃ g ∈ hypCocycles k w f d n, ∃ u, polyToLaurent k N f * u = cechTopD k N g ∧
          ∀ p, φ p = laurentResidue (polyToLaurent k N p.1 * u))

/-- (`H^N_m(P/(f)) = 0`, Čech form) `f ≠ 0` weighted homogeneous of degree `d`, weights
positive: the top term of `Č(x; P)/f·Č(x; P)` is a coboundary in every degree, i.e. every
Laurent polynomial of degree `n` is `f·u` plus an element of `topBoundary`.  With
`HypersurfaceTopLocalCohDim` this is `dim [H^i_m(R)]_n = dim [Ext^{N-i}_P(R, P)]_{-n-σ}` for
`i = N, N - 1`, with `Ext` computed from `0 → P(-d) → P`; the cases `i ≤ N - 2` are not
stated here. -/
def HypersurfaceTopCechVanishes : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ), (∀ i, 0 < w i) →
    ∀ (d : ℕ) (f : MvPolynomial (Fin N) k), MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 →
    ∀ n : ℤ, ∀ z ∈ laurentPiece k w Set.univ n,
      ∃ u ∈ laurentPiece k w Set.univ (n - d),
        z - polyToLaurent k N f * u ∈ topBoundary k w n

end QHKernels.Spec
