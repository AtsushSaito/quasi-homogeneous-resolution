module

/-
Spec/OmegaDuality.lean — statement drafts: the "Gorenstein-type" bridge from the ω-side Čech
condition of Spec/GeneralOmega.lean to the Čech complex (local cohomology) of `R` itself, for a
GENERAL graded ring `R`, and its corollaries.

STATUS: drafted by AI, unreviewed.  Proof drafts are in QHKernels/OmegaDuality/ (they compile
locally; draft, not verified).

Reviewing burden.  One abbreviation that is a `Prop` with parameters (`TopFormGenerator`); every
other `def` is a `Prop` statement.  No proof inside.

Convention for the shift `a`.  A "generator of top forms off the vertex" is an `R`-linear map
`ρ : ⋀^D Ω_{R/k} → R` that maps the degree-`n` part `kaehlerTopPieceInt k 𝒜 D n` into the
degree-`(n + a)` part of `R` and becomes an isomorphism after inverting any homogeneous element of
positive degree (on the punctured spectrum: `ω ≅ O(a)`, `ω_n ≅ R_{n + a}`).  For a hypersurface
`k[x]/(f)` the residue map of Spec/RationalOmega.lean has `a = d - Σ w` (the a-invariant); for a
complete intersection `a = Σ d_j - Σ w_i` (Spec/OmegaDualityCI.lean).

"Isomorphism after inverting `x`" is stated element-wise, without localisations:
* the kernel of `ρ` is `x`-power torsion (injective after inverting `x`);
* for every `r : R` some `x ^ m * r` is in the range of `ρ` (surjective after inverting `x`).
No homogeneity is asked of the preimages: it follows from the grading (`OmegaCechDuality`).

Statements.
* `OmegaCechDuality` — (A): `(R, 𝒜)` an ℕ-graded `k`-algebra (`k` any commutative ring), `f j ∈
  R_{deg j}` ANY family of homogeneous elements (no finiteness, no positivity, no radical
  condition), `ρ` of shift `a` that is an isomorphism after inverting each `f j`.  Then for every
  degree `n : ℤ` and every position `p ≥ 2`: the degree-`n` part of the augmented Čech complex of
  `⋀^D Ω_{R/k}` on the `f j` is exact at `p` iff the degree-`(n + a)` part of that of `R` is.
  Positions `0`, `1` are NOT covered: there `ρ` itself, not only its localisations, matters
  (position `p ≥ 2` only involves the modules `M[1/f_σ]` with `σ ≠ ∅`; for `p = 1` the term `M`
  itself occurs).
* `GorensteinTypeRationalBoth` — (B): `GeneralRationalBoth` with the ω side rewritten: for the
  SAME `X′`, `H^{i+1}(X′, O) = 0` iff the Čech complex of `R` is exact at `i + 2` in all degrees
  `n ≥ 0`, and `H^{i+1}(X′, ⋀^D Ω) = 0` iff it is exact at `i + 2` in all degrees `n > a`.
* `CMGorensteinTypeRational` — the Cohen–Macaulay case: if for one family the Čech complex of `R`
  is exact at the positions `2 ≤ p < D` (all degrees), at `D` in the degrees `> a`, not exact at
  `D` in degree `a`, and exact at the positions `> D` in the degrees `≥ a` (the shape of
  `CompleteIntersectionLocalCohomology`), then `H^i(X′, ω) = 0` for all `i > 0`
  (Grauert–Riemenschneider type vanishing) and `(∀ i > 0, H^i(X′, O) = 0) ⇔ a < 0`.

Not stated: that a `ρ` with these properties exists for a Gorenstein `R` (for complete
intersections see Spec/OmegaDualityCI.lean); that `PuncturedTopTorsion k 𝒜 D` follows from the
existence of `ρ` (true for `D ≥ 1` and `R` of finite type; kept as a hypothesis); `H^0`.
-/
public import QHKernels.Spec.GeneralOmega

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u v

/-- "`ρ` generates the top forms off the vertex, with shift `a`": `ρ : ⋀^D Ω_{R/k} → R` maps the
degree-`n` part into the degree-`(n + a)` part of `R`, and for every homogeneous `x` of positive
degree the kernel of `ρ` is `x`-power torsion and every `r : R` has some `x ^ m * r` in the range
of `ρ` (`ρ` is an isomorphism after inverting `x`). -/
def TopFormGenerator (k : Type u) [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) (D : ℕ) (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R) : Prop :=
  (∀ n : ℤ, ∀ y ∈ kaehlerTopPieceInt k 𝒜 D n, ρ y ∈ natPieceInt 𝒜 (n + a)) ∧
  (∀ (e : ℕ) (x : R), 0 < e → x ∈ 𝒜 e → ∀ y : ⋀[R]^D Ω[R⁄k], ρ y = 0 → ∃ m : ℕ, x ^ m • y = 0) ∧
  (∀ (e : ℕ) (x : R), 0 < e → x ∈ 𝒜 e → ∀ r : R, ∃ m : ℕ, ∃ y : ⋀[R]^D Ω[R⁄k], ρ y = x ^ m * r)

/-- ((A), the bridge.)  `(R, 𝒜)` an ℕ-graded algebra over a commutative ring `k`, `D` a natural
number, `f j ∈ R_{deg j}` a family of homogeneous elements, `ρ : ⋀^D Ω_{R/k} → R` linear, `a` an
integer, such that
* `ρ` maps the degree-`n` part of `⋀^D Ω_{R/k}` into the degree-`(n + a)` part of `R`;
* the kernel of `ρ` is `f j`-power torsion, for every `j`;
* for every `j` and `r : R` some `f j ^ m * r` is in the range of `ρ`.
Then for every degree `n` and every position `p ≥ 2` the degree-`n` part of the augmented Čech
complex of `⋀^D Ω_{R/k}` on the `f j` is exact at `p` iff the degree-`(n + a)` part of that of
`R` is. -/
def OmegaCechDuality : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ) (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R)
    (J : Type) [LinearOrder J] (f : J → R) (deg : J → ℕ),
    (∀ j, f j ∈ 𝒜 (deg j)) →
    (∀ n : ℤ, ∀ y ∈ kaehlerTopPieceInt k 𝒜 D n, ρ y ∈ natPieceInt 𝒜 (n + a)) →
    (∀ (j : J) (y : ⋀[R]^D Ω[R⁄k]), ρ y = 0 → ∃ m : ℕ, f j ^ m • y = 0) →
    (∀ (j : J) (r : R), ∃ m : ℕ, ∃ y : ⋀[R]^D Ω[R⁄k], ρ y = f j ^ m * r) →
    ∀ (n : ℤ) (p : ℕ), 2 ≤ p →
      (LocCechExactAt f (⋀[R]^D Ω[R⁄k])
          (locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
            (fun j => (deg j : ℤ)) n) p ↔
        LocCechExactAt f R
          (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n + a)) p)

/-- ((B), both sides in terms of `R`, the SAME `X′`.)  Under the hypotheses of
`GeneralRationalBoth` and a generator `ρ` of top forms off the vertex with shift `a`: there are
`X′`, `π` with the four properties of `StatementMSchemeIsoOffVertex` such that for every finite
family `f` of homogeneous elements of positive degrees generating `R_+` up to radical and every
`i`: `H^{i+1}(X′, O) = 0` iff the Čech complex of `R` on the `f j` is exact at the position
`i + 2` in every degree `n ≥ 0`, and `H^{i+1}(X′, ⋀^D Ω_{X′/k}) = 0` iff it is exact at the
position `i + 2` in every degree `n > a` (`[H^{i+2}_m(R)]_n = 0` for `n > a`). -/
def GorensteinTypeRationalBoth : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → ∀ D : ℕ, PuncturedTopTorsion k 𝒜 D →
    ∀ (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R), TopFormGenerator k 𝒜 D a ρ →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜) ∧
      ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
        (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
        ∀ i : ℕ,
          (CohomologyVanishesOn (structureModule X') (i + 1) ⊤ ↔
            ∀ n : ℕ, LocCechExactAt f R
              (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ)) (i + 2)) ∧
          (CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
            (CommRingCat.ofHom (algebraMap k R))) D) (i + 1) ⊤ ↔
            ∀ n : ℤ, a < n → LocCechExactAt f R
              (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) (i + 2))

/-- (The Cohen–Macaulay case.)  Under the hypotheses of `GorensteinTypeRationalBoth` with
`D ≥ 2`, if for ONE finite family `f` of homogeneous elements of positive degrees generating `R_+`
up to radical the Čech complex of `R` is exact at the positions `2 ≤ p < D` (all degrees), exact
at `D` in the degrees `n > a`, NOT exact at `D` in degree `a`, and exact at the positions `p > D`
in the degrees `n ≥ a`, then there are `X′`, `π` with the four properties of
`StatementMSchemeIsoOffVertex`, `H^i(X′, ⋀^D Ω_{X′/k}) = 0` for all `i > 0`, and
`(∀ i > 0, H^i(X′, O) = 0) ⇔ a < 0`. -/
def CMGorensteinTypeRational : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → ∀ D : ℕ, PuncturedTopTorsion k 𝒜 D →
    ∀ (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R), TopFormGenerator k 𝒜 D a ρ →
    ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
      (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
      2 ≤ D →
      (∀ p : ℕ, 2 ≤ p → p < D → ∀ n : ℤ, LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) p) →
      (∀ n : ℤ, a < n → LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) D) →
      ¬ LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) a) D →
      (∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) p) →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        (∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
          (CommRingCat.ofHom (algebraMap k R))) D) i ⊤) ∧
        ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ↔ a < 0)

end QHKernels.Spec

end
