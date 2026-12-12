module

/-
Spec/GeneralOmega.lean — statement drafts for the ω side of
docs/notes-ja/rationality-route-c-2026-12-10.md (§5, Theorem ω-a) for a GENERAL graded ring `R`
(not only hypersurfaces), in Čech form, and the existence-form headlines for both sides.

STATUS: drafted by AI, unreviewed.

Reviewing burden.  One abbreviation that is a `Prop` with parameters (`PuncturedTopTorsion`);
every other `def` is a `Prop` statement.  No proof inside.

The dimension hypothesis.  The ω side needs the number `D = dim R` only through the fact that
`⋀^{D+1} Ω_{R/k}` vanishes on the punctured cone `X ∖ {v}`.  Two formulations:
* geometric: `SmoothOfRelativeDimension D` (Mathlib) for `X ∖ {v} → Spec k` (the third clause of
  `QHSetting` with the relative dimension fixed);
* algebraic, weaker: `PuncturedTopTorsion k 𝒜 D` — every element of `⋀^{D+1} Ω_{R/k}` is killed
  by a power of every element of the irrelevant ideal `R_+`.
`PuncturedTopTorsionOfSmooth` says that the first implies the second.  The theorems below assume
the weaker one: the torsion of the family `KaehlerTopTorsion k (D + 1) f` for `RouteCTheoremOmega`
(that is what the chain uses), `PuncturedTopTorsion` for the headlines.

Statements.
* `PuncturedTopTorsionOfSmooth` — (1) `X ∖ {v}` smooth of relative dimension `D` over `k`
  ⇒ `PuncturedTopTorsion k 𝒜 D`.
* `GeneralKaehlerTopTorsion` — (1) for families: under the same hypothesis,
  `KaehlerTopTorsion k (D + 1) f` for every family `f j ∈ R_{deg j}`, `deg j > 0`.
* `RouteCTheoremOmega` — Theorem ω-a of the note, vanishing form, general `R`, NAMED `X′`:
  the shape and the index conventions of `RouteCTheoremO` (start stage `s`, a stage `t`
  reachable from `s`, a ray model `(S, ℬ, φ)` of `t`, a family `f` of homogeneous generators of
  `R_+` up to radical), with `t` free on its good set and `ψ : R → ℬ_0` with `φ ∘ ψ = θ` as in
  `RouteCTheoremOmegaHypersurface`:
  `H^{i+1}(Proj ℬ, ⋀^D Ω_{Proj ℬ/k}) = 0` iff for every degree `n > 0` the degree-`n` part of the
  augmented Čech complex of `⋀^D Ω_{R/k}` on the `f j` is exact at the position `i + 2`.
* `GeneralRationalO` — under the hypotheses of `StatementMSchemeIsoOffVertex`: there are `X′`,
  `π` with the four properties of `StatementMSchemeIsoOffVertex` such that, for EVERY finite
  family of homogeneous generators of `R_+` up to radical and every `i`:
  `H^{i+1}(X′, O) = 0` iff for every `n ≥ 0` the degree-`n` part of the Čech complex of `R` is
  exact at the position `i + 2` (`[H^{i+2}_m(R)]_n = 0`).
* `GeneralRationalOmega` — the same with `PuncturedTopTorsion k 𝒜 D` added, for
  `ω = ⋀^D Ω_{X′/k}` and the degrees `n > 0` of the Čech complex of `⋀^D Ω_{R/k}`.
* `GeneralRationalBoth` — both, for the SAME `X′`.

Changes of shape against the hypersurface statements, and why.
* `RouteCTheoremOmega` has the hypothesis `∃ d > 0, ∃ f ∈ R_d, f ≠ 0` (as `RouteCTheoremO`):
  the step of the chain (`RouteCStepOmegaCechIff`) needs a non-zero element of the set of
  validity.  For a hypersurface it followed from `x_i ≠ 0`.
* The ring-level side uses `kaehlerTopPieceInt k 𝒜 D` (the grading
  `deg (a·db_1∧…∧db_D) = deg a + Σ deg b_j`), not `hypOmegaPiece` (which needs the variables).
* The headlines quantify over the family AFTER `∃ X′ π`: the same `X′` works for every family.
  The case `R = k` (no non-zero homogeneous element of positive degree) is included.

Not stated: `H^0`; isomorphisms of cohomology groups; duality ((D1), (D2), Theorem ω of the
note); that `X′` is independent of choices.
-/
public import QHKernels.Spec.RationalOmega2

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- The dimension hypothesis, algebraic form: every element of `⋀^{D+1} Ω_{R/k}` is killed by a
power of every element of the irrelevant ideal `R_+` (i.e. `⋀^{D+1} Ω` vanishes on every `D(x)`,
`x ∈ R_+`; for `X ∖ {v}` smooth of dimension `≤ D`). -/
def PuncturedTopTorsion (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ) : Prop :=
  ∀ x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal, ∀ y : ⋀[R]^(D + 1) Ω[R⁄k],
    ∃ N : ℕ, x ^ N • y = 0

/-- ((1), geometric form.)  `(R, 𝒜)` an ℕ-graded algebra over a field `k`, `D` a natural number.
If the punctured cone `X ∖ {v} → Spec k` is smooth of relative dimension `D` (Mathlib's
`SmoothOfRelativeDimension`), then `⋀^{D+1} Ω_{R/k}` is killed by powers of every element of
`R_+`.  No finiteness, no domain hypothesis. -/
def PuncturedTopTorsionOfSmooth : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ),
    SmoothOfRelativeDimension D
      ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) →
    PuncturedTopTorsion k 𝒜 D

/-- ((1), for a family.)  Under the hypothesis of `PuncturedTopTorsionOfSmooth`: for every family
`f j ∈ R_{deg j}` of homogeneous elements of positive degrees, `⋀^{D+1} Ω_{R/k}` is killed by
powers of the `f j`. -/
def GeneralKaehlerTopTorsion : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ),
    SmoothOfRelativeDimension D
      ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) →
    ∀ (J : Type) (f : J → R) (deg : J → ℕ), (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
      KaehlerTopTorsion k (D + 1) f

/-- (Theorem ω-a of the note, vanishing form, GENERAL `R`, NAMED `X′`.)  `(R, 𝒜)` an ℕ-graded
`k`-algebra with a non-zero homogeneous element of positive degree, `s` a starting stage valid for
the set of these elements, `t` a stage reachable from `s` and free on its good set, `(S, ℬ, φ)` a
ray subring of `t` and `ψ : R → ℬ_0` with `φ ∘ ψ = θ`, `X′ = Proj ℬ`, `π = rayProjMap ℬ ψ`;
`f j ∈ R_{deg j}` a finite family of positive degrees generating `R_+` up to radical; `D` such that
`⋀^{D+1} Ω_{R/k}` is killed by powers of the `f j`.  Then for every `i`:
`H^{i+1}(X′, ⋀^D Ω_{X′/k}) = 0` iff for every degree `n > 0` the degree-`n` part of the augmented
Čech complex of `⋀^D Ω_{R/k}` on the `f j` is exact at the position `i + 2`
(`[H^{i+1}(X∖v, Ω^D_R)]_n = 0` for all `n > 0`). -/
def RouteCTheoremOmega : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (s t : RouteCStage k R),
    s.IsStart 𝒜 → s.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} → RouteCReach s t →
    t.Free → (∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0) →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0),
      IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) → (∀ ρ, φ (ψ ρ : S) = t.θ ρ) →
    ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
      (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
    ∀ D : ℕ, KaehlerTopTorsion k (D + 1) f →
      ∀ i : ℕ,
        CohomologyVanishesOn (Omega.canonicalModule (rayProjMap ℬ ψ ≫ Spec.map
          (CommRingCat.ofHom (algebraMap k R))) D) (i + 1) ⊤ ↔
        ∀ n : ℤ, 0 < n →
          LocCechExactAt f (⋀[R]^D Ω[R⁄k])
            (locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
              (fun j => (deg j : ℤ)) n) (i + 2)

/-- (The O side for a general `R`, existence form.)  Under the hypotheses of
`StatementMSchemeIsoOffVertex` there are `X′`, `π` with its four properties such that for every
finite family `f` of homogeneous elements of positive degrees generating `R_+` up to radical and
every `i`: `H^{i+1}(X′, O_{X′}) = 0` iff for every `n ≥ 0` the degree-`n` part of the augmented
Čech complex of `R` on the `f j` is exact at the position `i + 2` (`[H^{i+2}_m(R)]_n = 0`).

The statement is about the particular X′ produced by the construction (∃ X′ …); independence
of the resolution is not formalised. -/
def GeneralRationalO : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜) ∧
      ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
        (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
        ∀ i : ℕ, CohomologyVanishesOn (structureModule X') (i + 1) ⊤ ↔
          ∀ n : ℕ, LocCechExactAt f R
            (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ)) (i + 2)

/-- (The ω side for a general `R`, existence form.)  Under the hypotheses of
`StatementMSchemeIsoOffVertex` and `PuncturedTopTorsion k 𝒜 D`, there are `X′`, `π` with its four
properties such that for every finite family `f` of homogeneous elements of positive degrees
generating `R_+` up to radical and every `i`: `H^{i+1}(X′, ⋀^D Ω_{X′/k}) = 0` iff for every
`n > 0` the degree-`n` part of the augmented Čech complex of `⋀^D Ω_{R/k}` on the `f j` is exact
at the position `i + 2`.

The statement is about the particular X′ produced by the construction (∃ X′ …); independence
of the resolution is not formalised. -/
def GeneralRationalOmega : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → ∀ D : ℕ, PuncturedTopTorsion k 𝒜 D →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜) ∧
      ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
        (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
        ∀ i : ℕ,
          CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
            (CommRingCat.ofHom (algebraMap k R))) D) (i + 1) ⊤ ↔
          ∀ n : ℤ, 0 < n →
            LocCechExactAt f (⋀[R]^D Ω[R⁄k])
              (locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
                (fun j => (deg j : ℤ)) n) (i + 2)

/-- (Both sides, the SAME `X′`.)  `GeneralRationalO` and `GeneralRationalOmega` for one
resolution.

The statement is about the particular X′ produced by the construction (∃ X′ …); independence
of the resolution is not formalised. -/
def GeneralRationalBoth : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → ∀ D : ℕ, PuncturedTopTorsion k 𝒜 D →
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
            ∀ n : ℤ, 0 < n →
              LocCechExactAt f (⋀[R]^D Ω[R⁄k])
                (locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
                  (fun j => (deg j : ℤ)) n) (i + 2))

end QHKernels.Spec

end
