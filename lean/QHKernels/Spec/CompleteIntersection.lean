module

/-
Spec/CompleteIntersection.lean — statement drafts for the ring side ("R-side") of the rationality
criterion for weighted homogeneous COMPLETE INTERSECTIONS, generalising the hypersurface statements
`HypersurfaceLocCechIff` and `HypersurfaceRationalO` of Spec/RationalO.lean.

STATUS: drafted by AI, unreviewed.  Compiles.  Proof drafts are in QHKernels/CompleteIntersection/
(they compile locally; draft, not verified).  `CompleteIntersectionRationalOmega` is stated only.

Setting.  `k` a field (any characteristic), `P = k[x_1..x_N]`, weights `w i ≥ 0`,
`f_1..f_c ∈ P` weighted homogeneous of degrees `d j > 0`, `[f_1, …, f_c]` a weakly regular sequence
on `P` (Mathlib's `RingTheory.Sequence.IsWeaklyRegular`: `f_j` is a non-zero-divisor on
`P/(f_1..f_{j-1})`), `R = P/I` with `I = (f_1..f_c)` (the ideal `I` is a binder with the hypothesis
`I = Ideal.span (Set.range f)`, so that any presentation of the ideal can be used), graded by `𝒜`
with `x̄_i ∈ 𝒜 (w i)`.  `D = N - c` (the dimension), `a = Σ d_j - Σ w_i` (the a-invariant).
All ring-level statements use the augmented alternating Čech complex of localisations of
Spec/CechRees.lean on the classes `x̄_i`, with the pieces `natPieceInt 𝒜`; position `p` is
`H^p_m(R)` (positions `0`, `1` included, through the augmentation).

Statements.
* `CechRegularElementStep` — the induction step, for ANY module: `M` an `R`-module with a family of
  subgroups `𝒢` (to be read: a grading) such that the `x j` raise the degree by `e j`, `g` a
  non-zero-divisor on `M` that raises the degree by `d > 0` and is "saturated" (`g • m ∈ 𝒢 i ⇒
  m ∈ 𝒢 (i - d)`, true for a graded module).  If the Čech complex of `M` is exact below the
  position `D ≥ 1`, exact at `D` in the degrees `> a`, not exact at `D` in degree `a`, and exact
  above `D` in the degrees `≥ a`, then `M/gM` has the same four properties with `D - 1`, `a + d`.
  (Sequence `0 → M(-d) → M → M/gM → 0`.)
* `CompleteIntersectionLocalCohomology` — (a): `H^p_m(R) = 0` for `p < N - c` (Cohen–Macaulay),
  `[H^{N-c}_m(R)]_n = 0` for `n > a`, `[H^{N-c}_m(R)]_a ≠ 0`, and `[H^p_m(R)]_n = 0` for
  `p > N - c`, `n ≥ a`.  No domain hypothesis, no hypothesis `x̄_i ≠ 0`, weights may be `0`.
  The hypothesis `c ≤ N` is automatic for a regular sequence in `P` (depth) but is assumed here.
* `CompleteIntersectionLocCechIff` — (b): for `N - c ≥ 2`, exactness at all positions `p ≥ 2`
  in all degrees `n ≥ 0` iff `Σ d_j < Σ w_i`.
* `CompleteIntersectionRationalO` — (c): for `N - c ≥ 2`, positive weights, `R` a domain in the
  setting `QHSetting`: there are `X′`, `π` with the conclusion of `StatementMSchemeIsoOffVertex`
  and `(∀ i > 0, H^i(X′, O) = 0) ⇔ Σ d_j < Σ w_i`.
* `CompleteIntersectionRationalOmega` — the ω side, as `HypersurfaceRationalOmega`.

Edge cases.  `c = 0`: `R = P`, `a = -Σ w < 0`.  `c = 1`: the statements of Spec/RationalO.lean for
`f = f_1` with fewer hypotheses (no domain, no `x̄_i ≠ 0`, no positivity of weights in (a), (b);
a regular sequence `[f]` is a non-zero-divisor `f`).  `N - c = 1` (curves) is excluded in (b),
(c): for the cusp `k[t², t³] = k[x, y]/(y² - x³)`, `w = (2, 3)`, `d = 6`, `d ≥ Σ w` but all
positions `≥ 2` are exact (the top position is `1`).

Not stated: the duality `[H^{N-c}_m(R)]_n ≅ R_{a-n}^∨`; the comparison with `LocalCohPieceVanishes`
of Spec/GradedCech.lean; that a regular sequence in `P` has length `≤ N`.
-/
public import QHKernels.Spec.RationalOmega
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

universe u v

/-- (The induction step, any module.)  `x : J → R`, `M` an `R`-module with subgroups `𝒢 i`, the
`x j` homogeneous of degree `e j` on `M`, `g` a non-zero-divisor on `M` of degree `d > 0` with
`g • m ∈ 𝒢 i → m ∈ 𝒢 (i - d)`.  If the Čech complex of `M` is exact at the positions `p < D` (all
degrees), exact at `D` in the degrees `n > a`, NOT exact at `D` in degree `a`, and exact at the
positions `p > D` in the degrees `n ≥ a`, then the Čech complex of `M/gM` (pieces: the images of
the `𝒢 i`) has the same properties with `D - 1` and `a + d`. -/
def CechRegularElementStep : Prop :=
  ∀ (R : Type u) [CommRing R] (J : Type) [LinearOrder J] (x : J → R)
    (M : Type v) [AddCommGroup M] [Module R M] (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ)
    (g : R) (d : ℤ) (D : ℕ) (a : ℤ),
    (∀ (j : J) (i : ℤ), ∀ m ∈ 𝒢 i, x j • m ∈ 𝒢 (i + e j)) →
    (∀ i : ℤ, ∀ m ∈ 𝒢 i, g • m ∈ 𝒢 (i + d)) →
    (∀ (i : ℤ) (m : M), g • m ∈ 𝒢 i → m ∈ 𝒢 (i - d)) →
    IsSMulRegular M g → 0 < d → 1 ≤ D →
    (∀ p : ℕ, p < D → ∀ n : ℤ, LocCechExactAt x M (locCechPiece x M 𝒢 e n) p) →
    (∀ n : ℤ, a < n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) D) →
    ¬ LocCechExactAt x M (locCechPiece x M 𝒢 e a) D →
    (∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) p) →
    (∀ p : ℕ, p + 1 < D → ∀ n : ℤ,
      LocCechExactAt x (M ⧸ (g • (⊤ : Submodule R M)))
        (locCechPiece x (M ⧸ (g • (⊤ : Submodule R M)))
          (fun i => (𝒢 i).map (g • (⊤ : Submodule R M)).mkQ.toAddMonoidHom) e n) p) ∧
    (∀ n : ℤ, a + d < n →
      LocCechExactAt x (M ⧸ (g • (⊤ : Submodule R M)))
        (locCechPiece x (M ⧸ (g • (⊤ : Submodule R M)))
          (fun i => (𝒢 i).map (g • (⊤ : Submodule R M)).mkQ.toAddMonoidHom) e n) (D - 1)) ∧
    ¬ LocCechExactAt x (M ⧸ (g • (⊤ : Submodule R M)))
        (locCechPiece x (M ⧸ (g • (⊤ : Submodule R M)))
          (fun i => (𝒢 i).map (g • (⊤ : Submodule R M)).mkQ.toAddMonoidHom) e (a + d)) (D - 1) ∧
    (∀ p : ℕ, D - 1 < p → ∀ n : ℤ, a + d ≤ n →
      LocCechExactAt x (M ⧸ (g • (⊤ : Submodule R M)))
        (locCechPiece x (M ⧸ (g • (⊤ : Submodule R M)))
          (fun i => (𝒢 i).map (g • (⊤ : Submodule R M)).mkQ.toAddMonoidHom) e n) p)

/-- ((a) for complete intersections.)  `f_1..f_c` weighted homogeneous of degrees `d j > 0`, a
weakly regular sequence in `P = k[x_1..x_N]`, `c ≤ N`, `R = P/I`, `I = (f_1..f_c)`, graded by `𝒜`
with `x̄_i ∈ 𝒜 (w i)` (weights `w i ≥ 0`).  With `a = Σ d_j - Σ w_i`: the Čech complex of `R` on
the `x̄_i` is exact at the positions `p < N - c` (all degrees), exact at `N - c` in the degrees
`n > a`, NOT exact at `N - c` in degree `a`, and exact at the positions `p > N - c` in the degrees
`n ≥ a`. -/
def CompleteIntersectionLocalCohomology : Prop :=
  ∀ (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k),
    (∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) → (∀ j, 0 < d j) →
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f) → c ≤ N →
    ∀ (I : Ideal (MvPolynomial (Fin N) k)), I = Ideal.span (Set.range f) →
    ∀ (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ p : ℕ, p < N - c → ∀ n : ℤ,
        LocCechExactAt (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
          (MvPolynomial (Fin N) k ⧸ I)
          (locCechPiece (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
            (MvPolynomial (Fin N) k ⧸ I) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n) p) ∧
      (∀ n : ℤ, (∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ) < n →
        LocCechExactAt (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
          (MvPolynomial (Fin N) k ⧸ I)
          (locCechPiece (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
            (MvPolynomial (Fin N) k ⧸ I) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n) (N - c)) ∧
      ¬ LocCechExactAt (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
          (MvPolynomial (Fin N) k ⧸ I)
          (locCechPiece (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
            (MvPolynomial (Fin N) k ⧸ I) (natPieceInt 𝒜) (fun i => (w i : ℤ))
            ((∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ))) (N - c) ∧
      (∀ p : ℕ, N - c < p → ∀ n : ℤ, (∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ) ≤ n →
        LocCechExactAt (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
          (MvPolynomial (Fin N) k ⧸ I)
          (locCechPiece (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
            (MvPolynomial (Fin N) k ⧸ I) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n) p)

/-- ((b), ring level, mirroring `HypersurfaceLocCechIff`.)  In the situation of
`CompleteIntersectionLocalCohomology` with `N - c ≥ 2`: the augmented Čech complex of `R` on the
classes of the variables is exact in every degree `n ≥ 0` at every position `p ≥ 2` iff
`Σ d_j < Σ w_i`. -/
def CompleteIntersectionLocCechIff : Prop :=
  ∀ (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k),
    (∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) → (∀ j, 0 < d j) →
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f) → c + 2 ≤ N →
    ∀ (I : Ideal (MvPolynomial (Fin N) k)), I = Ideal.span (Set.range f) →
    ∀ (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      ((∀ (n : ℕ) (p : ℕ), 2 ≤ p →
        LocCechExactAt (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
          (MvPolynomial (Fin N) k ⧸ I)
          (locCechPiece (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
            (MvPolynomial (Fin N) k ⧸ I) (natPieceInt 𝒜) (fun i => (w i : ℤ)) (n : ℤ)) p) ↔
        ∑ j, d j < ∑ i, w i)

/-- ((c), the complete intersection theorem, O side; mirroring `HypersurfaceRationalO`.)  In the
situation of `CompleteIntersectionLocCechIff` (`N - c ≥ 2`), with positive weights, `R = P/I` a
domain, in the setting `QHSetting` (finite type, `R_0 = k`, smooth off the vertex): there are a
scheme `X′` and `π : X′ → Spec R` with the conclusion of `StatementMSchemeIsoOffVertex` such that
`H^i(X′, O_{X′}) = 0` for all `i > 0` iff `Σ d_j < Σ w_i`.  Any field, any characteristic.  The
statement is existential (as `HypersurfaceRationalO`).

The statement is about the particular X′ produced by the construction (∃ X′ …); independence
of the resolution is not formalised. -/
def CompleteIntersectionRationalO : Prop :=
  ∀ (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k),
    (∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) → (∀ j, 0 < d j) →
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f) → c + 2 ≤ N →
    (∀ i, 0 < w i) →
    ∀ (I : Ideal (MvPolynomial (Fin N) k)), I = Ideal.span (Set.range f) →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ I)]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜 →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin N) k ⧸ I)))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I)))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ↔ ∑ j, d j < ∑ i, w i)

/-- (The ω side for complete intersections, mirroring `HypersurfaceRationalOmega`; statement
only.)  In the situation of
`CompleteIntersectionRationalO` there are `X′`, `π` with the conclusion of
`StatementMSchemeIsoOffVertex` and `H^i(X′, ω_{X′/k}) = 0` for all `i > 0`
(`ω_{X′/k} = Omega.canonicalModule` in dimension `N - c`).

The statement is about the particular X′ produced by the construction (∃ X′ …); independence
of the resolution is not formalised. -/
def CompleteIntersectionRationalOmega : Prop :=
  ∀ (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k),
    (∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) → (∀ j, 0 < d j) →
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f) → c + 2 ≤ N →
    (∀ i, 0 < w i) →
    ∀ (I : Ideal (MvPolynomial (Fin N) k)), I = Ideal.span (Set.range f) →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ I)]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜 →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I))),
        Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin N) k ⧸ I)))) ∧
        IsProper π ∧
        Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I)))) ∧
        IsIso (π ∣_ puncturedSpec 𝒜) ∧
        ∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
          (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin N) k ⧸ I))))
          (N - c)) i ⊤

end QHKernels.Spec

end
