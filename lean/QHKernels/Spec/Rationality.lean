module

/-
Spec/Rationality.lean — rational singularities stated with SOME resolution, and the independence of
the resolution as an explicit, unproved hypothesis.

STATUS: drafted by AI, unreviewed.  Proof drafts are in QHKernels/Rationality/ (draft, not verified).

Why this file.  The theorems of Spec/RationalO.lean, Spec/CompleteIntersection.lean, … are about the
particular `X′` built by route C.  "R has a rational singularity" is usually defined with one
resolution and then shown to be independent of it (characteristic 0: classical; positive
characteristic, perfect field: Chatzistamatiou–Rülling, arXiv:0911.3599, Thm 1).  Independence is
NOT formalised here (Mathlib lacks Grothendieck duality and the Leray spectral sequence).  So:

* `HasRationalResolution k R 𝒜`: there is a resolution `π : X′ → Spec R` (smooth over `k`, proper,
  birational, an isomorphism over the punctured cone) with `H^i(X′, 𝒪) = 0` for `i > 0` AND with
  `R → Γ(X′, 𝒪)` bijective (`π_* 𝒪 = 𝒪` on the affine base).  This is the "exists" definition of a
  rational singularity.
* `HasRationalResolutionWeak k R 𝒜`: the same WITHOUT the clause on `Γ(X′, 𝒪)`.  It is weaker than
  rationality: it does not say that `R` is normal.
* `ResolutionIndependenceCR`: for every two resolutions `X₁, X₂` of `Spec R` over a PERFECT field,
  `H^i(X₁, 𝒪) = 0 ↔ H^i(X₂, 𝒪) = 0` for each `i > 0`.  This is a consequence of
  [Chatzistamatiou–Rülling, Thm 1] (`R^i f_* 𝒪 ≅ R^i g_* 𝒪`) together with `H^i(X_j, 𝒪) =
  Γ(Spec R, R^i f_* 𝒪)` on an affine base.  It is NOT proved in this project.  Theorems that use it
  take it as an explicit argument and carry `_assuming_CR` in their name; they are not targets (a
  non-vacuity witness would have to prove it).  The ω part of [CR, Thm 1] is not stated.

Unconditional targets: `HypersurfaceHasRationalResolutionWeak`,
`CompleteIntersectionHasRationalResolutionWeak` (the "a < 0 ⇒ rational" direction, without the
`Γ` clause).  Stated only: `HypersurfaceHasRationalResolution` (with the `Γ` clause; what is missing
is recorded in lean/JOURNAL.md, 2026-12-12, T077).
-/

public import QHKernels.Spec.RationalO
public import QHKernels.Spec.CompleteIntersection

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- `π : X → Spec R` is a resolution over `k`: `X` is smooth over `k`, `π` is proper and
birational (Mathlib's notions, as in `StatementMScheme`).  Nothing about the vertex. -/
def IsResolution (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
  IsProper π ∧
  Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R)))

/-- The "exists" definition of a rational singularity, for `(R, 𝒜)` as in `QHSetting`: some
resolution `π : X′ → Spec R`, an isomorphism over the punctured cone, has `H^i(X′, 𝒪) = 0` for all
`i > 0`, and the map `R → Γ(X′, 𝒪)` induced by `π` is bijective. -/
def HasRationalResolution (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
    IsResolution k π ∧ IsIso (π ∣_ puncturedSpec 𝒜) ∧
    (∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ∧
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ π.appTop).hom

/-- WEAKER than `HasRationalResolution`: the clause on `Γ(X′, 𝒪)` is dropped, so this does not
imply that `R` is normal.  Only the vanishing of the higher cohomology of one resolution. -/
def HasRationalResolutionWeak (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
    IsResolution k π ∧ IsIso (π ∣_ puncturedSpec 𝒜) ∧
    (∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤)

/-- (HYPOTHESIS, not proved here.)  Independence of the resolution for the vanishing of the higher
cohomology of `𝒪`, over a perfect field: a consequence of Chatzistamatiou–Rülling,
arXiv:0911.3599, Thm 1, and of `H^i(X, 𝒪) = Γ(Spec R, R^i π_* 𝒪)` on an affine base.  Used only as
an explicit argument of theorems named `…_assuming_CR`. -/
def ResolutionIndependenceCR : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R],
    Algebra.FiniteType k R →
    ∀ (X₁ X₂ : Scheme.{u}) (π₁ : X₁ ⟶ Spec (CommRingCat.of R))
      (π₂ : X₂ ⟶ Spec (CommRingCat.of R)),
      IsResolution k π₁ → IsResolution k π₂ →
      ∀ i : ℕ, 0 < i →
        (CohomologyVanishesOn (structureModule X₁) i ⊤ ↔
          CohomologyVanishesOn (structureModule X₂) i ⊤)

/-- (Hypersurfaces, "d < Σ w ⇒ rational", without the `Γ` clause.)  In the situation of
`HypersurfaceRationalO`, if `d < Σ w_i` then `R` has a resolution, an isomorphism over the punctured
cone, with `H^i(X′, 𝒪) = 0` for all `i > 0`.  Any field, any characteristic. -/
def HypersurfaceHasRationalResolutionWeak : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 3 ≤ N → (∀ i, 0 < w i) →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜 →
      d < ∑ i, w i →
      HasRationalResolutionWeak k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜

/-- (Complete intersections, "Σ d_j < Σ w_i ⇒ rational", without the `Γ` clause.)  In the situation
of `CompleteIntersectionRationalO`. -/
def CompleteIntersectionHasRationalResolutionWeak : Prop :=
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
      ∑ j, d j < ∑ i, w i →
      HasRationalResolutionWeak k (MvPolynomial (Fin N) k ⧸ I) 𝒜

/-- (Hypersurfaces, "d < Σ w ⇒ rational", WITH the `Γ` clause; statement only.)  As
`HypersurfaceHasRationalResolutionWeak` with `HasRationalResolution`.  (A hypersurface with an
isolated singularity in `N ≥ 3` variables is normal, so no normality hypothesis is needed.) -/
def HypersurfaceHasRationalResolution : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 3 ≤ N → (∀ i, 0 < w i) →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜 →
      d < ∑ i, w i →
      HasRationalResolution k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜

end QHKernels.Spec

end
