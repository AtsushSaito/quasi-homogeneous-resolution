module

/-
Spec/Examples.lean — statement drafts for task T059: a SINGULAR example of the setting
`QHSetting` of Spec/StatementM.lean, the `A_1` cone `k[x, y, z] / (x y − z²)`, with the standard
grading and with weighted gradings.

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  Proof drafts for the six propositions are
in QHKernels/Examples/Basic/A1*.lean (they compile locally; draft, not verified).

Why this file exists.  The audit T058 noted that `QHSetting` had been exhibited only for
polynomial rings, where `StatementMSchemeIsoOffVertex` is trivial (`X' = Spec R`).  The statements
below say that the hypotheses of `StatementMSchemeIsoOffVertex` hold for a ring whose spectrum is
not smooth over `k`.

Design notes (for the reviewer).
* The ring is defined concretely: `A1Cone k = MvPolynomial (Fin 3) k ⧸ (X 0 * X 1 - X 2 ^ 2)`,
  with `x, y, z` the classes of `X 0, X 1, X 2` (`a1Gen k 0`, `a1Gen k 1`, `a1Gen k 2`).
* The grading is NOT defined in this file: a `GradedAlgebra` instance contains proofs, and spec
  files contain no proofs.  Instead
  - `A1ConeGradingExists` says that an ℕ-grading with `x ∈ 𝒜 a`, `y ∈ 𝒜 b`, `z ∈ 𝒜 c` exists
    whenever `a + b = 2 c`;
  - the other statements are quantified over ALL ℕ-gradings `𝒜` of the `k`-algebra `A1Cone k`
    with `x ∈ 𝒜 a`, `y ∈ 𝒜 b`, `z ∈ 𝒜 c` and `a, b, c > 0` (`IsA1Grading`).  Such a grading is
    unique for given `(a, b, c)` (the monomials span `R` and each lies in one piece), but this
    uniqueness is not stated here and not needed.
  `(a, b, c) = (1, 1, 1)` is the standard grading.  `(a, b, c) = (1, 3, 2)` is a weighted grading
  for which the `𝔾ₘ`-action is not free off the vertex (stabiliser `μ_3` on the line
  `x = z = 0`); that non-freeness is stated as `A1ConeWeightedNotFree`.
* No restriction on the characteristic (`x y − z²` has an isolated singularity in every
  characteristic, 2 included).
* What is NOT stated: that `A1Cone k` is normal, that the `X'` of `A1ConeResolution` is the
  minimal resolution (the blow-up of the vertex), or anything about which scheme `X'` is.
-/
public import QHKernels.Spec.StatementM
public import QHKernels.Spec.RouteCM2
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- The equation `x y − z²` in `k[X 0, X 1, X 2]`. -/
noncomputable def a1Eq (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2

/-- The coordinate ring of the `A_1` cone: `k[x, y, z] / (x y − z²)`. -/
abbrev A1Cone (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {a1Eq k}

/-- The classes of the variables in `A1Cone k`: `a1Gen k 0 = x`, `a1Gen k 1 = y`,
`a1Gen k 2 = z`. -/
noncomputable def a1Gen (k : Type u) [CommRing k] (i : Fin 3) : A1Cone k :=
  Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i)

/-- `𝒜` is an ℕ-grading of `A1Cone k` in which `x, y, z` are homogeneous of the positive degrees
`a, b, c`.  (Then `a + b = 2 c` necessarily, since `x y = z² ≠ 0`; this is not part of the
definition.) -/
def IsA1Grading {k : Type u} [CommRing k] (𝒜 : ℕ → Submodule k (A1Cone k)) (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a1Gen k 0 ∈ 𝒜 a ∧ a1Gen k 1 ∈ 𝒜 b ∧ a1Gen k 2 ∈ 𝒜 c

/-- For a field `k` the ring `k[x, y, z] / (x y − z²)` is an integral domain. -/
def A1ConeIsDomain : Prop :=
  ∀ (k : Type u) [Field k], IsDomain (A1Cone k)

/-- Whenever `a + b = 2 c` there is an ℕ-grading of the `k`-algebra `k[x, y, z] / (x y − z²)`
with `x` of degree `a`, `y` of degree `b`, `z` of degree `c`.  In particular `(1, 1, 1)` (the
standard grading) and `(1, 3, 2)`.  It does not say which submodules the pieces are. -/
def A1ConeGradingExists : Prop :=
  ∀ (k : Type u) [Field k] (a b c : ℕ), a + b = 2 * c →
    ∃ (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜),
      a1Gen k 0 ∈ 𝒜 a ∧ a1Gen k 1 ∈ 𝒜 b ∧ a1Gen k 2 ∈ 𝒜 c

/-- The `A_1` cone with any grading in which `x, y, z` are homogeneous of positive degrees is in
the setting `QHSetting`: finite type over `k`, `R_0 = k`, and the punctured cone is smooth over
`k`.  Any field, any characteristic. -/
def A1ConeQHSetting : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] (a b c : ℕ),
    IsA1Grading 𝒜 a b c → QHSetting k (A1Cone k) 𝒜

/-- `Spec k[x, y, z] / (x y − z²)` is NOT smooth over `k` (any field): the example is singular.
It does not say where the singular point is. -/
def A1ConeNotSmooth : Prop :=
  ∀ (k : Type u) [Field k],
    ¬ Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (A1Cone k))))

/-- The conclusion of `StatementMSchemeIsoOffVertex` for the `A_1` cone with any grading as in
`IsA1Grading`: a scheme `X'` smooth over `k` with a proper birational morphism to the cone that
is an isomorphism over the punctured cone.  It does not say which scheme `X'` is. -/
def A1ConeResolution : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] (a b c : ℕ),
    IsA1Grading 𝒜 a b c →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (A1Cone k))),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A1Cone k)))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of (A1Cone k)))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜)

/-- For the weights `(1, 3, 2)` the `𝔾ₘ`-action on the `A_1` cone is not free off the vertex in
the sense of `FreeOffVertex` (Spec/RouteCM2.lean): so `StatementMSchemeFree` does not apply to
this grading, and the weighted steps of route C are needed. -/
def A1ConeWeightedNotFree : Prop :=
  ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜],
    IsA1Grading 𝒜 1 3 2 → ¬ FreeOffVertex 𝒜

end QHKernels.Spec

end
