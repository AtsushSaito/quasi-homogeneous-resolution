module

/-
Spec/StatementM.lean — statement drafts for task T007 (phase P3): Statement M of docs/MATH.md §2
in a version that uses schemes only.

STATUS 2026-12-09: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

READ THIS BEFORE USING THE FILE.
* docs/MATH.md states M with `X~` a smooth **algebraic space**.  Mathlib has no algebraic
  spaces, so M itself cannot be stated yet.  The propositions below ask for `X~` to be a
  **scheme**.  That is a STRONGER claim than M: the argument of docs/MATH.md §3 (coarse space of
  a destackification) produces an algebraic space, and that it is a scheme is not shown there.
  So `StatementMScheme` is a variant of M, not a formal version of it, and a proof of M on paper
  is not a proof of it.
* The hypotheses are those of docs/MATH.md §1 for a general graded ring (not only hypersurfaces).
* Missing notions are listed in lean/SURVEY.md.
-/
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory

universe u

/-- The punctured cone `X ∖ {v}`: the open subscheme of `X = Spec R` that is the complement of
the vanishing locus of the irrelevant ideal `R_+` of the ℕ-grading `𝒜`.  (When `R_0` is a field
that locus is the single closed point `v`; this definition does not assume it.) -/
def puncturedSpec {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : (Spec (CommRingCat.of R)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus ((HomogeneousIdeal.irrelevant 𝒜).toIdeal : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The setting of docs/MATH.md §1 together with (A4), for a field `k` and an ℕ-graded
`k`-algebra `(R, 𝒜)`: `R` is of finite type over `k`, `R_0 = k`, and `X ∖ {v}` is smooth over
`k`.  (That `R` is a domain is a typeclass argument where this is used.)  It does NOT say that
`R` is a hypersurface, nor that the weights are coprime. -/
def QHSetting (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  Algebra.FiniteType k R ∧
  (∀ a ∈ 𝒜 0, ∃ c : k, algebraMap k R c = a) ∧
  Smooth ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- Scheme variant of Statement M (docs/MATH.md §2), STRONGER than M (see the file header):
in the setting of §1 with (A4), for a domain `R`, there are a scheme `X'` and a morphism
`π : X' → X = Spec R` such that `X'` is smooth over `k`, `π` is proper, and `π` is birational
(Mathlib's `Scheme.BirationalOver π (𝟙 X)`: an isomorphism, compatible with `π`, between a dense
open of `X'` and a dense open of `X`).  No restriction on the characteristic or the dimension.

What it does NOT state: that `X'` is the coarse space of a destackification of the stacky
weighted blow-up (the construction of §3 is not mentioned at all); that `π` is an isomorphism
over `X ∖ {v}` (see `StatementMSchemeIsoOffVertex`); projectivity, minimality or
`𝔾ₘ`-equivariance of `π`. -/
def StatementMScheme : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R)))

/-- As `StatementMScheme`, and moreover `π` restricts to an isomorphism over `X ∖ {v}`.
docs/MATH.md §2 calls this clause "expected" and does not claim it (open point: tasks T009,
T032), and the scheme-instead-of-algebraic-space strengthening applies here too.  So this is
not a formal version of a result claimed there.  Statement only; a proof draft, if one exists, is
registered in `lean/targets.txt`. -/
def StatementMSchemeIsoOffVertex : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜)

end QHKernels.Spec

end
