module

/-
Spec/RouteCUnits.lean — statement drafts for task T050 (= C03 of lean/PLAN-scheme-M.md,
milestone M1): lemmas L1 and L2 of the plan ("route C").

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

Content.
* L1: a retract of a formally smooth / smooth algebra is formally smooth / smooth
  (`RouteCFormallySmoothOfRetract`, `RouteCSmoothOfRetract`).
* L2: if a graded algebra `A = ⊕_{m ∈ ι} A_m` (`ι` any commutative group) has a multiplicative
  family of homogeneous units, one in every degree, then the degree-0 part `A_0` is formally
  smooth / smooth over `k` as soon as `A` is (`RouteCGradedUnitsFormallySmooth`,
  `RouteCGradedUnitsSmooth`).
* A form of L2 whose hypothesis is easier to check when the grading group is free:
  a homogeneous unit in the degree of each element of a ℤ-basis is enough
  (`RouteCGradedUnitsSmoothOfBasis`).

Design notes (for the reviewer):
* Only `def … : Prop`.  No auxiliary definitions were needed.
* "Smooth" is Mathlib's `Algebra.Smooth` (formally smooth and of finite presentation);
  "formally smooth" is `Algebra.FormallySmooth`.  The base `k` is any commutative ring.
* The degree-0 part is Mathlib's `SetLike.GradeZero.subalgebra 𝒜` (the subalgebra with carrier
  `𝒜 0`).
* The hypotheses can be satisfied (the statements are not vacuous): for the Laurent polynomial
  ring `A = k[T, T⁻¹]` graded by `ℤ` with `A_m = k·T^m`, the map `m ↦ T^m` is a multiplicative
  family of homogeneous units, `A` is smooth over `k`, and `A_0 = k`.  More generally the group
  algebra `k[ι]` of a finitely generated free abelian group.  These examples are not formalised
  here.
* Universe levels: `k`, `A` (and `C`) live in one universe `u`, the grading group in `v`.
-/
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

namespace QHKernels.Spec

universe u v w

/-- L1, formally smooth form.  Let `C`, `A` be commutative `k`-algebras and `i : C → A`,
`r : A → C` `k`-algebra maps with `r ∘ i = id` (so `C` is a retract of `A`).  If `A` is formally
smooth over `k` then so is `C`.

What it does NOT state: anything about finite presentation (see `RouteCSmoothOfRetract`);
that `i` is injective or `r` surjective (both follow from `r ∘ i = id`); any converse. -/
def RouteCFormallySmoothOfRetract : Prop :=
  ∀ (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
    (A : Type u) [CommRing A] [Algebra k A] (i : C →ₐ[k] A) (r : A →ₐ[k] C),
    r.comp i = AlgHom.id k C →
    Algebra.FormallySmooth k A → Algebra.FormallySmooth k C

/-- L1, smooth form.  A retract `C` of a smooth `k`-algebra `A` (via `k`-algebra maps
`i : C → A`, `r : A → C`, `r ∘ i = id`) is smooth over `k`, where "smooth" means formally smooth
and of finite presentation (`Algebra.Smooth`).

What it does NOT state: any bound on the number of generators or relations of `C`; any
converse; anything for étale or unramified algebras. -/
def RouteCSmoothOfRetract : Prop :=
  ∀ (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
    (A : Type u) [CommRing A] [Algebra k A] (i : C →ₐ[k] A) (r : A →ₐ[k] C),
    r.comp i = AlgHom.id k C →
    Algebra.Smooth k A → Algebra.Smooth k C

/-- L2, formally smooth form.  Let `A` be a commutative `k`-algebra graded by a commutative
group `ι`, and `u : ι → Aˣ` a group homomorphism (written `Multiplicative ι →* Aˣ`) such that
`u m` is homogeneous of degree `m` for every `m ∈ ι`.  If `A` is formally smooth over `k`, then
the degree-0 part `A_0` is formally smooth over `k`.

What it does NOT state: that such a `u` exists (it is a hypothesis; in general it does not — it
exists for instance when `ι` is free and there is a homogeneous unit in the degree of each basis
element, see `RouteCGradedUnitsSmoothOfBasis`); that `A ≅ A_0 ⊗ k[ι]` (true under the hypothesis,
not stated); anything when units exist only in a subgroup of finite index of `ι`. -/
def RouteCGradedUnitsFormallySmooth : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (u : Multiplicative ι →* Aˣ),
    (∀ m : ι, ((u (Multiplicative.ofAdd m) : Aˣ) : A) ∈ 𝒜 m) →
    Algebra.FormallySmooth k A →
    Algebra.FormallySmooth k (SetLike.GradeZero.subalgebra 𝒜)

/-- L2, smooth form (`GradedUnitsRetract` of the plan, with finite presentation).  Same
hypotheses as `RouteCGradedUnitsFormallySmooth`; if `A` is smooth over `k` (formally smooth and
of finite presentation), then so is its degree-0 part `A_0`.

What it does NOT state: existence of `u`; any statement for gradings without a homogeneous unit
in every degree; that `A_0` is of finite type when `A` is merely of finite type (true for a
retract, not stated). -/
def RouteCGradedUnitsSmooth : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (u : Multiplicative ι →* Aˣ),
    (∀ m : ι, ((u (Multiplicative.ofAdd m) : Aˣ) : A) ∈ 𝒜 m) →
    Algebra.Smooth k A →
    Algebra.Smooth k (SetLike.GradeZero.subalgebra 𝒜)

/-- L2 for a free grading group, with units only in the degrees of a basis.  Let `A` be a
commutative `k`-algebra graded by a commutative group `ι` that has a ℤ-basis `b` (indexed by any
type `κ`), and suppose that for every basis element `b j` there is a unit of `A` that is
homogeneous of degree `b j`.  If `A` is smooth over `k`, then so is the degree-0 part `A_0`.

The hypothesis is satisfiable: `A = k[T_1^{±1}, …, T_n^{±1}]` graded by `ℤ^n`, units `T_j`.

What it does NOT state: anything when `ι` has torsion or when homogeneous units exist only in
the degrees of a basis of a proper subgroup (the case "finite stabilisers" of the plan); that
the units can be chosen compatibly with a second structure.  The inverse of a homogeneous unit
is homogeneous; this is used in the proof and is not a hypothesis. -/
def RouteCGradedUnitsSmoothOfBasis : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (κ : Type w) (b : Module.Basis κ ℤ ι),
    (∀ j : κ, ∃ a ∈ 𝒜 (b j), IsUnit a) →
    Algebra.Smooth k A →
    Algebra.Smooth k (SetLike.GradeZero.subalgebra 𝒜)

end QHKernels.Spec

end
