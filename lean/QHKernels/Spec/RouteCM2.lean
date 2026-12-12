module

/-
Spec/RouteCM2.lean — statement drafts for task T053 (= C08, C09 of lean/PLAN-scheme-M.md,
milestone M2 of "route C"): the lemmas L7, L9, L10, the graded localisation, the `A_f` form of
L4, and the first end-to-end statement `StatementMSchemeFree` (T1 of the plan).

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

Content (in the order of the dependency graph).
* C08: `ReesGradedAlgebraExists` (`R[s]` is a ℤ-graded algebra with the pieces `reesPiece`),
  `ReesAwaySmooth` (`R[s]_f = R_f[s]` is smooth if `R_f` is), `PuncturedSmoothAway` (L9).
* Graded localisation: `AwayGradingExists`.
* `A_f` form of L4: `FreeQuotientSmoothAwayHomogeneous`, and its form for the charts of the `Proj`
  of a ray subring, `RayChartSmoothOfFree`.
* C09: `ProjDomainIrreducible` (L7), `ProjIsoOverUnitLocus` (L10),
  `RouteCProjSmoothOfAwayRadicalCover` (L5 with a covering up to radical).
* T1: `FreeOffVertex` (the freeness hypothesis), `StatementMSchemeFree`, and the corollary
  `StatementMSchemeStandardGraded` for `R` generated in degree 1.

Design notes (for the reviewer).
* `StatementMSchemeFree` is literally `StatementMScheme` (Spec/StatementM.lean) with one more
  hypothesis, `FreeOffVertex 𝒜`.  The conclusion is the same expression.
* `FreeOffVertex` is stated on `R` itself, not on `R[s]` (the plan's T1 has it on `D(B_+)`): for
  every homogeneous prime `P` of `R` not containing the irrelevant ideal there are homogeneous
  elements of two consecutive degrees outside `P`.  The degrees of the homogeneous elements
  outside a prime form a submonoid of `ℕ`; it contains two consecutive integers iff it generates
  `ℤ`.  So the condition says: the stabiliser `μ_r` of the `𝔾ₘ`-action at the generic point of
  `V(P)` is trivial (`r` = gcd of those degrees).
* Plan correction (L5 is not enough as stated).  The charts used for `Proj B≥0` are `D_+(f)`,
  `f ∈ R_d`, `d > 0`.  These `f` do not span the irrelevant ideal of `B≥0`, only an ideal with the
  same radical: for `R = k[x]`, `deg x = 2`, the element `x·s` has degree 1 and is not in
  `(x)·B≥0`, while `(x s)² = x · (x s²)` is.  Hence `RouteCProjSmoothOfAwayRadicalCover`.
* The ring `B≥0` is the ray subring (`IsRaySubring`, Spec/RouteCRay.lean) of `B = R[s]` for
  `χ = 1`.  No statement here mentions it except through `RayChartSmoothOfFree`.
* Universe levels: rings in `u`; grading groups in `v`; index types of bases and families in `w`.
-/
public import QHKernels.Spec.StatementM
public import QHKernels.Spec.RouteCFree
public import QHKernels.Spec.RouteCRay
public import QHKernels.Spec.Rees
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u v w

/-! ### C08: the extended Rees algebra `R[s]` as a graded algebra; L9 -/

/-- C08 (L8 of the plan): for an ℕ-graded `k`-algebra `(R, 𝒜)`, the polynomial ring `R[s]`
(`s = Polynomial.X`) has a ℤ-grading as a `k`-algebra (a Mathlib `GradedAlgebra`) whose degree-`n`
piece is the set `reesPiece 𝒜 n` of Spec/Rees.lean (`deg (r s^a) = deg r − a`).

This upgrades `Rees2` (unit, products, unique decomposition of the bare sets) to an instance.
What it does NOT state: `B_0 ≅ R` (that is `Rees1` for `n = 0`); `B_f = R_f[s]` (Mathlib's
`Polynomial.isLocalization`; see `ReesAwaySmooth` for the consequence used here); finite
generation of the non-negative part. -/
def ReesGradedAlgebraExists : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    ∃ (𝒷 : ℤ → Submodule k (Polynomial R)) (_ : GradedAlgebra 𝒷),
      ∀ n : ℤ, (𝒷 n : Set (Polynomial R)) = reesPiece 𝒜 n

/-- C08, `B_f = R_f[s]`, in the form used later: if the localisation `R_f` is smooth over `k`,
then so is the localisation of `R[s]` at the constant polynomial `f`.

What it does NOT state: the isomorphism `R[s]_f ≅ R_f[s]` itself (it is used in the proof);
anything about gradings. -/
def ReesAwaySmooth : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] (f : R),
    Algebra.Smooth k (Localization.Away f) →
    Algebra.Smooth k (Localization.Away (Polynomial.C f : Polynomial R))

/-- L9 (`PuncturedSmoothAway` of the plan): the translation of (A4) from schemes to rings.  In
the setting `QHSetting k R 𝒜` (in particular: the punctured cone `Spec R ∖ V(R_+)` is smooth
over `k`), for every element `f` of the irrelevant ideal `R_+` the ring `R_f` is a smooth
`k`-algebra.

The plan has this for homogeneous `f` of positive degree; such `f` lie in `R_+`.
The hypothesis is satisfiable (`R = k[x]`).  What it does NOT state: the converse (smoothness of
all `R_f` gives smoothness of the punctured cone; true, not stated); anything for `f ∉ R_+`
(false in general: `f = 1` and `R` singular at the vertex). -/
def PuncturedSmoothAway : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 →
    ∀ f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal, Algebra.Smooth k (Localization.Away f)

/-! ### The grading of a localisation at a homogeneous element -/

/-- Graded localisation.  Let `A` be a `k`-algebra graded by a commutative group `ι`, and `f`
homogeneous of degree `d`.  Then the localisation `A_f` has a grading by `ι` as a `k`-algebra in
which `x` has degree `m` iff `x · f^n` is the image of an element of `A_{m + n d}` for some `n`
(i.e. `x = a / f^n` with `a ∈ A_{m + n d}`).

Consequences of the characterisation (not stated separately): `a/1` has degree `m` for
`a ∈ A_m`; `1/f` has degree `−d`.  What it does NOT state: uniqueness of the grading (the
pieces are determined by the formula); the identification of the degree-0 part with Mathlib's
`HomogeneousLocalization.Away 𝒜 f` (used in the proof of `FreeQuotientSmoothAwayHomogeneous`);
anything for a grading monoid that is not a group (e.g. `ℕ`: the localisation is graded by `ℤ`). -/
def AwayGradingExists : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (d : ι) (f : A), f ∈ 𝒜 d →
    ∃ (𝒢 : ι → Submodule k (Localization.Away f)) (_ : GradedAlgebra 𝒢),
      ∀ (m : ι) (x : Localization.Away f), x ∈ 𝒢 m ↔
        ∃ n : ℕ, ∃ a ∈ 𝒜 (m + n • d),
          x * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a

/-! ### The `A_f` form of L4 -/

/-- L4 for a localisation at a homogeneous element (the form left open in Spec/RouteCFree.lean).
Let `A` be a `k`-algebra graded by a commutative group `ι` with a finite ℤ-basis, and `f`
homogeneous.  Suppose `A_f` is smooth over `k`, and the action is free on `D(f)`:
`stabLattice 𝒜 P = ⊤` for every homogeneous prime `P` of `A` with `f ∉ P`.  Then the degree-0
part `(A_f)_0` (Mathlib's `HomogeneousLocalization.Away 𝒜 f`) is smooth over `k`, in the sense
that the ring map `k → A_0 → (A_f)_0` is smooth (`RingHom.Smooth`; Mathlib has no `k`-algebra
instance on `Away 𝒜 f` for a general base).

The hypotheses are satisfiable where `FreeQuotientSmooth` does not apply: `A = k[x, y]` with
degrees `1, 1`, `f = x` (`A_f = k[x, x⁻¹, y]`, `(A_f)_0 = k[y/x]`); `A` itself is not free at
`P = (x, y)`.  The freeness hypothesis cannot be dropped (`A = k[x, y, z]`, degrees `1, 1, −2`,
`f = 1`: a quadric cone).

What it does NOT state: smoothness of `A_0`; anything about `Proj`; anything for a grading group
with torsion. -/
def FreeQuotientSmoothAwayHomogeneous : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (κ : Type w) [Finite κ] (_ : Module.Basis κ ℤ ι) (d : ι) (f : A), f ∈ 𝒜 d →
    Algebra.Smooth k (Localization.Away f) →
    (∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → f ∉ P → stabLattice 𝒜 P = ⊤) →
    ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap k (𝒜 0))).Smooth

/-- L4 for the charts of the `Proj` of a ray subring (§3.4 of the plan: "every chart
`(A_f)_0 = S_(f)` of `Proj S` is smooth").  Let `A` be a `k`-algebra graded by a commutative group
`ι` with a finite ℤ-basis, `χ ∈ ι`, and `(S, ℬ, φ)` a ray subring `⊕_j A_{jχ}` of `A`
(`IsRaySubring`).  Let `F ∈ S` be homogeneous (of any degree `j`).  If `A_{φ F}` is smooth over
`k` and `stabLattice 𝒜 P = ⊤` for every homogeneous prime `P` of `A` with `φ F ∉ P`, then the
chart ring `(S_F)_0 = HomogeneousLocalization.Away ℬ F` is smooth over `k` (the ring map
`k → S_0 → (S_F)_0` is smooth).

The hypothesis is about `A`, not about `S`: the charts of `Proj S` are the degree-0 parts of
localisations of `A`.  What it does NOT state: smoothness of `Proj ℬ` (combine with
`RouteCProjSmoothOfAwayRadicalCover`); anything when the stabilisers are finite and
non-trivial. -/
def RayChartSmoothOfFree : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (κ : Type w) [Finite κ] (_ : Module.Basis κ ℤ ι) (χ : ι)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A), IsRaySubring 𝒜 χ ℬ (φ : S →+* A) →
    ∀ (j : ℕ) (F : S), F ∈ ℬ j →
    Algebra.Smooth k (Localization.Away (φ F)) →
    (∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → φ F ∉ P → stabLattice 𝒜 P = ⊤) →
    ((fromZeroRingHom ℬ (Submonoid.powers F)).comp (algebraMap k (ℬ 0))).Smooth

/-! ### C09: `Proj` of a domain, the unit locus, coverings up to radical -/

/-- L7 (`ProjDomainIrreducible` of the plan).  Let `A` be an ℕ-graded commutative ring that is a
domain.  For every `f ≠ 0` the basic open set `D_+(f)` is dense in `Proj 𝒜`.

(If `Proj 𝒜` is empty this is trivially true.  Otherwise the zero ideal is a point of `Proj 𝒜`
lying in every non-empty open set.)  What it does NOT state: that `Proj 𝒜` is non-empty,
irreducible or integral as a scheme; anything when `A` is not a domain (false: two lines). -/
def ProjDomainIrreducible : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (σ : Type v) [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A), f ≠ 0 →
    Dense (Proj.basicOpen 𝒜 f : Set (Proj 𝒜))

/-- L10 (`ProjIsoOverUnitLocus` of the plan), in the open-immersion form.  Let `(S, ℬ)` be an
ℕ-graded domain, `d > 0`, `g ∈ S_d`, `ρ ∈ S_0`, `F = g ρ ≠ 0`, and suppose that every
`a ∈ S_{n d}` can be moved to degree 0 along `g`: there is `b ∈ S_0` with `b g^n = a ρ^n`.
(For `S = B≥0`, `B = R[s]`, `g = f ∈ R_d`, `ρ = f s^d`: `b = a s^{n d}`.  This is the condition
"`S_ρ` has a homogeneous unit of degree `d`" of (I4) in the plan, written without localising.)
Then the chart `D_+(F) = Spec (S_F)_0 → Proj ℬ → Spec S_0` is an open immersion with image the
basic open set `D(ρ)`.

What it does NOT state: that `Proj ℬ → Spec S_0` is an isomorphism over `D(ρ)`, i.e. that the
preimage of `D(ρ)` is exactly `D_+(F)` (true under the same hypotheses, not stated; the plan's
form `IsIso (toSpecZero ∣_ D(ρ))` is left for milestone M6); anything when `S` is not a domain
(the proof uses it only for the injectivity of `S_0 → (S_F)_0`). -/
def ProjIsoOverUnitLocus : Prop :=
  ∀ (S : Type u) [CommRing S] [IsDomain S] (τ : Type v) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (d : ℕ) (hd : 0 < d) (g : S) (ρ : ℬ 0) (F : S) (hF : F ∈ ℬ d),
    g ∈ ℬ d → F = g * ρ → F ≠ 0 →
    (∀ (n : ℕ), ∀ a ∈ ℬ (n * d), ∃ b ∈ ℬ 0, b * g ^ n = a * (ρ : S) ^ n) →
    ∃ _ : IsOpenImmersion (Proj.awayι ℬ F hF hd ≫ Proj.toSpecZero ℬ),
      (Proj.awayι ℬ F hF hd ≫ Proj.toSpecZero ℬ).opensRange = PrimeSpectrum.basicOpen ρ

/-- L5 with a covering up to radical.  As `RouteCProjSmoothOfAwayCover`
(Spec/RouteCProjSmooth.lean), but the family `f j` of homogeneous elements of positive degree
only has to generate the irrelevant ideal up to radical: `A_+ ⊆ √(f j : j)`.  If every chart
`k → A_0 → (A_{f j})_0` is smooth, then `Proj 𝒜 → Spec A_0 → Spec k` is smooth.

Needed because the natural charts of `Proj B≥0` do not span the irrelevant ideal (see the file
header).  What it does NOT state: see `RouteCProjSmoothOfAwayCover`. -/
def RouteCProjSmoothOfAwayRadicalCover : Prop :=
  ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (κ : Type w) (f : κ → A) (m : κ → ℕ),
    (∀ j, f j ∈ 𝒜 (m j)) → (∀ j, 0 < m j) →
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
    (∀ j, ((fromZeroRingHom 𝒜 (Submonoid.powers (f j))).comp (algebraMap k (𝒜 0))).Smooth) →
    Smooth (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))

/-! ### T1: Statement M (scheme version) when the action is free off the vertex -/

/-- The freeness hypothesis of T1: the `𝔾ₘ`-action on the punctured cone `Spec R ∖ V(R_+)` given
by the ℕ-grading `𝒜` has trivial stabilisers.  Formally: for every homogeneous prime `P` of `R`
that does not contain the irrelevant ideal `R_+`, there are homogeneous elements of two
consecutive degrees `n`, `n + 1` outside `P`.

Why this is freeness: the degrees of the homogeneous elements outside `P` form a submonoid of
`ℕ`; it generates the group `ℤ` iff it contains two consecutive integers; and the stabiliser of
the generic point of `V(P)` is `μ_r`, `r` the gcd of those degrees.

It is checkable and not vacuous.
* It holds when `R` is generated by `R_1` over `R_0` (standard grading: cones over projective
  varieties): `1 ∈ R_0` and some element of `R_1` lie outside `P` (`n = 0`).  More generally it
  holds when `R_+ ⊆ √(R_1 · R)`.
* It FAILS for `R = k[x, y]` with weights `(1, 2)` at `P = (x)` (only even degrees outside `P`:
  the point with stabiliser `μ_2`), and for `R = k[x]` with `deg x = 2` at `P = 0`.  So
  `StatementMSchemeFree` says nothing about these rings.

It does NOT say that `R` is generated in degree 1, nor that the weights are coprime; it does NOT
mention the vertex (primes containing `R_+` are not constrained). -/
def FreeOffVertex {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  ∀ P : Ideal R, P.IsPrime → P.IsHomogeneous 𝒜 →
    ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ P →
    ∃ n : ℕ, (∃ a ∈ 𝒜 n, a ∉ P) ∧ ∃ b ∈ 𝒜 (n + 1), b ∉ P

/-- T1 (`StatementMSchemeFree` of the plan): `StatementMScheme` under the additional hypothesis
`FreeOffVertex 𝒜`.  For a field `k` and an ℕ-graded `k`-algebra `(R, 𝒜)` that is a domain, of
finite type, with `R_0 = k` and smooth punctured cone (`QHSetting`), such that the `𝔾ₘ`-action
is free off the vertex (`FreeOffVertex`), there are a scheme `X'` and a morphism
`π : X' → Spec R` with `X'` smooth over `k`, `π` proper, and `π` birational
(`Scheme.BirationalOver π (𝟙 _)`).

The setting and the conclusion are those of `StatementMScheme`, verbatim.  The class covered:
standard-graded `R` (see `StatementMSchemeStandardGraded`), i.e. affine cones over smooth
projective varieties with their homogeneous coordinate ring normal enough to be smooth off the
vertex; there `X'` is the blow-up of the vertex.  In the proof `X' = Proj ⊕_{n ≥ 0} B_n`,
`B = R[s]`; when `R = k` (no element of positive degree) `X' = Spec R`.

What it does NOT state: anything when some point of the punctured cone has a non-trivial
stabiliser (weights `(1, 2)`, …) — that is the general `StatementMScheme`, milestones M3–M5;
that `π` is an isomorphism over the punctured cone (true for the `X'` of the proof, not stated;
M6); which scheme `X'` is; projectivity of `π`. -/
def StatementMSchemeFree : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → FreeOffVertex 𝒜 →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R)))

/-- A standard-graded algebra is free off the vertex: if `R` is generated as a `k`-algebra by
its degree-1 part `R_1`, then `FreeOffVertex 𝒜` holds (`1 ∈ R_0` and some element of `R_1` lie
outside every prime not containing `R_+`).

What it does NOT state: the converse (not examined here). -/
def StandardGradedFreeOffVertex : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    Algebra.adjoin k (𝒜 1 : Set R) = ⊤ → FreeOffVertex 𝒜

/-- Corollary of T1 for standard-graded rings.  For a field `k` and an ℕ-graded `k`-algebra
`(R, 𝒜)` that is a domain, satisfies `QHSetting` (finite type, `R_0 = k`, smooth punctured cone)
and is generated as a `k`-algebra by `R_1`, the conclusion of `StatementMScheme` holds.

Geometrically: `Spec R` is the affine cone over the projective variety `Proj R ⊆ ℙ^N` (smooth,
because the punctured cone is), and `X'` can be taken to be the blow-up of the vertex, the total
space of `𝒪(−1)` over `Proj R`.  What it does NOT state: that identification; anything for
weights other than `(1, …, 1)`. -/
def StatementMSchemeStandardGraded : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
    QHSetting k R 𝒜 → Algebra.adjoin k (𝒜 1 : Set R) = ⊤ →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R)))

end QHKernels.Spec

end
