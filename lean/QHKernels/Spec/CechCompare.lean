module

/-
Spec/CechCompare.lean — statement drafts for package P1 of lean/PLAN-rationality.md (§7), part 0:
the two Čech complexes of a system of abelian groups on the finite subsets of a linearly ordered
set — on ALL tuples ("unordered") and on finite subsets ("alternating", "ordered") — and the
statement that exactness in a given degree is the same for both.

STATUS: drafted by AI, unreviewed.  Compiles.

Why this file exists.  When it was written, Spec/SchemeCoh.lean and Spec/CechRees.lean both
declared `QHKernels.Spec.locCechD` (with different meanings), so no file could import both, while
the statements of package P1 need `CohomologyVanishesOn` of the first and `LocCechExactAt` of the
second.  The declaration of Spec/SchemeCoh.lean is now `locTupleCechD` and the obstruction is
gone, but the comparison is still split as it was then: this file imports only Mathlib and is
imported by Spec/ProjCoh.lean (sheaf side, with Spec/SchemeCoh.lean) and by Spec/ProjCohAlg.lean
(algebra side, with Spec/CechRees.lean).

The system.  `J` a linearly ordered type, `F σ` an abelian group for every finite subset `σ ⊆ J`,
`res σ τ : F σ → F τ` an additive map for EVERY pair `σ, τ` (only the maps with `σ ⊆ τ` are used;
the statements assume `res σ σ = id` and `res τ υ ∘ res σ τ = res σ υ` for `σ ⊆ τ ⊆ υ`).
Reading: `F σ = P(⋂_{i ∈ σ} U_i)` for a presheaf `P` and opens `U_i`; or `F σ = M[1/∏_{i ∈ σ} x_i]`.

* `tupleCechD res`: the differential on unordered cochains.  A `p`-cochain is a family
  `c s ∈ F (image of s)`, `s : Fin (p + 1) → J` ANY tuple (repetitions allowed, no alternation
  condition); `(d c) t = ∑ j, (-1) ^ j • res (c (t ∘ j.succAbove))`.
* `setCechD res`: the differential on alternating cochains, all positions together.  A cochain is
  a family `c σ ∈ F σ`, `σ : Finset J`; position `p` = the cochains that vanish outside
  `σ.card = p`; `(d c) τ = ∑_{i ∈ τ} (-1)^{#{j ∈ τ : j < i}} • res (c (τ ∖ {i}))`.  This has the
  shape of `locCechD` of Spec/CechRees.lean (augmented: `F ∅` in position `0`).
* `TupleCechExactAt res p`: every unordered `(p + 1)`-cocycle is `d` of a `p`-cochain.
* `SetCechExactAt res p`: every alternating cocycle of position `p` is `d` of a cochain of
  position `p - 1` (for `p = 0`: is zero).
* `CechTupleIffAlternating`: `TupleCechExactAt res p ↔ SetCechExactAt res (p + 2)` for every `p`.

* `awayCechRes 𝒜 f m hf σ τ`, `AwayCechExactAt 𝒜 f m hf p`: the system `σ ↦ (S_{f_σ})_0` of an
  ℕ-graded ring `S` and homogeneous `f i ∈ S_{m i}`, and exactness of its alternating complex.
  `awayCechRes` is the only definition of this file that contains proof terms: the two arguments
  required by Mathlib's `HomogeneousLocalization.awayMap` (`∏_{i ∈ τ∖σ} f i` is homogeneous,
  `SetLike.prod_mem_graded`; `∏_τ f = ∏_σ f · ∏_{τ∖σ} f`, `Finset.prod_sdiff`).

Not stated: a map between the two complexes, an isomorphism of cohomology groups, the degree `0`
(`H^0`), any statement for a preorder or for an unordered index set.
-/
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

@[expose] public section

namespace QHKernels.Spec

open HomogeneousLocalization

universe v

section System

variable {J : Type} [LinearOrder J] {F : Finset J → Type v} [∀ σ, AddCommGroup (F σ)]
  (res : ∀ σ τ : Finset J, F σ →+ F τ)

/-- The differential of the unordered Čech complex of the system `(F, res)`: for a cochain `c`
on the tuples `s : Fin (p + 1) → J` (all tuples; `c s ∈ F (image of s)`),
`(d c) t = ∑ j, (-1) ^ j • res (c (t ∘ j.succAbove))` for `t : Fin (p + 2) → J`. -/
def tupleCechD {p : ℕ} (c : ∀ s : Fin (p + 1) → J, F (Finset.univ.image s)) :
    ∀ t : Fin (p + 2) → J, F (Finset.univ.image t) :=
  fun t => ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
    res (Finset.univ.image (t ∘ j.succAbove)) (Finset.univ.image t) (c (t ∘ j.succAbove))

/-- The unordered Čech complex of `(F, res)` is exact in degree `p + 1`: every cocycle on the
`(p + 2)`-tuples is the differential of a cochain on the `(p + 1)`-tuples. -/
def TupleCechExactAt (p : ℕ) : Prop :=
  ∀ c : (∀ t : Fin (p + 2) → J, F (Finset.univ.image t)), tupleCechD res c = 0 →
    ∃ b : (∀ s : Fin (p + 1) → J, F (Finset.univ.image s)), tupleCechD res b = c

/-- The differential of the (augmented) alternating Čech complex of the system `(F, res)`, all
positions together: `(d c) τ = ∑_{i ∈ τ} (-1)^{#{j ∈ τ : j < i}} • res (c (τ ∖ {i}))`. -/
def setCechD (c : ∀ σ : Finset J, F σ) : ∀ τ : Finset J, F τ :=
  fun τ => ∑ i ∈ τ, ((-1 : ℤ) ^ (τ.filter (· < i)).card) • res (τ.erase i) τ (c (τ.erase i))

/-- The alternating Čech complex of `(F, res)` is exact at the position `p`: a cocycle `c`
supported on the subsets with `p` elements is `d b` for a cochain `b` supported on the subsets
with `p - 1` elements.  For `p = 0` this says `c = 0`. -/
def SetCechExactAt (p : ℕ) : Prop :=
  ∀ c : (∀ σ : Finset J, F σ), (∀ σ, σ.card ≠ p → c σ = 0) → setCechD res c = 0 →
    ∃ b : (∀ σ : Finset J, F σ), (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧ setCechD res b = c

end System

/-- Unordered versus alternating Čech complex: for a system `(F, res)` of abelian groups on the
finite subsets of a linearly ordered type `J`, with `res σ σ = id` and
`res τ υ ∘ res σ τ = res σ υ` for `σ ⊆ τ ⊆ υ`, and every `p`: the unordered complex is exact in
degree `p + 1` (cochains on `(p + 2)`-tuples) iff the alternating complex is exact at the position
`p + 2` (cochains on the subsets with `p + 2` elements).

`J` need not be finite.  Not stated: degree `0`; an isomorphism of cohomology groups. -/
def CechTupleIffAlternating : Prop :=
  ∀ (J : Type) [LinearOrder J] (F : Finset J → Type v) [∀ σ, AddCommGroup (F σ)]
    (res : ∀ σ τ : Finset J, F σ →+ F τ),
    (∀ σ, res σ σ = AddMonoidHom.id (F σ)) →
    (∀ σ τ υ : Finset J, σ ⊆ τ → τ ⊆ υ → (res τ υ).comp (res σ τ) = res σ υ) →
    ∀ p : ℕ, TupleCechExactAt res p ↔ SetCechExactAt res (p + 2)

/-! ### The system of the rings `(S_{f_σ})_0` -/

section Away

variable {S : Type*} [CommRing S] {τ : Type*} [SetLike τ S] [AddSubgroupClass τ S]
  (𝒜 : ℕ → τ) [GradedRing 𝒜] {J : Type} [LinearOrder J] (f : J → S) (m : J → ℕ)
  (hf : ∀ j, f j ∈ 𝒜 (m j))

/-- The system `σ ↦ (S_{f_σ})_0` (`f_σ = ∏_{i ∈ σ} f i`, Mathlib's `HomogeneousLocalization.Away`):
the canonical map `(S_{f_σ})_0 → (S_{f_τ})_0` for `σ ⊆ τ` (`HomogeneousLocalization.awayMap`, with
`f_τ = f_σ · ∏_{i ∈ τ ∖ σ} f i`), and `0` if `σ ⊄ τ`.  For `σ = ∅` the group is `(S_1)_0 ≅ S_0`. -/
noncomputable def awayCechRes (σ υ : Finset J) :
    Away 𝒜 (∏ i ∈ σ, f i) →+ Away 𝒜 (∏ i ∈ υ, f i) :=
  if h : σ ⊆ υ then
    (awayMap 𝒜 (SetLike.prod_mem_graded 𝒜 m f fun i _ => hf i)
      ((Finset.prod_sdiff h).symm.trans (mul_comm _ _))).toAddMonoidHom
  else 0

/-- The alternating Čech complex of the rings `(S_{f_σ})_0` (`SetCechExactAt` of
Spec/CechCompare.lean for the system `awayCechRes`) is exact at the position `p`: a cocycle
supported on the `σ` with `p` elements is the differential of a cochain supported on the `σ` with
`p - 1` elements.  Position `p + 1` is the term `⊕_{|σ| = p + 1} (S_{f_σ})_0` of the open Čech
complex in cohomological degree `p`; position `0` is `(S_1)_0`.

This is the "degree-0 part of the Čech complex of `S` on the `f i`", written with Mathlib's
homogeneous localisations.  Its comparison with `LocCechExactAt` and `locCechPiece` of
Spec/CechRees.lean is `AwayCechIffLocCech` in Spec/ProjCohAlg.lean. -/
def AwayCechExactAt (p : ℕ) : Prop :=
  SetCechExactAt (awayCechRes 𝒜 f m hf) p

end Away

end QHKernels.Spec

end
