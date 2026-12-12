module

/-
Spec/RouteCRay.lean — statement drafts for task T051 (= C07 of lean/PLAN-scheme-M.md, lemma L6,
definition D3): the ray subring `⊕_{j ≥ 0} A_{jχ}` of a graded algebra and its finite generation.

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

Design notes (for the reviewer):
* Only `def … : Prop`.  No proofs, no instances.
* As in Spec/ProjProper.lean (`IsWeightedRees`), the ring is characterised, not constructed:
  `IsRaySubring 𝒜 χ ℬ φ` says that the ℕ-graded ring `(S, ℬ)` is, via the injective ring map
  `φ : S → A`, the subring `Σ_j A_{jχ}` of `A`, with `ℬ j` corresponding to `A_{jχ}`.
* CAUTION (degenerate `χ`).  With `φ` landing in `A` (the signature of the plan, D3) the predicate
  describes the *internal* sum `Σ_j A_{jχ} ⊆ A`.  This is the ray subring `⊕_j A_{jχ}` only when
  `j ↦ j • χ` is injective on `ℕ` (for a torsion-free grading group: `χ ≠ 0`).  If `j • χ = j' • χ`
  with `j ≠ j'`, then `IsRaySubring` forces `A_{jχ} = 0`; e.g. for `χ = 0` it forces `A_0 = 0`,
  i.e. `A` is the zero ring.  So an unrestricted existence statement is FALSE (counterexample:
  `A = ℤ` trivially graded, `χ = 0`), and `RaySubringExists` carries the injectivity hypothesis.
  The finiteness statements are stated without it (they hold in the degenerate case as well).
* The grading group `ι` is any commutative additive group (not only `ℤ^n`); no finiteness of `ι`
  is assumed.
-/
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace QHKernels.Spec

universe u v w

/-- `IsRaySubring 𝒜 χ ℬ φ`: the family `ℬ : ℕ → τ` of additive subgroups of the ring `S` is, via
the injective ring map `φ : S → A`, the family `j ↦ A_{jχ}` of pieces of `𝒜` along the ray
`ℕ • χ`: for every `j`, the image of `ℬ j` under `φ` is exactly `𝒜 (j • χ)`.

It does NOT say that `ℬ` is a grading of `S` or that `𝒜` is a grading of `A` (the statements below
assume both separately); it does NOT say that `j ↦ j • χ` is injective (see the caution in the file
header: if it is not, the predicate forces the repeated pieces to vanish); it does NOT mention a
base ring. -/
def IsRaySubring {A : Type u} [CommRing A] {ι : Type v} [AddCommGroup ι]
    {σ : Type*} [SetLike σ A] (𝒜 : ι → σ) (χ : ι)
    {S : Type u} [CommRing S] {τ : Type*} [SetLike τ S]
    (ℬ : ℕ → τ) (φ : S →+* A) : Prop :=
  Function.Injective φ ∧ ∀ (j : ℕ) (a : A), (∃ b ∈ ℬ j, φ b = a) ↔ a ∈ 𝒜 (j • χ)

/-- Non-vacuity of the statements below: for a commutative ring `k`, a `k`-algebra `A` graded by
a commutative group `ι`, and `χ : ι` such that `j ↦ j • χ` is injective on `ℕ`, there is an
ℕ-graded `k`-algebra `(S, ℬ)` with a `k`-algebra map `φ : S → A` satisfying
`IsRaySubring 𝒜 χ ℬ φ`.

It does NOT state uniqueness.  It does NOT cover `χ` with `j • χ = j' • χ` for some `j ≠ j'`
(there the statement without the hypothesis is false: `A = ℤ`, `χ = 0`). -/
def RaySubringExists : Prop :=
  ∀ (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (χ : ι),
    Function.Injective (fun j : ℕ => j • χ) →
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S)
      (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] A), IsRaySubring 𝒜 χ ℬ (φ : S →+* A)

/-- L6, first half: the degree-0 part of a graded algebra of finite type is of finite type.
Let `k` be a commutative ring and `A` a `k`-algebra of finite type, graded by a commutative
group `ι` (pieces `𝒜 i` are `k`-submodules).  Then the `k`-algebra `𝒜 0` is of finite type.

It does NOT state that `𝒜 0` is finitely presented, nor anything about the other pieces `𝒜 i`
as modules over `𝒜 0`. -/
def RayGradeZeroFiniteType : Prop :=
  ∀ (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜],
    Algebra.FiniteType k A → Algebra.FiniteType k (𝒜 0)

/-- L6, over the base ring: the ray subring of a graded algebra of finite type over `k` is of
finite type over `k`.  Here `(S, ℬ)` is an ℕ-graded `k`-algebra and `φ : S → A` a `k`-algebra map
with `IsRaySubring 𝒜 χ ℬ φ`.

It does NOT assume `j ↦ j • χ` injective; it does NOT state finite presentation. -/
def RaySubringFiniteTypeOver : Prop :=
  ∀ (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (χ : ι)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A),
    Algebra.FiniteType k A → IsRaySubring 𝒜 χ ℬ (φ : S →+* A) → Algebra.FiniteType k S

/-- L6 in the form of the plan (the hypothesis of Mathlib's properness of `Proj S → Spec S_0`):
the ray subring of a graded algebra of finite type over `k` is of finite type over its own
degree-0 part.  Here `(S, ℬ)` is any ℕ-graded commutative ring (no `k`-algebra structure on `S`
is assumed) and `φ : S → A` a ring map with `IsRaySubring 𝒜 χ ℬ φ`.

It does NOT state that `S` or `ℬ 0` is of finite type over `k` (see `RaySubringFiniteTypeOver`
and `RayGradeZeroFiniteType`); it does NOT assume `j ↦ j • χ` injective. -/
def RaySubringFiniteType : Prop :=
  ∀ (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (χ : ι)
    (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (φ : S →+* A),
    Algebra.FiniteType k A → IsRaySubring 𝒜 χ ℬ φ → Algebra.FiniteType (ℬ 0) S

end QHKernels.Spec

end
