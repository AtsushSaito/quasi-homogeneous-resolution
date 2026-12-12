module

/-
Spec/ProjProper.lean — statement drafts for task T006 (phase P2):
"`Proj B≥0 → Spec R` is proper", where `B≥0 = ⊕_{n ≥ 0} R_{≥ n} t^n` is the non-negative part of
the extended Rees algebra of docs/MATH.md §3 (step 4), i.e. the Rees algebra of the filtration
`R_{≥ n}` of an ℕ-graded ring `R`.

STATUS 2026-12-09: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

Design notes (for the reviewer):
* Only `def … : Prop` and the two auxiliary predicates they need.  No proofs, no instances.
* Mathlib has no Rees algebra of a filtration (`reesAlgebra` is for the powers of one ideal), and
  building `B≥0` as a concrete graded ring would need a `GradedRing` instance, i.e. proofs, in a
  spec file.  Instead the ring is characterised: `IsWeightedRees 𝒜 ℬ φ` says that the graded ring
  `(S, ℬ)` is, via the injective ring map `φ : S → A[X]`, the subring `⊕ R_{≥ n} X^n` of `A[X]`
  with its grading by the exponent of `X`.  The statements quantify over all such `(S, ℬ, φ)`;
  `WeightedReesExists` states that one exists, so that the universal statement is not vacuous.
-/
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory Polynomial

universe u

/-- `MemGE 𝒜 n a`: the element `a` of the ℕ-graded ring `A` lies in `A_{≥ n}`, i.e. all its
homogeneous components of degree `< n` vanish.  (`MemGE 𝒜 0 a` always holds.) -/
def MemGE {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℕ) (a : A) : Prop :=
  ∀ i < n, GradedRing.proj 𝒜 i a = 0

/-- `IsWeightedRees 𝒜 ℬ φ`: the ℕ-graded ring `(S, ℬ)` is the Rees algebra
`⊕_{n ≥ 0} A_{≥ n} X^n ⊆ A[X]` of the filtration `A_{≥ n}` of the ℕ-graded ring `(A, 𝒜)`:
`φ : S → A[X]` is an injective ring map and, for every `n`, the image of `ℬ n` is exactly
`{ a X^n | a ∈ A_{≥ n} }`.  It does NOT say that `(S, ℬ)` is the non-negative part of the
ℤ-graded extended Rees algebra `A[s]` (`deg s = -1`); that identification
(`B_n ≅ R_{≥ max(n,0)}`) is task T005. -/
def IsWeightedRees {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {S : Type u} [CommRing S] {τ : Type u} [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) (φ : S →+* A[X]) : Prop :=
  Function.Injective φ ∧
    ∀ (n : ℕ) (p : A[X]), (∃ b ∈ ℬ n, φ b = p) ↔ ∃ a : A, MemGE 𝒜 n a ∧ p = monomial n a

/-- Non-vacuity of the next statement: for every ℕ-graded commutative ring `(A, 𝒜)` there is a
graded ring `(S, ℬ)` with a map `φ` satisfying `IsWeightedRees 𝒜 ℬ φ`.  It does NOT state
uniqueness (uniqueness up to graded isomorphism follows from the definition but is not stated). -/
def WeightedReesExists : Prop :=
  ∀ (A : Type u) [CommRing A] (σ : Type u) [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    ∃ (S : Type u) (_ : CommRing S) (ℬ : ℕ → AddSubgroup S) (_ : GradedRing ℬ)
      (φ : S →+* A[X]), IsWeightedRees 𝒜 ℬ φ

/-- T006, `Proj B≥0 → Spec R` is proper (docs/MATH.md §3 step 4, scheme side).
Let `(A, 𝒜)` be an ℕ-graded commutative ring, of finite type as an algebra over its degree-0
part, and let `(S, ℬ, φ)` be its weighted Rees algebra `⊕ A_{≥ n} X^n`.  For the ring map
`ψ : A → ℬ 0` with `φ (ψ a) = a` (constant polynomial), the composite
`Proj ℬ → Spec (ℬ 0) → Spec A` is a proper morphism of schemes.

What it does NOT state: that `ψ` exists (it does, since `A_{≥ 0} = A`; here it is a hypothesis
that pins `ψ` down); that `Proj ℬ` is the coarse space of the stack
`[((X ∖ {v}) × 𝔸¹)/𝔾ₘ]` (no stacks in Mathlib); that the morphism is an isomorphism over
`X ∖ {v}`; anything about `A_0` being a field or `A` a domain (not needed for properness).
The paper argument for finite generation (generators `x_i X^j`, `1 ≤ j ≤ deg x_i`) is not
formalised. -/
def ProjWeightedReesProper : Prop :=
  ∀ (A : Type u) [CommRing A] (σ : Type u) [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (S : Type u) [CommRing S] (τ : Type u) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (φ : S →+* A[X]) (ψ : A →+* ℬ 0),
    Algebra.FiniteType (𝒜 0) A →
    IsWeightedRees 𝒜 ℬ φ →
    (∀ a : A, φ (ψ a : S) = C a) →
    IsProper (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom ψ))

end QHKernels.Spec

end
