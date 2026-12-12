module

/-
Spec/RationalOmega4Step.lean — statement drafts added while working on Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md (`RouteCStepOmegaCechIff` of
Spec/RationalOmega2.lean): formal smoothness of the weighted Rees algebras over the polynomial
ring in the parameter (`A′` over `k[τ]`, `A″` over `k[τ″]`), the input of Lemma 5.4
(`ReesRootTopForm` of Spec/RationalOmega3Step.lean).

STATUS: drafted by AI, unreviewed.

Reviewing burden.  No auxiliary definition; every `def` is a `Prop` statement.  Both have a
proof draft (compiles locally) in QHKernels/TopForms/StepRoot/StepTau*.lean.

Statements.
* `ReesFormallySmoothOverTau` — `k` any commutative ring, `A` a smooth `ZMod r`-graded
  `k`-algebra, `τ = T⁻¹ ∈ A′ = weightedReesAdjoin 𝒜 1`: the ring map `k[X] → A′`, `X ↦ τ`, is
  formally smooth.
* `ReesRootFormallySmoothOverTau` — the same for `A″ = weightedReesAdjoin 𝒜 r` and
  `τ″ = T^{-r}`: `k[X] → A″`, `X ↦ τ″`, is formally smooth.  (No hypothesis on the
  characteristic: `A′ = A″[t]/(t^r - τ″)` is not étale over `A″` when the characteristic
  divides `r`, but formal smoothness over the parameter descends.)
-/
public import QHKernels.Spec.RationalOmega3Step
public import Mathlib.RingTheory.RingHom.Smooth

@[expose] public section

namespace QHKernels.Spec

open LaurentPolynomial

universe u

/-- `A′ = weightedReesAdjoin 𝒜 1` is formally smooth over `k[τ]`, `τ = T⁻¹`.  See the header. -/
def ReesFormallySmoothOverTau : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] (r : ℕ) [NeZero r]
    (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜], Algebra.Smooth k A →
    ∀ τ : weightedReesAdjoin 𝒜 1, (τ : A[T;T⁻¹]) = T (-1) →
      (Polynomial.aeval τ : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 1).toRingHom.FormallySmooth

/-- `A″ = weightedReesAdjoin 𝒜 r` is formally smooth over `k[τ″]`, `τ″ = T^{-r}`.  See the
header. -/
def ReesRootFormallySmoothOverTau : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] (r : ℕ) [NeZero r]
    (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜], Algebra.Smooth k A →
    ∀ τ'' : weightedReesAdjoin 𝒜 r, (τ'' : A[T;T⁻¹]) = T (-(r : ℤ)) →
      (Polynomial.aeval τ'' : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 r).toRingHom.FormallySmooth

end QHKernels.Spec

end
