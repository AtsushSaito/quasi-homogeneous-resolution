module

/-
TopForms/StepFine/CoreDefs.lean — the two statements into which the core of Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md (`Spec.RouteCStepOmegaCechIff`) is split, as
`Prop`s (no proof here), in the setting of `step_core` of StructureSheaf/StepCore.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: `(A, 𝒜)` a domain graded by `ι`, `ω : ι →+ ZMod r`, `(B, ℬ, φ)` a graded model of the
step; `h α ∈ 𝒜 (mh α)` non-zero with `ω (mh α) = 0` and `A[1/h α]` smooth; `hB α ∈ B` with
`φ (hB α) = C (h α)`; `dd` with `⋀^{dd+1} Ω_{A/k}` killed by powers of the `h α`.
* `StepKOver` (Lemma K-ω + Lemma 5.4 for the localisations `A[1/h_σ]`): with moreover non-zero
  `x β ∈ 𝒜 (d β)`, `ω (d β) ≠ 0`, generating all homogeneous elements with `ω ≠ 0`, and
  `y β ∈ B`, `φ (y β) = C (x β) * T (ω(d β))`: for a family `X : J → B` containing the `hB α`
  (at `gH α`) and the `y β` (at `gY β`), all `gH α` below all `gY β`, and a non-empty set `σ₀` of
  indices `α`: the multidegree-`0` complex of `⋀^{dd+1} Ω_{B/k}` on the `y β` over the base
  `σ₀` is exact at every position.  (Hypothesis `hK` of `gChain_exact_iff`.)
* `StepHIff` (termwise identification on the `h α`): the multidegree-`0` complexes of
  `⋀^{dd+1} Ω_{B/k}` on the `hB α` and of `⋀^{dd} Ω_{A/k}` on the `h α` are exact at the same
  positions `p ≥ 2`.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.TopForms.StepRoot.StepChainOver

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega4

universe u

/-- See the file header. -/
def StepKOver : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    (ι : Type) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (r : ℕ) [NeZero r] (ω : ι →+ ZMod r)
    (B : Type u) [CommRing B] [Algebra k B] (ℬ : stepLattice ω → Submodule k B)
    [GradedAlgebra ℬ] (φ : B →ₐ[k] A[T;T⁻¹]), IsStep 𝒜 ω ℬ φ → 2 ≤ r →
    ∀ (a c : ℕ) (h : Fin a → A) (mh : Fin a → ι), (∀ α, h α ∈ 𝒜 (mh α)) →
      (∀ α, ω (mh α) = 0) → (∀ α, h α ≠ 0) →
      (∀ α, Algebra.Smooth k (Localization.Away (h α))) →
    ∀ (x : Fin c → A) (d : Fin c → ι), (∀ β, x β ∈ 𝒜 (d β)) → (∀ β, ω (d β) ≠ 0) →
      (∀ β, x β ≠ 0) →
      (∀ (m : ι) (z : A), z ∈ 𝒜 m → ω m ≠ 0 → z ∈ Ideal.span (Set.range x)) → 0 < c →
    ∀ (hB : Fin a → B) (δH : Fin a → stepLattice ω), (∀ α, hB α ∈ ℬ (δH α)) →
      (∀ α, (δH α).1 = (mh α, 0)) → (∀ α, φ (hB α) = C (h α)) →
    ∀ (y : Fin c → B) (dy : Fin c → stepLattice ω), (∀ β, y β ∈ ℬ (dy β)) →
      (∀ β, (dy β).1 = (d β, stepWeight ω (d β))) →
      (∀ β, φ (y β) = C (x β) * T (stepWeight ω (d β))) →
    ∀ (dd : ℕ), (∀ α, ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h α ^ N • η = 0) →
    ∀ (J : Type) [LinearOrder J] [Fintype J] (X : J → B) (Δ : J → stepLattice ω)
      (gH : Fin a → J) (gY : Fin c → J), StrictMono gH → StrictMono gY →
      (∀ α β, gH α < gY β) → (∀ α, X (gH α) = hB α) → (∀ α, Δ (gH α) = δH α) →
      (∀ β, X (gY β) = y β) → (∀ β, Δ (gY β) = dy β) →
    ∀ (σ₀ : Finset (Fin a)), σ₀.Nonempty → ∀ q : ℕ,
      LocExactOver X (⋀[B]^(dd + 1) Ω[B⁄k]) (σ₀.image gH)
        (Finset.univ.image gY ∪ σ₀.image gH)
        (locCechPieceG X (⋀[B]^(dd + 1) Ω[B⁄k])
          (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p) Δ 0) q

/-- See the file header. -/
def StepHIff : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    (ι : Type) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (r : ℕ) [NeZero r] (ω : ι →+ ZMod r)
    (B : Type u) [CommRing B] [Algebra k B] (ℬ : stepLattice ω → Submodule k B)
    [GradedAlgebra ℬ] (φ : B →ₐ[k] A[T;T⁻¹]), IsStep 𝒜 ω ℬ φ → 2 ≤ r →
    (∃ (m : ι) (z : A), z ∈ 𝒜 m ∧ ω m ≠ 0 ∧ z ≠ 0) →
    ∀ (a : ℕ) (h : Fin a → A) (mh : Fin a → ι), (∀ α, h α ∈ 𝒜 (mh α)) →
      (∀ α, ω (mh α) = 0) → (∀ α, h α ≠ 0) →
      (∀ α, Algebra.Smooth k (Localization.Away (h α))) →
    ∀ (hB : Fin a → B) (δH : Fin a → stepLattice ω), (∀ α, hB α ∈ ℬ (δH α)) →
      (∀ α, (δH α).1 = (mh α, 0)) → (∀ α, φ (hB α) = C (h α)) →
    ∀ (dd : ℕ), (∀ α, ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h α ^ N • η = 0) →
    ∀ p : ℕ, 2 ≤ p →
      (LocCechExactAt hB (⋀[B]^(dd + 1) Ω[B⁄k])
          (locCechPieceG hB (⋀[B]^(dd + 1) Ω[B⁄k])
            (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p) δH 0) p ↔
        LocCechExactAt h (⋀[A]^dd Ω[A⁄k])
          (locCechPieceG h (⋀[A]^dd Ω[A⁄k]) (kaehlerTopPiece k 𝒜 dd) mh 0) p)

end QHKernels.RationalOmega5

end
