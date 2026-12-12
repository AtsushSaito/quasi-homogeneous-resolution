module

/-
Rationality/Basic.lean — "d < Σ w ⇒ R has a rational resolution" (without the Γ clause), and the
converse under the explicit hypothesis `Spec.ResolutionIndependenceCR` (Chatzistamatiou–Rülling).

The theorems named `…_assuming_CR` take `ResolutionIndependenceCR` as their first argument.  They
are NOT proofs of the unconditional statements and are not registered in targets.txt (a non-vacuity
witness would have to prove the hypothesis).
-/

public import QHKernels.Spec.Rationality
public import QHKernels.CompleteIntersection.RationalO

@[expose] public section

namespace QHKernels.Rationality

open AlgebraicGeometry CategoryTheory QHKernels.Spec

universe u

/-! ### Unconditional: `d < Σ w ⇒` a resolution with vanishing higher cohomology of `𝒪` -/

theorem hypersurfaceHasRationalResolutionWeak : HypersurfaceHasRationalResolutionWeak.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0 hQ hlt
  obtain ⟨X', π, hs, hp, hb, hi, hiff⟩ :=
    RationalO.hypersurfaceRationalO k N w d f hf hf0 hd hN hw 𝒜 hx hx0 hQ
  exact ⟨X', π, ⟨hs, hp, hb⟩, hi, hiff.2 hlt⟩

theorem completeIntersectionHasRationalResolutionWeak :
    CompleteIntersectionHasRationalResolutionWeak.{u} := by
  intro k _ N c w d f hf hd hreg hN hw I hI _ 𝒜 _ hx hQ hlt
  obtain ⟨X', π, hs, hp, hb, hi, hiff⟩ :=
    CompleteIntersection.completeIntersectionRationalO k N c w d f hf hd hreg hN hw I hI 𝒜 hx hQ
  exact ⟨X', π, ⟨hs, hp, hb⟩, hi, hiff.2 hlt⟩

/-! ### Conditional on `ResolutionIndependenceCR` (perfect field) -/

section Hypersurface

variable (hCR : ResolutionIndependenceCR.{u}) (k : Type u) [Field k] [PerfectField k] (N : ℕ)
  (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k)
  (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0) (hd : 0 < d) (hN : 3 ≤ N)
  (hw : ∀ i, 0 < w i) [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
  (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
  (hx0 : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
  (hQ : QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜)

include hCR hf hf0 hd hN hw hx hx0 hQ

/-- Under `ResolutionIndependenceCR`: if SOME resolution of `Spec R` (any resolution, not only the
constructed one) has `H^i(𝒪) = 0` for all `i > 0`, then `d < Σ w_i`. -/
theorem hypersurface_lt_of_vanishing_assuming_CR
    (X₁ : Scheme.{u}) (π₁ : X₁ ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ Ideal.span {f})))
    (h₁ : IsResolution k π₁)
    (hv : ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X₁) i ⊤) :
    d < ∑ i, w i := by
  obtain ⟨X', π, hs, hp, hb, -, hiff⟩ :=
    RationalO.hypersurfaceRationalO k N w d f hf hf0 hd hN hw 𝒜 hx hx0 hQ
  exact hiff.1 fun i hi => (hCR k _ hQ.1 X₁ X' π₁ π h₁ ⟨hs, hp, hb⟩ i hi).1 (hv i hi)

/-- Under `ResolutionIndependenceCR`: if `Σ w_i ≤ d` then NO resolution of `Spec R` has
`H^i(𝒪) = 0` for all `i > 0`. -/
theorem hypersurface_not_vanishing_assuming_CR (hle : ∑ i, w i ≤ d)
    (X₁ : Scheme.{u}) (π₁ : X₁ ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ Ideal.span {f})))
    (h₁ : IsResolution k π₁) :
    ¬ ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X₁) i ⊤ := fun hv =>
  absurd hle (not_le.2 (hypersurface_lt_of_vanishing_assuming_CR hCR k N w d f hf hf0 hd hN hw 𝒜
    hx hx0 hQ X₁ π₁ h₁ hv))

/-- Under `ResolutionIndependenceCR`: `HasRationalResolutionWeak ↔ d < Σ w_i`. -/
theorem hypersurface_hasRationalResolutionWeak_iff_assuming_CR :
    HasRationalResolutionWeak k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜 ↔ d < ∑ i, w i := by
  constructor
  · rintro ⟨X₁, π₁, h₁, -, hv⟩
    exact hypersurface_lt_of_vanishing_assuming_CR hCR k N w d f hf hf0 hd hN hw 𝒜 hx hx0 hQ
      X₁ π₁ h₁ hv
  · exact hypersurfaceHasRationalResolutionWeak k N w d f hf hf0 hd hN hw 𝒜 hx hx0 hQ

end Hypersurface

section CompleteIntersection

variable (hCR : ResolutionIndependenceCR.{u}) (k : Type u) [Field k] [PerfectField k] (N c : ℕ)
  (w : Fin N → ℕ) (d : Fin c → ℕ) (f : Fin c → MvPolynomial (Fin N) k)
  (hf : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (hd : ∀ j, 0 < d j)
  (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
  (hN : c + 2 ≤ N) (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
  (hI : I = Ideal.span (Set.range f)) [IsDomain (MvPolynomial (Fin N) k ⧸ I)]
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
  (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
  (hQ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜)

include hCR hf hd hreg hN hw hI hx hQ

/-- Under `ResolutionIndependenceCR`: if some resolution has `H^i(𝒪) = 0` for all `i > 0`, then
`Σ d_j < Σ w_i`. -/
theorem completeIntersection_lt_of_vanishing_assuming_CR
    (X₁ : Scheme.{u}) (π₁ : X₁ ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I)))
    (h₁ : IsResolution k π₁)
    (hv : ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X₁) i ⊤) :
    ∑ j, d j < ∑ i, w i := by
  obtain ⟨X', π, hs, hp, hb, -, hiff⟩ :=
    CompleteIntersection.completeIntersectionRationalO k N c w d f hf hd hreg hN hw I hI 𝒜 hx hQ
  exact hiff.1 fun i hi => (hCR k _ hQ.1 X₁ X' π₁ π h₁ ⟨hs, hp, hb⟩ i hi).1 (hv i hi)

/-- Under `ResolutionIndependenceCR`: `HasRationalResolutionWeak ↔ Σ d_j < Σ w_i`. -/
theorem completeIntersection_hasRationalResolutionWeak_iff_assuming_CR :
    HasRationalResolutionWeak k (MvPolynomial (Fin N) k ⧸ I) 𝒜 ↔ ∑ j, d j < ∑ i, w i := by
  constructor
  · rintro ⟨X₁, π₁, h₁, -, hv⟩
    exact completeIntersection_lt_of_vanishing_assuming_CR hCR k N c w d f hf hd hreg hN hw I hI 𝒜
      hx hQ X₁ π₁ h₁ hv
  · exact completeIntersectionHasRationalResolutionWeak k N c w d f hf hd hreg hN hw I hI 𝒜 hx hQ

end CompleteIntersection

end QHKernels.Rationality

end
