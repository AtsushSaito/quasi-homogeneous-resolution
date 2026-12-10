module

/-
Witness/CechScheme.lean — non-vacuity witnesses for the statements of Spec/SchemeCoh.lean and for
`Spec.ProjCohVanishingIffAway` of Spec/ProjCoh.lean.
Instances: the projective line `ℙ¹ = Proj ℚ[x, y]` with the cover `D₊(x)`, `D₊(y)`; the affine
plane `Spec ℚ[x, y]` with `D(x)`; `ℚ[T]` with `(T, T - 1)` and its localisations.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CechSchemeLib

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec AlgebraicGeometry CategoryTheory TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Witness for `Spec.LocalizationCechExact`: `R = M = ℚ[T]`, `f = (T, T - 1)`, `N p s` the
localisation of `ℚ[T]` at the powers of `∏ₖ f (s k)`, the canonical face maps. -/
theorem localizationCechExact :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (ι : Type) (_ : Finite ι) (f : ι → R) (_ : Ideal.span (Set.range f) = ⊤)
      (N : ∀ p : ℕ, (Fin p → ι) → Type) (_ : ∀ p s, AddCommGroup (N p s))
      (_ : ∀ p s, Module R (N p s)) (ℓ : ∀ p s, M →ₗ[R] N p s)
      (_ : ∀ p s, IsLocalizedModule (Submonoid.powers (∏ k, f (s k))) (ℓ p s))
      (r : ∀ (p : ℕ) (j : Fin (p + 1)) (t : Fin (p + 1) → ι),
        N p (t ∘ j.succAbove) →ₗ[R] N (p + 1) t)
      (_ : ∀ p j t, r p j t ∘ₗ ℓ p (t ∘ j.succAbove) = ℓ (p + 1) t), True) :=
  ⟨⟨Polynomial ℚ, inferInstance, Polynomial ℚ, inferInstance, inferInstance, Fin 2, inferInstance,
    cechAGen, cechAGen_span, cechALoc, fun _ _ => inferInstance, fun _ _ => inferInstance,
    cechAMap, cechAMap_isLocalizedModule, cechAFace, cechAFace_comp, trivial⟩⟩

/-- Witness for `Spec.AffineVanishingOfSectionsExtend`: `O` on `ℙ¹_ℚ`, `U = D₊(x)`, `i = 1`. -/
theorem affineVanishingOfSectionsExtend :
    Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules) (_ : SectionsExtend M) (U : X.Opens)
      (_ : IsAffineOpen U) (i : ℕ) (_ : 0 < i), True) :=
  ⟨⟨cechP1, structureModule cechP1, SchemeCoh.sectionsExtend_structureModule cechP1, cechP1U 0,
    cechP1U_isAffineOpen 0, 1, Nat.one_pos, trivial⟩⟩

/-- Witness for `Spec.AffineVanishingStructure`: `ℙ¹_ℚ`, `U = D₊(x)`, `i = 1`. -/
theorem affineVanishingStructure :
    Nonempty (Σ' (X : Scheme.{0}) (U : X.Opens) (_ : IsAffineOpen U) (i : ℕ) (_ : 0 < i),
      True) :=
  ⟨⟨cechP1, cechP1U 0, cechP1U_isAffineOpen 0, 1, Nat.one_pos, trivial⟩⟩

/-- The affine plane `Spec ℚ[x, y]`. -/
noncomputable abbrev cechA2 : Scheme := Spec (CommRingCat.of (MvPolynomial (Fin 2) ℚ))

/-- The structure sheaf of an affine scheme is quasi-coherent (it is `tilde R`). -/
theorem cechA2_isQuasicoherent : (structureModule cechA2).IsQuasicoherent :=
  inferInstanceAs (tilde (R := CommRingCat.of (MvPolynomial (Fin 2) ℚ))
    (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))).IsQuasicoherent

/-- Witness for `Spec.AffineVanishing`: `O` on the affine plane `Spec ℚ[x, y]`, `U = D(x)`,
`i = 1`. -/
theorem affineVanishing :
    Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules) (_ : M.IsQuasicoherent) (U : X.Opens)
      (_ : IsAffineOpen U) (i : ℕ) (_ : 0 < i), True) :=
  ⟨⟨cechA2, structureModule cechA2, cechA2_isQuasicoherent,
    PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ),
    IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X 0),
    1, Nat.one_pos, trivial⟩⟩

/-- Witness for `Spec.CechVanishingIff`: `O` on `ℙ¹_ℚ`, the cover `D₊(x)`, `D₊(y)`, `n = 0`. -/
theorem cechVanishingIff :
    Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules) (ι : Type) (_ : Finite ι) (U : ι → X.Opens)
      (_ : (⨆ i, U i) = ⊤)
      (_ : ∀ (p : ℕ) (s : Fin (p + 1) → ι) (i : ℕ), 0 < i →
        CohomologyVanishesOn M i (⨅ k, U (s k))) (_ : ℕ), True) :=
  ⟨⟨cechP1, structureModule cechP1, Fin 2, inferInstance, cechP1U, cechP1U_iSup,
    fun p s i hi => SchemeCoh.affineVanishingStructure cechP1 _ (cechP1U_iInf_isAffineOpen p s)
      i hi, 0, trivial⟩⟩

/-- Witness for `Spec.CechVanishingIffStructure`: `ℙ¹_ℚ`, the cover `D₊(x)`, `D₊(y)`,
`n = 0`. -/
theorem cechVanishingIffStructure :
    Nonempty (Σ' (X : Scheme.{0}) (ι : Type) (_ : Finite ι) (U : ι → X.Opens)
      (_ : (⨆ i, U i) = ⊤)
      (_ : ∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ k, U (s k))) (_ : ℕ), True) :=
  ⟨⟨cechP1, Fin 2, inferInstance, cechP1U, cechP1U_iSup, cechP1U_iInf_isAffineOpen, 0,
    trivial⟩⟩

/-- Witness for `Spec.ProjCohVanishingIffAway`: `S = ℚ[x, y]` with the standard grading,
`f = (x, y)` of degrees `(1, 1)`, `n = 0`. -/
theorem projCohVanishingIffAway :
    Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type) (_ : SetLike τ S)
      (_ : AddSubgroupClass τ S) (𝒜 : ℕ → τ) (_ : GradedRing 𝒜) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (f : J → S) (m : J → ℕ) (_ : ∀ j, f j ∈ 𝒜 (m j)) (_ : ∀ j, 0 < m j)
      (_ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical)
      (_ : ℕ), True) :=
  ⟨⟨MvPolynomial (Fin 2) ℚ, inferInstance, Submodule ℚ (MvPolynomial (Fin 2) ℚ), inferInstance,
    inferInstance, cechP1Grading, MvPolynomial.gradedAlgebra, Fin 2, inferInstance, inferInstance,
    cechP1Gen, fun _ => 1, cechP1Gen_mem, fun _ => Nat.one_pos, cechP1_irrelevant_le, 0,
    trivial⟩⟩

end QHKernels.Witness

end
