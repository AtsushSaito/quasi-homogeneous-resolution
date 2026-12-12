module

public import QHKernels.Foundations.Differentials.Canonical
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Affine

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The structure morphism `Spec A ⟶ Spec k` of a `k`-algebra `A`. -/
noncomputable abbrev specStructure : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

lemma structureMap_top :
    (structureMap (specStructure k A)).app (op ⊤) =
      CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
  have h1 : (Spec (CommRingCat.of A)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op = 𝟙 _ :=
    (Spec (CommRingCat.of A)).presheaf.map_id _
  change (Scheme.ΓSpecIso _).inv ≫ _ ≫ _ = _
  rw [h1, Category.comp_id]
  exact (Scheme.ΓSpecIso_inv_naturality _).symm

/-- `Ω_{A/k} ≅ Ω_{Γ(Spec A, ⊤)/k}` as `A`-modules. -/
theorem nonempty_kaehlerTop_iso :
    Nonempty (ModuleCat.of A Ω[A⁄k] ≅ kaehlerTop (specStructure k A)) := by
  let T : Type u := Γ(Spec (CommRingCat.of A), ⊤)
  let φT : CommRingCat.of k ⟶ CommRingCat.of T := (structureMap (specStructure k A)).app (op ⊤)
  let i1 : Algebra k T := φT.hom.toAlgebra
  let i2 : Algebra A T := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toAlgebra
  have i3 : IsScalarTower k A T :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (structureMap_top k A))
  have i4 : IsLocalization (Submonoid.powers (1 : A)) T :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp
        inferInstance)
  let L : Ω[A⁄k] →ₗ[A] Ω[T⁄k] := KaehlerDifferential.map k k A T
  have hL : IsLocalizedModule (Submonoid.powers (1 : A)) L :=
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := A) (T := T)
      (Submonoid.powers (1 : A))
  have hbij : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (1 : A)) L).mp hx
      simpa using hc
    · intro y
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalizedModule.surj (Submonoid.powers (1 : A)) L y
      exact ⟨x, by simpa using hxy.symm⟩
  let L' : ModuleCat.of A Ω[A⁄k] ⟶ kaehlerTop (specStructure k A) :=
    ModuleCat.ofHom (Y := kaehlerTop (specStructure k A))
      { toFun := fun x ↦ L x
        map_add' := L.map_add
        map_smul' := L.map_smul }
  have : IsIso L' := (ConcreteCategory.isIso_iff_bijective L').mpr hbij
  exact ⟨asIso L'⟩

/-- `Ω_{Spec A/k} ≅ (Ω_{A/k})^~`. -/
theorem nonempty_differentials_iso_tilde :
    Nonempty (differentials (specStructure k A) ≅ tilde (ModuleCat.of A Ω[A⁄k])) := by
  obtain ⟨e⟩ := nonempty_kaehlerTop_iso k A
  exact ⟨(asIso (tildeToDifferentials (specStructure k A))).symm ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso e.symm⟩

/-- `ω_{Spec A/k} ≅ (⋀^D Ω_{A/k})^~`, for every `k`-algebra `A` and every `D`. -/
theorem nonempty_canonicalModule_iso_tilde (D : ℕ) :
    Nonempty (canonicalModule (specStructure k A) D ≅
      tilde (ModuleCat.of A (⋀[A]^D Ω[A⁄k]))) := by
  obtain ⟨e⟩ := nonempty_kaehlerTop_iso k A
  exact ⟨canonicalModuleSpecIso (specStructure k A) D ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      ((ModuleCat.exteriorPower.functor A D).mapIso e.symm)⟩

/-- `Γ(Spec A, ω_{Spec A/k}) ≅ ⋀^D Ω_{A/k}` as `A`-modules. -/
theorem nonempty_canonicalModule_sections_iso (D : ℕ) :
    Nonempty (moduleSpecΓFunctor.obj (canonicalModule (specStructure k A) D) ≅
      ModuleCat.of A (⋀[A]^D Ω[A⁄k])) := by
  obtain ⟨e⟩ := nonempty_canonicalModule_iso_tilde k A D
  exact ⟨moduleSpecΓFunctor.mapIso e ≪≫ (tilde.toTildeΓNatIso.app _).symm⟩

/-- If `Ω_{A/k}` is free of rank `D`, then `ω_{Spec A/k} ≅ 𝒪_{Spec A}`. -/
theorem nonempty_canonicalModule_iso_unit_of_basis {D : ℕ} (b : Module.Basis (Fin D) A Ω[A⁄k]) :
    Nonempty (canonicalModule (specStructure k A) D ≅
      SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf) := by
  obtain ⟨e⟩ := nonempty_canonicalModule_iso_tilde k A D
  have hcard : Nat.card (Set.powersetCard (Fin D) D) = 1 := by
    rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_self]
  obtain ⟨hs, ⟨j⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  let _ : Unique (Set.powersetCard (Fin D) D) := { default := j, uniq := fun _ ↦ hs.elim _ _ }
  let e2 : (⋀[A]^D Ω[A⁄k]) ≃ₗ[A] A :=
    (b.exteriorPower D).equiv (Module.Basis.singleton (Set.powersetCard (Fin D) D) A)
      (Equiv.refl _)
  exact ⟨e ≪≫ (tilde.functor (CommRingCat.of A)).mapIso e2.toModuleIso ≪≫ tildeSelf⟩

/-- For affine space `𝔸ⁿ_k = Spec k[x₁, …, xₙ]`, `ω ≅ 𝒪`. -/
theorem nonempty_canonicalModule_affineSpace_iso_unit (n : ℕ) :
    Nonempty (canonicalModule (specStructure k (MvPolynomial (Fin n) k)) n ≅
      SheafOfModules.unit (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).ringCatSheaf) :=
  nonempty_canonicalModule_iso_unit_of_basis k _ (KaehlerDifferential.mvPolynomialBasis k (Fin n))

/-- If `A ≠ 0` is standard smooth of relative dimension `D` over `k`, then
`ω_{Spec A/k} ≅ 𝒪_{Spec A}`. -/
theorem nonempty_canonicalModule_iso_unit_of_isStandardSmooth (D : ℕ) [Nontrivial A]
    [Algebra.IsStandardSmoothOfRelativeDimension D k A] :
    Nonempty (canonicalModule (specStructure k A) D ≅
      SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf) := by
  have hr : Module.rank A Ω[A⁄k] = D :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential D
  have : Algebra.IsStandardSmooth k A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth D
  have : Module.Finite A Ω[A⁄k] := Module.finite_of_rank_eq_nat hr
  exact nonempty_canonicalModule_iso_unit_of_basis k A
    (Module.finBasisOfFinrankEq A Ω[A⁄k] (Module.finrank_eq_of_rank_eq hr))

end Affine

end QHKernels.Omega
