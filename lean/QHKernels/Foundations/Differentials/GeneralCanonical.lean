module

public import QHKernels.Foundations.Differentials.General
public import QHKernels.Foundations.Differentials.Exterior

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Algebra

/-- Exterior powers of Kähler differentials commute with localisation at one element
(elementwise form, for `exteriorPowerSemilinearMap` of `CommRingCat.KaehlerDifferential.map`). -/
theorem kaehler_exteriorPower_localization {k S T : CommRingCat.{u}} {φ : k ⟶ S} {φ' : k ⟶ T}
    {ρ : S ⟶ T} (fac : 𝟙 k ≫ φ' = φ ≫ ρ) (s : S)
    (hloc : @IsLocalization.Away _ _ s T _ ρ.hom.toAlgebra) (n : ℕ) :
    (∀ x : (CommRingCat.KaehlerDifferential φ).exteriorPower n,
      exteriorPowerSemilinearMap ρ.hom (CommRingCat.KaehlerDifferential.map fac) n x = 0 →
        ∃ m : ℕ, s ^ m • x = 0) ∧
    (∀ y : (CommRingCat.KaehlerDifferential φ').exteriorPower n,
      ∃ (x : (CommRingCat.KaehlerDifferential φ).exteriorPower n) (m : ℕ),
        (ρ s) ^ m • y =
          exteriorPowerSemilinearMap ρ.hom (CommRingCat.KaehlerDifferential.map fac) n x) := by
  let := φ.hom.toAlgebra
  let := φ'.hom.toAlgebra
  let := ρ.hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  have hL : IsLocalizedModule (Submonoid.powers s) (_root_.KaehlerDifferential.map k k S T) :=
    haveI : IsLocalization (Submonoid.powers s) T := hloc
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := S) (T := T) (Submonoid.powers s)
  let Q := ⋀[T]^n Ω[T⁄k]
  let instQ : Module S Q := Module.compHom Q (algebraMap S T)
  have instT : IsScalarTower S T Q := .of_algebraMap_smul fun _ _ ↦ rfl
  let h : ⋀[S]^n Ω[S⁄k] →ₗ[S] Q :=
    { toFun := fun x ↦
        exteriorPowerSemilinearMap ρ.hom (CommRingCat.KaehlerDifferential.map fac) n x
      map_add' := fun x y ↦ map_add
        (exteriorPowerSemilinearMap ρ.hom (CommRingCat.KaehlerDifferential.map fac) n).hom x y
      map_smul' := fun r x ↦
        (exteriorPowerSemilinearMap ρ.hom (CommRingCat.KaehlerDifferential.map fac) n).hom.map_smul
          r x }
  have hLh : IsLocalizedModule (Submonoid.powers s) h :=
    @isLocalizedModule_exteriorPower_aux S T _ _ _ (Submonoid.powers s) hloc Ω[S⁄k] Ω[T⁄k] Q
      _ _ _ _ _ _ _ instQ _ instT (_root_.KaehlerDifferential.map k k S T) hL n
      (LinearEquiv.refl T Q) h (fun m ↦
        exteriorPowerSemilinearMap_mk ρ.hom (CommRingCat.KaehlerDifferential.map fac) n m)
  constructor
  · intro x hx
    obtain ⟨⟨_, m, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s) h).mp hx
    exact ⟨m, hc⟩
  · intro y
    obtain ⟨⟨x, ⟨_, m, rfl⟩⟩, hxy⟩ := IsLocalizedModule.surj (Submonoid.powers s) h y
    refine ⟨x, m, ?_⟩
    have h2 : (algebraMap S T (s ^ m)) • (show Q from y) = h x := hxy
    rw [map_pow] at h2
    exact h2

end Algebra

section Transfer

variable {X : Scheme.{u}}

/-- The elementwise localisation property of `P(U) → P(W)` at `f` is transported by a morphism
of presheaves of modules that is bijective on `U` and on `W`. -/
lemma localization_transfer {P P' : X.PresheafOfModules} (θ : P ⟶ P') {U W : X.Opens}
    (hW : W ≤ U) (hθU : Function.Bijective (θ.app (op U)).hom)
    (hθW : Function.Bijective (θ.app (op W)).hom) (f : Γ(X, U))
    (ha : ∀ m : P.obj (op U), P.presheaf.map (homOfLE hW).op m = 0 → ∃ n : ℕ, f ^ n • m = 0)
    (hb : ∀ p : P.obj (op W), ∃ (m : P.obj (op U)) (n : ℕ),
      (X.presheaf.map (homOfLE hW).op f) ^ n • p = P.presheaf.map (homOfLE hW).op m) :
    (∀ m : P'.obj (op U), P'.presheaf.map (homOfLE hW).op m = 0 → ∃ n : ℕ, f ^ n • m = 0) ∧
    (∀ p : P'.obj (op W), ∃ (m : P'.obj (op U)) (n : ℕ),
      (X.presheaf.map (homOfLE hW).op f) ^ n • p = P'.presheaf.map (homOfLE hW).op m) := by
  have nat : ∀ m : P.obj (op U), (θ.app (op W)).hom (P.presheaf.map (homOfLE hW).op m) =
      P'.presheaf.map (homOfLE hW).op ((θ.app (op U)).hom m) :=
    fun m ↦ PresheafOfModules.naturality_apply θ (homOfLE hW).op m
  constructor
  · intro m' hm'
    obtain ⟨m, rfl⟩ := hθU.2 m'
    have h0 : P.presheaf.map (homOfLE hW).op m = 0 :=
      hθW.1 ((nat m).trans (hm'.trans (map_zero _).symm))
    obtain ⟨n, hn⟩ := ha m h0
    exact ⟨n, ((θ.app (op U)).hom.map_smul (f ^ n) m).symm.trans
      ((congrArg (θ.app (op U)).hom hn).trans (map_zero _))⟩
  · intro p'
    obtain ⟨p, rfl⟩ := hθW.2 p'
    obtain ⟨m, n, hmn⟩ := hb p
    exact ⟨(θ.app (op U)).hom m, n, ((θ.app (op W)).hom.map_smul _ p).symm.trans
      ((congrArg (θ.app (op W)).hom hmn).trans (nat m))⟩

end Transfer

section Canonical

variable {X : Scheme.{u}} {k : CommRingCat.{u}} (π : X ⟶ Spec k) (D : ℕ)

/-- The morphism of presheaves `(U ↦ ⋀^D Ω_{Γ(X, U)/k}) ⟶ (U ↦ ⋀^D Γ(U, Ω_{X/k}))`. -/
noncomputable def extKaehlerToExtDifferentials :
    presheafExteriorPower (R := X.presheaf) (kaehlerPresheaf π) D ⟶
      presheafExteriorPower (R := X.presheaf) (differentials π).val D :=
  presheafExteriorPowerMap (R := X.presheaf) (toSheafify (kaehlerPresheaf π)) D

lemma bijective_extKaehlerToExtDifferentials_app {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Bijective ((extKaehlerToExtDifferentials π D).app (op V)).hom := by
  let η : PresheafOfModulesOfCommRing.obj (R := X.presheaf) (kaehlerPresheaf π) (op V) ⟶
      PresheafOfModulesOfCommRing.obj (R := X.presheaf) (differentials π).val (op V) :=
    (toSheafify (kaehlerPresheaf π)).app (op V)
  have h1 : IsIso η := (ConcreteCategory.isIso_iff_bijective η).mpr
    (bijective_toSheafifyApp_kaehler_of_isAffineOpen hV π)
  have h2 : IsIso (ModuleCat.exteriorPower.map η D) :=
    inferInstanceAs (IsIso ((ModuleCat.exteriorPower.functor _ D).map η))
  exact (ConcreteCategory.isIso_iff_bijective (ModuleCat.exteriorPower.map η D)).mp h2

/-- For a scheme `X` over `Spec k` and an affine open `U`, the canonical map
`⋀^D Ω_{Γ(X, U)/k} → Γ(U, ω_{X/k})` is bijective. -/
theorem bijective_canonical_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective ((extKaehlerToExtDifferentials π D ≫
      toSheafify (presheafExteriorPower (R := X.presheaf) (differentials π).val D)).app
        (op U)).hom := by
  have h1 := bijective_extKaehlerToExtDifferentials_app π D hU
  have h2 : Function.Bijective (toSheafifyApp
      (presheafExteriorPower (R := X.presheaf) (differentials π).val D) U) := by
    have E : ∀ f : Γ(X, U), _ := fun f ↦ localization_transfer
      (extKaehlerToExtDifferentials π D) (X.basicOpen_le f) h1
      (bijective_extKaehlerToExtDifferentials_app π D (hU.basicOpen f)) f
      (kaehler_exteriorPower_localization
        ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
        (hU.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl) D).1
      (kaehler_exteriorPower_localization
        ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
        (hU.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl) D).2
    exact bijective_toSheafifyApp_of_isAffineOpen hU _ (fun f ↦ (E f).1) (fun f ↦ (E f).2)
  exact h2.comp h1

end Canonical

end QHKernels.Omega
