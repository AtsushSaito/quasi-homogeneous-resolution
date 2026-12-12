module

public import QHKernels.Foundations.Differentials.Exterior

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Functoriality

variable {X : Scheme.{u}}

lemma presheafExteriorPowerMap_id (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ) :
    presheafExteriorPowerMap (𝟙 M) n = 𝟙 _ := by
  ext U : 1
  exact (ModuleCat.exteriorPower.functor _ n).map_id (M.obj U)

lemma presheafExteriorPowerMap_comp {M N P : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    presheafExteriorPowerMap (f ≫ g) n =
      presheafExteriorPowerMap f n ≫ presheafExteriorPowerMap g n := by
  ext U : 1
  exact (ModuleCat.exteriorPower.functor _ n).map_comp (f.app' U) (g.app' U)

/-- `⋀ⁿ` of `𝒪_X`-modules is functorial for isomorphisms. -/
noncomputable def modulesExteriorPowerIso {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    modulesExteriorPower M n ≅ modulesExteriorPower N n :=
  (sheafifyFunctor X).mapIso
    { hom := presheafExteriorPowerMap (R := X.presheaf) e.hom.val n
      inv := presheafExteriorPowerMap (R := X.presheaf) e.inv.val n
      hom_inv_id := by
        rw [← presheafExteriorPowerMap_comp, ← presheafExteriorPowerMap_id]
        congr 1
        exact congrArg (fun φ ↦ φ.val) e.hom_inv_id
      inv_hom_id := by
        rw [← presheafExteriorPowerMap_comp, ← presheafExteriorPowerMap_id]
        congr 1
        exact congrArg (fun φ ↦ φ.val) e.inv_hom_id }

end Functoriality

section Spec

variable {R : CommRingCat.{u}} (N' : ModuleCat.{u} R) (n : ℕ)

/-- The canonical morphism `(⋀ⁿ_R N')^~ ⟶ ⋀ⁿ (N'^~)`. -/
noncomputable def tildeExteriorPowerToExteriorPowerTilde :
    tilde (N'.exteriorPower n) ⟶ modulesExteriorPower (tilde N') n :=
  tildeToSheafify (extTildePresheaf N' n) (extTildeMap N' n)

instance isIso_tildeExteriorPowerToExteriorPowerTilde :
    IsIso (tildeExteriorPowerToExteriorPowerTilde N' n) :=
  isIso_tildeToSheafify _ _ (fun f ↦ (extTilde_localization N' n f).1)
    (fun f ↦ (extTilde_localization N' n f).2)

variable {k A : CommRingCat.{u}} (π : Spec A ⟶ Spec k) (D : ℕ)

/-- `ω_{Spec A/k} ≅ (⋀^D Ω_{Γ(Spec A, ⊤)/k})^~`. -/
noncomputable def canonicalModuleSpecIso :
    canonicalModule π D ≅ tilde ((kaehlerTop π).exteriorPower D) :=
  modulesExteriorPowerIso (asIso (tildeToDifferentials π)).symm D ≪≫
    (asIso (tildeExteriorPowerToExteriorPowerTilde (kaehlerTop π) D)).symm

end Spec

end QHKernels.Omega
