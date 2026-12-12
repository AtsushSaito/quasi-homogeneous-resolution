module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Constructions behind `Spec/Omega.lean`: exterior powers of presheaves of modules, `Ω_{X/k}`, `ω_{X/k}`

STATUS: drafted by AI, unreviewed (moved from the proof file `QHKernels/Omega/Defs.lean`, now
`QHKernels/Foundations/Differentials/Defs.lean`, so that the statement layer no longer imports a
proof file).  Declarations and namespaces are unchanged.

These are CONSTRUCTIONS: a presheaf of modules needs proofs that its restriction maps are
functorial, so some fields below are proved by tactics.  A reviewer of `Spec/Omega.lean` must
review this file too.  Everything is defined from Mathlib: sheafification of presheaves of
modules, `ModuleCat.exteriorPower`, `relativeDifferentials'`.
-/

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite

universe u v₁ u₁

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

/-- An alternating map over `B`, seen as an alternating map over `A` between the modules with
scalars restricted along `φ : A →+* B`. -/
def restrictScalarsAlternating {N P : ModuleCat.{u} B} {n : ℕ} (g : N.AlternatingMap P n) :
    ((ModuleCat.restrictScalars φ).obj N).AlternatingMap ((ModuleCat.restrictScalars φ).obj P) n :=
  { toFun := fun x ↦ g x
    map_update_add' := fun m i x y ↦ g.map_update_add m i x y
    map_update_smul' := fun m i c x ↦ g.map_update_smul m i (φ c) x
    map_eq_zero_of_eq' := fun v _ _ h hij ↦ g.map_eq_zero_of_eq v h hij }

/-- The semilinear functoriality of exterior powers: an `A`-linear map `M → N|_A`, for a
`B`-module `N` and `φ : A →+* B`, induces an `A`-linear map `⋀ⁿ_A M → (⋀ⁿ_B N)|_A`,
`m₁ ∧ … ∧ mₙ ↦ g m₁ ∧ … ∧ g mₙ`. -/
noncomputable def exteriorPowerSemilinearMap {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (g : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ) :
    M.exteriorPower n ⟶ (ModuleCat.restrictScalars φ).obj (N.exteriorPower n) :=
  ModuleCat.exteriorPower.desc
    ((restrictScalarsAlternating φ (ModuleCat.exteriorPower.mk (M := N) (n := n))).compLinearMap
      g.hom)

end Algebra

section Presheaf

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The `n`-th exterior power of a presheaf of modules over a presheaf of commutative rings:
`U ↦ ⋀ⁿ_{R(U)} M(U)`, with the restriction maps `m₁ ∧ … ∧ mₙ ↦ m₁|_V ∧ … ∧ mₙ|_V`.
This is a presheaf; no sheafification here. -/
noncomputable def presheafExteriorPower (M : PresheafOfModulesOfCommRing.{u} R) (n : ℕ) :
    PresheafOfModulesOfCommRing.{u} R :=
  PresheafOfModulesOfCommRing.mk (fun X ↦ (M.obj X).exteriorPower n)
    (fun f ↦ exteriorPowerSemilinearMap (R.map f).hom (M.map f) n)
    (fun X ↦ by
      -- `exteriorPowerSemilinearMap` on pure wedges (the proof files state this as the simp
      -- lemma `exteriorPowerSemilinearMap_mk`; a spec file has no theorems)
      have key : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) {M : ModuleCat.{u} A}
          {N : ModuleCat.{u} B} (g : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ)
          (x : Fin n → M), exteriorPowerSemilinearMap φ g n (ModuleCat.exteriorPower.mk x) =
            ModuleCat.exteriorPower.mk (M := N) (fun i ↦ g (x i)) :=
        fun {_ _} _ _ _ {_ _} _ _ x ↦ (ModuleCat.exteriorPower.desc_mk _ x).trans rfl
      ext x
      refine (key _ _ n x).trans ?_
      have h : (fun i ↦ (M.map (𝟙 X)) (x i)) = x := by
        funext i
        exact (congrArg (fun φ ↦ (ConcreteCategory.hom φ) (x i)) (PresheafOfModules.map_id M X)).trans
          rfl
      rw [h]
      rfl)
    (fun f g ↦ by
      -- `exteriorPowerSemilinearMap` on pure wedges (the proof files state this as the simp
      -- lemma `exteriorPowerSemilinearMap_mk`; a spec file has no theorems)
      have key : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) {M : ModuleCat.{u} A}
          {N : ModuleCat.{u} B} (g : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ)
          (x : Fin n → M), exteriorPowerSemilinearMap φ g n (ModuleCat.exteriorPower.mk x) =
            ModuleCat.exteriorPower.mk (M := N) (fun i ↦ g (x i)) :=
        fun {_ _} _ _ _ {_ _} _ _ x ↦ (ModuleCat.exteriorPower.desc_mk _ x).trans rfl
      ext x
      refine (key _ _ n x).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun y ↦ (exteriorPowerSemilinearMap (R.map g).hom (M.map g) n) y)
        (key (R.map f).hom (M.map f) n x)).symm
      refine Eq.trans ?_ (key (R.map g).hom (M.map g) n _).symm
      congr 1
      funext i
      exact PresheafOfModules.map_comp_apply M f g (x i))

/-- Functoriality of `presheafExteriorPower` in the presheaf of modules. -/
noncomputable def presheafExteriorPowerMap {M N : PresheafOfModulesOfCommRing.{u} R} (f : M ⟶ N)
    (n : ℕ) : presheafExteriorPower M n ⟶ presheafExteriorPower N n :=
  PresheafOfModulesOfCommRing.homMk (M₁ := presheafExteriorPower M n)
    (M₂ := presheafExteriorPower N n) (fun X ↦ ModuleCat.exteriorPower.map (f.app' X) n)
    (fun {X Y} g ↦ by
      -- `exteriorPowerSemilinearMap` on pure wedges (the proof files state this as the simp
      -- lemma `exteriorPowerSemilinearMap_mk`; a spec file has no theorems)
      have key : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) {M : ModuleCat.{u} A}
          {N : ModuleCat.{u} B} (g : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ)
          (x : Fin n → M), exteriorPowerSemilinearMap φ g n (ModuleCat.exteriorPower.mk x) =
            ModuleCat.exteriorPower.mk (M := N) (fun i ↦ g (x i)) :=
        fun {_ _} _ _ _ {_ _} _ _ x ↦ (ModuleCat.exteriorPower.desc_mk _ x).trans rfl
      apply ModuleCat.exteriorPower.hom_ext (M := M.obj X)
      ext x
      refine (congrArg (fun y ↦ (ModuleCat.exteriorPower.map (f.app' Y) n) y)
        (key (R.map g).hom (M.map g) n x)).trans ?_
      refine (ModuleCat.exteriorPower.map_mk (f.app' Y) _).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun y ↦ (exteriorPowerSemilinearMap (R.map g).hom (N.map g) n) y)
        (ModuleCat.exteriorPower.map_mk (f.app' X) x)).symm
      refine Eq.trans ?_ (key (R.map g).hom (N.map g) n _).symm
      congr 1
      funext i
      exact PresheafOfModules.naturality_apply f g (x i))

end Presheaf

section Scheme

variable {X : Scheme.{u}}

/-- Sheafification of presheaves of `𝒪_X`-modules (Mathlib's
`PresheafOfModules.sheafification`, for the identity of the structure sheaf). -/
noncomputable def sheafifyFunctor (X : Scheme.{u}) : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

/-- The canonical map from a presheaf of modules to its sheafification (the unit of the
adjunction `PresheafOfModules.sheafificationAdjunction`). -/
noncomputable def toSheafify (P : X.PresheafOfModules) :
    P ⟶ (Scheme.Modules.toPresheafOfModules X).obj ((sheafifyFunctor X).obj P) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

/-- For a scheme `X` over `Spec k`, the morphism of presheaves of commutative rings on `X` from
the constant presheaf `k` to `𝒪_X`: on `U` it is `k ≅ Γ(Spec k, ⊤) → Γ(X, ⊤) → Γ(X, U)`. -/
noncomputable def structureMap {k : CommRingCat.{u}} (f : X ⟶ Spec k) :
    (Functor.const _).obj k ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso k).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    rfl

/-- The presheaf of relative Kähler differentials `U ↦ Ω_{Γ(X, U)/k}` (Mathlib's
`relativeDifferentials'`).  This is a presheaf, in general not a sheaf. -/
noncomputable def kaehlerPresheaf {k : CommRingCat.{u}} (f : X ⟶ Spec k) : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (structureMap f)

/-- `Ω_{X/k}`: the sheaf of relative differentials of a scheme `X` over `Spec k`, the
sheafification of `U ↦ Ω_{Γ(X, U)/k}`. -/
noncomputable def differentials {k : CommRingCat.{u}} (f : X ⟶ Spec k) : X.Modules :=
  (sheafifyFunctor X).obj (kaehlerPresheaf f)

/-- `⋀ⁿ M` for an `𝒪_X`-module `M`: the sheafification of `U ↦ ⋀ⁿ_{Γ(X, U)} Γ(M, U)`. -/
noncomputable def modulesExteriorPower (M : X.Modules) (n : ℕ) : X.Modules :=
  (sheafifyFunctor X).obj (presheafExteriorPower (R := X.presheaf) M.val n)

/-- `ω_{X/k}` for the relative dimension `D`: `⋀^D Ω_{X/k}`.  It is the canonical module when
`f` is smooth of relative dimension `D`; the definition makes sense for every `f` and `D`. -/
noncomputable def canonicalModule {k : CommRingCat.{u}} (f : X ⟶ Spec k) (D : ℕ) : X.Modules :=
  modulesExteriorPower (differentials f) D

end Scheme

end QHKernels.Omega
