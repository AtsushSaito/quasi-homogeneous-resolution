module

public import QHKernels.Foundations.Differentials.Kaehler
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct

universe u

section Algebra

/-- Exterior powers commute with localisation: if `g : M → N` is a localisation of modules at
`S ⊆ A` and `B` is the localisation of `A` at `S`, then a map `h : ⋀ⁿ_A M → Q ≃ ⋀ⁿ_B N` given on
generators by `m₁ ∧ … ∧ mₙ ↦ g m₁ ∧ … ∧ g mₙ` is a localisation at `S`. -/
theorem isLocalizedModule_exteriorPower_aux {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] {M N Q : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [AddCommGroup Q]
    [Module A Q] [Module B Q] [IsScalarTower A B Q] (g : M →ₗ[A] N) [IsLocalizedModule S g]
    (n : ℕ) (c : ⋀[B]^n N ≃ₗ[B] Q) (h : ⋀[A]^n M →ₗ[A] Q)
    (hh : ∀ m : Fin n → M, h (exteriorPower.ιMulti A n m) =
      c (exteriorPower.ιMulti B n (fun i ↦ g (m i)))) :
    IsLocalizedModule S h := by
  have hbc : IsBaseChange B g := IsLocalizedModule.isBaseChange S B g
  let e1 : B ⊗[A] M ≃ₗ[B] N := hbc.equiv
  let e2 : ⋀[B]^n (B ⊗[A] M) ≃ₗ[B] ⋀[B]^n N :=
    LinearEquiv.ofLinearMap (exteriorPower.map n e1.toLinearMap)
      (exteriorPower.map n e1.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])
  let e : B ⊗[A] (⋀[A]^n M) ≃ₗ[B] Q := (exteriorPower.baseChangeEquiv A M B n).trans (e2.trans c)
  refine (isLocalizedModule_iff_isBaseChange S B h).mpr (IsBaseChange.of_equiv e ?_)
  have key : (e.toLinearMap.restrictScalars A) ∘ₗ (TensorProduct.mk A B (⋀[A]^n M) 1) = h := by
    apply exteriorPower.linearMap_ext
    ext m
    simp [e, e2, e1, hh, exteriorPower.map_apply_ιMulti, IsBaseChange.equiv_tmul, Function.comp_def]
  intro x
  exact congrArg (fun ψ ↦ ψ x) key

end Algebra

section Spec

variable {R : CommRingCat.{u}} (N' : ModuleCat.{u} R) (n : ℕ)

/-- The sections `Γ(M, U)` of a module on a scheme, as a module over the commutative ring
`Γ(X, U)`. -/
abbrev sectionsModule {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) : ModuleCat.{u} Γ(X, U) :=
  PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)

/-- The presheaf `U ↦ ⋀ⁿ_{Γ(Spec R, U)} Γ(N'^~, U)` on `Spec R`. -/
noncomputable def extTildePresheaf : (Spec R).PresheafOfModules :=
  presheafExteriorPower (R := (Spec R).presheaf) (tilde N').val n

/-- The map `⋀ⁿ_R N' → ⋀ⁿ_{Γ(Spec R, ⊤)} Γ(N'^~, ⊤)` induced by `N' → Γ(N'^~, ⊤)`. -/
noncomputable def extTildeMap : N'.exteriorPower n ⟶
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      ((extTildePresheaf N' n).obj (op ⊤)) :=
  exteriorPowerSemilinearMap (Scheme.ΓSpecIso R).inv.hom (tilde.toOpen N' ⊤) n

lemma extTildePresheaf_map_mk {U V : (Spec R).Opens} (h : V ≤ U)
    (y : Fin n → Γ(tilde N', U)) :
    (extTildePresheaf N' n).presheaf.map (homOfLE h).op
      (ModuleCat.exteriorPower.mk (M := sectionsModule (tilde N') U) y) =
      ModuleCat.exteriorPower.mk (M := sectionsModule (tilde N') V)
        (fun i ↦ (tilde N').presheaf.map (homOfLE h).op (y i)) :=
  exteriorPowerSemilinearMap_mk ((Spec R).presheaf.map (homOfLE h).op).hom
    (PresheafOfModulesOfCommRing.map (R := (Spec R).presheaf) (tilde N').val (homOfLE h).op) n y

lemma extTildeMap_mk (m : Fin n → N') :
    extTildeMap N' n (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (M := sectionsModule (tilde N') ⊤)
        (fun i ↦ toSections N' ⊤ (m i)) :=
  exteriorPowerSemilinearMap_mk _ _ n m

/-- On `D(f)` the presheaf `U ↦ ⋀ⁿ Γ(N'^~, U)` is the localisation of `⋀ⁿ_R N'` at `f`
(elementwise form, as needed by `isIso_tildeToSheafify`). -/
theorem extTilde_localization (f : R) :
    (∀ m : N'.exteriorPower n,
      (extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op
        (extTildeMap N' n m) = 0 → ∃ k : ℕ, f ^ k • m = 0) ∧
    (∀ p : (extTildePresheaf N' n).obj (op (D f)), ∃ (m : N'.exteriorPower n) (k : ℕ),
      specScalar (D f) f ^ k • p =
        (extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op
          (extTildeMap N' n m)) := by
  let B := Γ(Spec R, D f)
  let Q := ⋀[B]^n Γ(tilde N', D f)
  let instQ : Module R Q := Module.compHom Q (algebraMap R B)
  have instT : IsScalarTower R B Q := .of_algebraMap_smul fun _ _ ↦ rfl
  let h : ⋀[R]^n N' →ₗ[R] Q :=
    { toFun := fun x ↦ (extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op
        (extTildeMap N' n x)
      map_add' := fun x y ↦
        (congrArg ((extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op)
          (map_add (extTildeMap N' n).hom x y)).trans (map_add _ _ _)
      map_smul' := fun r x ↦
        (congrArg ((extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op)
          ((extTildeMap N' n).hom.map_smul r x)).trans
          ((extTildePresheaf N' n).map_smul _ _ _) }
  have : IsLocalizedModule (Submonoid.powers f) (toSections N' (D f)) :=
    inferInstanceAs (IsLocalizedModule.Away f (tilde.toOpen N' (PrimeSpectrum.basicOpen f)).hom)
  have hL : IsLocalizedModule (Submonoid.powers f) h :=
    @isLocalizedModule_exteriorPower_aux R B _ _ _ (Submonoid.powers f) _ N' Γ(tilde N', D f) Q
      _ _ _ _ _ _ _ instQ _ instT (toSections N' (D f)) _ n
      (LinearEquiv.refl B Q) h (fun m ↦
        (congrArg ((extTildePresheaf N' n).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op)
          (extTildeMap_mk N' n m)).trans ((extTildePresheaf_map_mk N' n le_top _).trans rfl))
  constructor
  · intro m hm
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) h).mp hm
    exact ⟨k, hc⟩
  · intro p
    obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hmp⟩ := IsLocalizedModule.surj (Submonoid.powers f) h p
    refine ⟨m, k, ?_⟩
    have h2 : (algebraMap R B (f ^ k)) • (show Q from p) = h m := hmp
    rw [map_pow] at h2
    exact h2

end Spec

end QHKernels.Omega
