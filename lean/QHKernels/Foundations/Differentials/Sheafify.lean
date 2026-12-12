module

public import QHKernels.Foundations.Differentials.Local

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Unit

variable {X : Scheme.{u}} (P : X.PresheafOfModules)

/-- The map `P(U) → Γ(P^sh, U)` on sections, as a map of abelian groups. -/
noncomputable def toSheafifyApp (U : X.Opens) :
    P.presheaf.obj (op U) ⟶ Γ((sheafifyFunctor X).obj P, U) :=
  (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app (op U)

lemma toSheafifyApp_eq (U : X.Opens) (p : P.obj (op U)) :
    toSheafifyApp P U p = ((toSheafify P).app (op U)).hom p := rfl

lemma toSheafifyApp_res {U V : X.Opens} (h : V ≤ U) (p : P.presheaf.obj (op U)) :
    toSheafifyApp P V (P.presheaf.map (homOfLE h).op p) =
      ((sheafifyFunctor X).obj P).presheaf.map (homOfLE h).op (toSheafifyApp P U p) :=
  congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) p)
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).naturality
      (homOfLE h).op)

lemma toSheafifyApp_locally_injective (U : X.Opens) (p : P.presheaf.obj (op U))
    (hp : toSheafifyApp P U p = 0) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧ P.presheaf.map (homOfLE h).op p = 0 := by
  have := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (X := op U) p 0
    (hp.trans (map_zero _).symm)
  obtain ⟨V, i, hi, hxV⟩ := this x hx
  exact ⟨V, i.le, hxV, hi.trans (map_zero _)⟩

lemma toSheafifyApp_locally_surjective (U : X.Opens) (t : Γ((sheafifyFunctor X).obj P, U))
    (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧ ∃ p : P.presheaf.obj (op V),
      toSheafifyApp P V p = ((sheafifyFunctor X).obj P).presheaf.map (homOfLE h).op t := by
  have := (TopCat.Presheaf.isLocallySurjective_iff
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)).mp inferInstance U t x hx
  obtain ⟨V, hV, ⟨p, hp⟩, hxV⟩ := this
  exact ⟨V, hV, hxV, p, hp⟩

lemma toSheafifyApp_smul (U : X.Opens) (c : Γ(X, U)) (p : P.obj (op U)) :
    toSheafifyApp P U (c • p) = c • toSheafifyApp P U p :=
  ((toSheafify P).app (op U)).hom.map_smul c p

lemma presheaf_map_map {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (p : P.presheaf.obj (op U)) :
    P.presheaf.map (homOfLE h').op (P.presheaf.map (homOfLE h).op p) =
      P.presheaf.map (homOfLE (h'.trans h)).op p := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end Unit

section Spec

variable {R : CommRingCat.{u}} (P : (Spec R).PresheafOfModules) {M : ModuleCat.{u} R}
  (g : M ⟶ (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (P.obj (op ⊤)))

/-- The image of `r : R` in `Γ(Spec R, U)`. -/
noncomputable def specScalar (U : (Spec R).Opens) (r : R) : Γ(Spec R, U) :=
  (Spec R).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso R).inv r)

/-- The morphism `M^~ ⟶ P^sh` induced, by the adjunction between `~` and `Γ` and by the
adjunction between sheafification and the forgetful functor, by a linear map `g : M → P(⊤)`. -/
noncomputable def tildeToSheafify : tilde M ⟶ (sheafifyFunctor (Spec R)).obj P :=
  (tilde.adjunction.homEquiv M ((sheafifyFunctor (Spec R)).obj P)).symm
    (g ≫ (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map ((toSheafify P).app (op ⊤)))

lemma tildeToSheafify_app (U : (Spec R).Opens) (m : M) :
    (tildeToSheafify P g).app U (toSections M U m) =
      toSheafifyApp P U (P.presheaf.map (homOfLE le_top).op (g m)) := by
  refine Eq.trans ?_ (toSheafifyApp_res P (le_top : U ≤ ⊤) (g m)).symm
  let N := (sheafifyFunctor (Spec R)).obj P
  let g' : M ⟶ moduleSpecΓFunctor.obj N :=
    g ≫ (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map ((toSheafify P).app (op ⊤))
  have h1 := congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) m) (tilde.toOpen_map_app g' U)
  have h2 := congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) (g' m))
    (Scheme.Modules.toOpen_fromTildeΓ_app N U)
  have h3 : tildeToSheafify P g = tilde.map g' ≫ N.fromTildeΓ :=
    Adjunction.homEquiv_counit tilde.adjunction M N g'
  rw [h3]
  exact (congrArg (fun y ↦ (ConcreteCategory.hom
    ((modulesSpecToSheaf.map N.fromTildeΓ).hom.app (op U))) y) h1).trans h2

lemma smul_eq_specScalar_smul (N : (Spec R).Modules) (U : (Spec R).Opens) (r : R) (n : ℕ)
    (s : Γ(N, U)) : r ^ n • s = specScalar U r ^ n • s := by
  rw [Scheme.Modules.smul_Spec_def, map_pow, map_pow]
  rfl

/-- If a presheaf of modules `P` on `Spec R` is, on every basic open `D(f)`, the localisation
at `f` of an `R`-module `M` (through `g : M → P(⊤)` and the restriction maps), then the
sheafification of `P` is `M^~`: the canonical morphism `M^~ ⟶ P^sh` is an isomorphism.  The
localisation property is stated elementwise. -/
theorem isIso_tildeToSheafify
    (ha : ∀ (f : R) (m : M), P.presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op (g m) = 0 →
      ∃ n : ℕ, f ^ n • m = 0)
    (hb : ∀ (f : R) (p : P.obj (op (D f))), ∃ (m : M) (n : ℕ),
      specScalar (D f) f ^ n • p = P.presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op (g m)) :
    IsIso (tildeToSheafify P g) := by
  refine isIso_of_tilde_hom _ ?_ ?_
  · intro m f h0 x hx
    rw [tildeToSheafify_app] at h0
    obtain ⟨V, hV, hxV, hp⟩ := toSheafifyApp_locally_injective P (D f) _ h0 x hx
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hhV : D h ≤ V⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxV V.2
    refine ⟨h, hxh, ha h m ?_⟩
    have e : P.presheaf.map (homOfLE (le_top : D h ≤ ⊤)).op (g m) =
        P.presheaf.map (homOfLE hhV).op (P.presheaf.map (homOfLE hV).op
          (P.presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op (g m))) :=
      ((congrArg (P.presheaf.map (homOfLE hhV).op) (presheaf_map_map P le_top hV (g m))).trans
        (presheaf_map_map P le_top hhV (g m))).symm
    exact e.trans ((congrArg (P.presheaf.map (homOfLE hhV).op) hp).trans (map_zero _))
  · intro V t x hx
    obtain ⟨W, hW, hxW, p, hp⟩ := toSheafifyApp_locally_surjective P V t x hx
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hhW : D h ≤ W⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxW W.2
    obtain ⟨m, n, hmn⟩ := hb h (P.presheaf.map (homOfLE hhW).op p)
    refine ⟨h, hhW.trans hW, hxh, m, n, ?_⟩
    let N := (sheafifyFunctor (Spec R)).obj P
    have e1 : N.presheaf.map (homOfLE (hhW.trans hW)).op t =
        toSheafifyApp P (D h) (P.presheaf.map (homOfLE hhW).op p) :=
      ((presheaf_map_map N.val hW hhW t).symm.trans
        (congrArg (N.presheaf.map (homOfLE hhW).op) hp.symm)).trans
        (toSheafifyApp_res P hhW p).symm
    refine (smul_eq_specScalar_smul N (D h) h n _).trans ?_
    refine (congrArg (fun y ↦ specScalar (D h) h ^ n • y) e1).trans ?_
    refine (toSheafifyApp_smul P (D h) _ _).symm.trans ?_
    refine (congrArg (toSheafifyApp P (D h)) hmn).trans ?_
    exact (tildeToSheafify_app P g (D h) m).symm

/-- If moreover `g : M → P(⊤)` is bijective, then `P(⊤) → Γ(P^sh, ⊤)` is bijective: the global
sections of the sheafification are those of the presheaf. -/
theorem bijective_toSheafifyApp_top (hg : Function.Bijective g)
    [IsIso (tildeToSheafify P g)] : Function.Bijective (toSheafifyApp P ⊤) := by
  have key : (fun m : M ↦ toSheafifyApp P ⊤ (g m)) =
      fun m ↦ (tildeToSheafify P g).app ⊤ (toSections M ⊤ m) := by
    funext m
    refine Eq.trans ?_ (tildeToSheafify_app P g ⊤ m).symm
    exact congrArg (toSheafifyApp P ⊤)
      (congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) (g m)) (P.presheaf.map_id (op ⊤))).symm
  have h1 : Function.Bijective (toSections M (⊤ : (Spec R).Opens)) :=
    (ConcreteCategory.isIso_iff_bijective (tilde.toOpen M ⊤)).mp inferInstance
  have h2 : Function.Bijective ((tildeToSheafify P g).app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h3 : Function.Bijective (fun m : M ↦ toSheafifyApp P ⊤ (g m)) := by
    rw [key]
    exact h2.comp h1
  exact (Function.Bijective.of_comp_iff (toSheafifyApp P ⊤) hg).mp h3

end Spec

end QHKernels.Omega
