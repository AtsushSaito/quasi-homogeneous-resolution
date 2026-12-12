module

public import QHKernels.Foundations.Differentials.Kaehler

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Adjunction

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : (Spec R).Modules}

/-- The morphism `M^~ ⟶ N` adjoint to `g : M → Γ(N, ⊤)`, on sections coming from `M`. -/
lemma tildeAdjunction_app (g : M ⟶ moduleSpecΓFunctor.obj N) (U : (Spec R).Opens) (m : M) :
    ((tilde.adjunction.homEquiv M N).symm g).app U (toSections M U m) =
      N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (g m) := by
  have h1 := congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) m) (tilde.toOpen_map_app g U)
  have h2 := congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) (g m))
    (Scheme.Modules.toOpen_fromTildeΓ_app N U)
  have h3 : (tilde.adjunction.homEquiv M N).symm g = tilde.map g ≫ N.fromTildeΓ :=
    Adjunction.homEquiv_counit tilde.adjunction M N g
  rw [h3]
  exact (congrArg (fun y ↦ (ConcreteCategory.hom
    ((modulesSpecToSheaf.map N.fromTildeΓ).hom.app (op U))) y) h1).trans h2

end Adjunction

section AffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

include hU in
lemma fromSpec_image_le (V : (Spec Γ(X, U)).Opens) : hU.fromSpec ''ᵁ V ≤ U :=
  (hU.fromSpec.image_le_opensRange V).trans_eq hU.opensRange_fromSpec

lemma appIso_fromSpec (V : (Spec Γ(X, U)).Opens) :
    X.presheaf.map (homOfLE (fromSpec_image_le hU V)).op ≫ (hU.fromSpec.appIso V).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map (homOfLE le_top).op := by
  rw [Scheme.Hom.appIso_hom, ← Category.assoc, hU.fromSpec.naturality, hU.fromSpec_app_self]
  simp only [Category.assoc, ← Functor.map_comp]
  rfl

/-- The action of `r ∈ Γ(X, U)` on the sections over `V ⊆ Spec Γ(X, U)` of the restriction of
an `𝒪_X`-module `Q` to `Spec Γ(X, U) ≅ U` is the action of `r|_{j(V)}`. -/
lemma smul_restrict_fromSpec (Q : X.Modules) (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U))
    (x : Γ(Q.restrict hU.fromSpec, V)) :
    r • x = (X.presheaf.map (homOfLE (fromSpec_image_le hU V)).op r) •
      (show Γ(Q, hU.fromSpec ''ᵁ V) from x) := by
  have h := congrArg (fun ψ ↦ (hU.fromSpec.appIso V).inv ((ConcreteCategory.hom ψ) r))
    (appIso_fromSpec hU V)
  simp only [CommRingCat.comp_apply, Iso.hom_inv_id_apply] at h
  rw [h]
  rfl

lemma smul_pow_restrict_fromSpec (Q : X.Modules) (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (n : ℕ)
    (x : Γ(Q.restrict hU.fromSpec, V)) :
    r ^ n • x = (X.presheaf.map (homOfLE (fromSpec_image_le hU V)).op r) ^ n •
      (show Γ(Q, hU.fromSpec ''ᵁ V) from x) := by
  rw [smul_restrict_fromSpec, map_pow]

lemma bijective_presheaf_map_of_eq (Q : X.Modules) {W W' : X.Opens} (e : W = W') :
    Function.Bijective (Q.presheaf.map (homOfLE e.le).op) := by
  subst e
  have h : Q.presheaf.map (homOfLE (le_refl W)).op = 𝟙 _ := Q.presheaf.map_id _
  rw [h]
  exact Function.bijective_id

include hU in
/-- Sections of the sheafification over an affine open.  Let `P` be a presheaf of modules on a
scheme `X` and `U` an affine open such that for every `f ∈ Γ(X, U)` the restriction
`P(U) → P(D(f))` is a localisation at `f` (elementwise form).  Then `P(U) → Γ(P^sh, U)` is
bijective. -/
theorem bijective_toSheafifyApp_of_isAffineOpen (P : X.PresheafOfModules)
    (ha : ∀ (f : Γ(X, U)) (m : P.obj (op U)),
      P.presheaf.map (homOfLE (X.basicOpen_le f)).op m = 0 → ∃ n : ℕ, f ^ n • m = 0)
    (hb : ∀ (f : Γ(X, U)) (p : P.obj (op (X.basicOpen f))), ∃ (m : P.obj (op U)) (n : ℕ),
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • p =
        P.presheaf.map (homOfLE (X.basicOpen_le f)).op m) :
    Function.Bijective (toSheafifyApp P U) := by
  have ha' : ∀ (f : Γ(X, U)) (W : X.Opens) (_ : W = X.basicOpen f) (hW : W ≤ U)
      (m : P.obj (op U)), P.presheaf.map (homOfLE hW).op m = 0 → ∃ n : ℕ, f ^ n • m = 0 := by
    rintro f _ rfl hW m h
    exact ha f m h
  have hb' : ∀ (f : Γ(X, U)) (W : X.Opens) (_ : W = X.basicOpen f) (hW : W ≤ U)
      (p : P.obj (op W)), ∃ (m : P.obj (op U)) (n : ℕ),
        (X.presheaf.map (homOfLE hW).op f) ^ n • p = P.presheaf.map (homOfLE hW).op m := by
    rintro f _ rfl hW p
    exact hb f p
  let j := hU.fromSpec
  let Q := (sheafifyFunctor X).obj P
  let N : (Spec Γ(X, U)).Modules := Q.restrict j
  let M : ModuleCat.{u} Γ(X, U) := PresheafOfModulesOfCommRing.obj (R := X.presheaf) P (op U)
  let g : M ⟶ moduleSpecΓFunctor.obj N := ModuleCat.ofHom (Y := moduleSpecΓFunctor.obj N)
    { toFun := fun m ↦ Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op (toSheafifyApp P U m)
      map_add' := fun x y ↦
        (congrArg (Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op)
          (map_add (toSheafifyApp P U).hom x y)).trans (map_add _ _ _)
      map_smul' := fun r m ↦ by
        refine Eq.trans ?_ (smul_restrict_fromSpec hU Q ⊤ r _).symm
        refine (congrArg (Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op)
          (toSheafifyApp_smul P U r m)).trans ?_
        exact Q.map_smul (homOfLE (fromSpec_image_le hU ⊤)) r _ }
  let φ : tilde M ⟶ N := (tilde.adjunction.homEquiv M N).symm g
  have key : ∀ (V : (Spec Γ(X, U)).Opens) (m : M), φ.app V (toSections M V m) =
      toSheafifyApp P (j ''ᵁ V) (P.presheaf.map (homOfLE (fromSpec_image_le hU V)).op m) := by
    intro V m
    refine (tildeAdjunction_app g V m).trans ?_
    refine Eq.trans ?_ (toSheafifyApp_res P (fromSpec_image_le hU V) m).symm
    exact presheaf_map_map Q.val (fromSpec_image_le hU ⊤) (j.image_mono le_top) _
  have hφ : IsIso φ := by
    refine isIso_of_tilde_hom φ ?_ ?_
    · intro m f h0 x hx
      have hx' : j.base x ∈ j ''ᵁ D f := ⟨x, hx, rfl⟩
      obtain ⟨W, hW, hxW, hp⟩ := toSheafifyApp_locally_injective P (j ''ᵁ D f) _
        ((key _ m).symm.trans h0) (j.base x) hx'
      obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hhW : D h ≤ j ⁻¹ᵁ W⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
          (show x ∈ j ⁻¹ᵁ W from hxW) (j ⁻¹ᵁ W).2
      have hle : j ''ᵁ D h ≤ W := (j.image_mono hhW).trans (j.image_preimage_le W)
      refine ⟨h, hxh, ha' h (j ''ᵁ D h) (hU.fromSpec_image_basicOpen h)
        (fromSpec_image_le hU _) m ?_⟩
      have e : P.presheaf.map (homOfLE (fromSpec_image_le hU (D h))).op m =
          P.presheaf.map (homOfLE hle).op (P.presheaf.map (homOfLE hW).op
            (P.presheaf.map (homOfLE (fromSpec_image_le hU (D f))).op m)) :=
        ((congrArg (P.presheaf.map (homOfLE hle).op)
          (presheaf_map_map P (fromSpec_image_le hU (D f)) hW m)).trans
          (presheaf_map_map P _ hle m)).symm
      exact e.trans ((congrArg (P.presheaf.map (homOfLE hle).op) hp).trans (map_zero _))
    · intro V t x hx
      have hx' : j.base x ∈ j ''ᵁ V := ⟨x, hx, rfl⟩
      obtain ⟨W, hW, hxW, p, hp⟩ :=
        toSheafifyApp_locally_surjective P (j ''ᵁ V) t (j.base x) hx'
      obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hhW : D h ≤ j ⁻¹ᵁ W ⊓ V⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
          (show x ∈ j ⁻¹ᵁ W ⊓ V from ⟨hxW, hx⟩) (j ⁻¹ᵁ W ⊓ V).2
      have hle : j ''ᵁ D h ≤ W :=
        (j.image_mono (hhW.trans inf_le_left)).trans (j.image_preimage_le W)
      have hV : D h ≤ V := hhW.trans inf_le_right
      obtain ⟨m, n, hmn⟩ := hb' h (j ''ᵁ D h) (hU.fromSpec_image_basicOpen h)
        (fromSpec_image_le hU _) (P.presheaf.map (homOfLE hle).op p)
      refine ⟨h, hV, hxh, m, n, ?_⟩
      have e1 : Q.presheaf.map (homOfLE (j.image_mono hV)).op t =
          toSheafifyApp P (j ''ᵁ D h) (P.presheaf.map (homOfLE hle).op p) :=
        ((presheaf_map_map Q.val hW hle t).symm.trans
          (congrArg (Q.presheaf.map (homOfLE hle).op) hp.symm)).trans
          (toSheafifyApp_res P hle p).symm
      refine (smul_pow_restrict_fromSpec hU Q (D h) h n _).trans ?_
      refine (congrArg (fun y ↦
        (X.presheaf.map (homOfLE (fromSpec_image_le hU (D h))).op h) ^ n • y) e1).trans ?_
      refine (toSheafifyApp_smul P _ _ _).symm.trans ?_
      refine (congrArg (toSheafifyApp P (j ''ᵁ D h)) hmn).trans ?_
      exact (key (D h) m).symm
  have hres : Function.Bijective (Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op) :=
    bijective_presheaf_map_of_eq Q (j.image_top_eq_opensRange.trans hU.opensRange_fromSpec)
  have h1 : Function.Bijective (toSections M (⊤ : (Spec Γ(X, U)).Opens)) :=
    (ConcreteCategory.isIso_iff_bijective (tilde.toOpen M ⊤)).mp inferInstance
  have h2 : Function.Bijective (φ.app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h3 : (fun m : M ↦ Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op
      (toSheafifyApp P U m)) = fun m ↦ φ.app ⊤ (toSections M ⊤ m) := by
    funext m
    refine Eq.symm ((tildeAdjunction_app g ⊤ m).trans ?_)
    exact congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) (g m)) (N.presheaf.map_id (op ⊤))
  have h4 : Function.Bijective (fun m : M ↦
      Q.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op (toSheafifyApp P U m)) := by
    rw [h3]
    exact h2.comp h1
  exact (Function.Bijective.of_comp_iff' hres (toSheafifyApp P U)).mp h4

include hU in
/-- For a scheme `X` over `Spec k` and an affine open `U`, the canonical map
`Ω_{Γ(X, U)/k} → Γ(U, Ω_{X/k})` is bijective. -/
theorem bijective_toSheafifyApp_kaehler_of_isAffineOpen {k : CommRingCat.{u}} (π : X ⟶ Spec k) :
    Function.Bijective (toSheafifyApp (kaehlerPresheaf π) U) :=
  bijective_toSheafifyApp_of_isAffineOpen hU _
    (fun f m hm ↦ (kaehler_map_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hU.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl)).1 m hm)
    (fun f p ↦ (kaehler_map_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hU.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl)).2 p)

end AffineOpen

end QHKernels.Omega
