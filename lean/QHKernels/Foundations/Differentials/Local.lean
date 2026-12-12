module

public import QHKernels.Foundations.Differentials.Defs
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Local

variable {X : Scheme.{u}}

/-- Auxiliary form of `isIso_of_locally_bijective`, for `SheafOfModules`. -/
theorem isIso_of_locally_bijective_aux {M N : SheafOfModules.{u} X.ringCatSheaf} (φ : M ⟶ N)
    (hinj : ∀ (U : X.Opens) (s : M.val.presheaf.obj (op U)),
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom.app (op U) s = 0 →
      ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
        x ∈ V ∧ M.val.presheaf.map (homOfLE h).op s = 0)
    (hsurj : ∀ (U : X.Opens) (t : N.val.presheaf.obj (op U)), ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
      x ∈ V ∧ ∃ s : M.val.presheaf.obj (op V),
        ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom.app (op V) s =
          N.val.presheaf.map (homOfLE h).op t) : IsIso φ := by
  have h1 : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by
    rw [← Sheaf.isLocallyBijective_iff_isIso (A := AddCommGrpCat.{u})]
    constructor
    · constructor
      intro U x y h
      rw [Opens.mem_grothendieckTopology]
      intro p hp
      obtain ⟨V, hV, hpV, h0⟩ := hinj U.unop (x - y) (by
        rw [map_sub]; exact sub_eq_zero.mpr h) p hp
      refine ⟨V, homOfLE hV, ?_, hpV⟩
      exact sub_eq_zero.mp
        ((map_sub (ConcreteCategory.hom (M.val.presheaf.map (homOfLE hV).op)) x y).symm.trans h0)
    · refine (TopCat.Presheaf.isLocallySurjective_iff _).mpr ?_
      intro U t x hx
      obtain ⟨V, hV, hxV, s, hs⟩ := hsurj U t x hx
      exact ⟨V, hV, ⟨s, hs⟩, hxV⟩
  exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf X.ringCatSheaf)

/-- A morphism of `𝒪_X`-modules which is injective and surjective locally on `X` is an
isomorphism. -/
theorem isIso_of_locally_bijective {M N : X.Modules} (φ : M ⟶ N)
    (hinj : ∀ (U : X.Opens) (s : Γ(M, U)), φ.app U s = 0 → ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
      x ∈ V ∧ M.presheaf.map (homOfLE h).op s = 0)
    (hsurj : ∀ (U : X.Opens) (t : Γ(N, U)), ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
      x ∈ V ∧ ∃ s : Γ(M, V), φ.app V s = N.presheaf.map (homOfLE h).op t) : IsIso φ :=
  isIso_of_locally_bijective_aux (M := M) (N := N) φ hinj hsurj

end Local

section Spec

open PrimeSpectrum

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : (Spec R).Modules}

/-- The basic open `D(f)` of `Spec R`, as an open of the scheme `Spec R`. -/
abbrev D (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

/-- The map `M → Γ(M^~, U)`, as a map into the sections in the sense of `Scheme.Modules`. -/
noncomputable def toSections (M : ModuleCat.{u} R) (U : (Spec R).Opens) : M →ₗ[R] Γ(tilde M, U) :=
  (tilde.toOpen M U).hom

lemma toSections_res (U V : (Spec R).Opens) (h : V ≤ U) (m : M) :
    (tilde M).presheaf.map (homOfLE h).op (toSections M U m) = toSections M V m :=
  rfl

lemma app_smul_Spec {M N : (Spec R).Modules} (φ : M ⟶ N) (U : (Spec R).Opens) (r : R)
    (s : Γ(M, U)) : φ.app U (r • s) = r • φ.app U s :=
  Scheme.Modules.Hom.app_smul φ _ s

lemma app_res {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE h).op s) = N.presheaf.map (homOfLE h).op (φ.app U s) :=
  congrArg (fun ψ ↦ (ConcreteCategory.hom ψ) s) (φ.mapPresheaf.naturality (homOfLE h).op)

lemma res_smul_Spec (N : (Spec R).Modules) {U V : (Spec R).Opens} (h : V ≤ U) (r : R)
    (s : Γ(N, U)) :
    N.presheaf.map (homOfLE h).op (r • s) = r • N.presheaf.map (homOfLE h).op s :=
  Scheme.Modules.map_smul_Spec (homOfLE h).op r s

lemma smul_pow_injective (N : (Spec R).Modules) {U : (Spec R).Opens} {f : R}
    (hle : U ≤ D f) (n : ℕ) (s t : Γ(N, U)) (h : f ^ n • s = f ^ n • t) :
    s = t :=
  (Scheme.Modules.isSMulRegular_of_le_basicOpen (M := N) hle).pow n h

lemma smul_pow_surjective (N : (Spec R).Modules) {U : (Spec R).Opens} {f : R}
    (hle : U ≤ D f) (n : ℕ) (t : Γ(N, U)) : ∃ s : Γ(N, U), f ^ n • s = t := by
  have h := (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := N) f hle).pow n
  rw [← map_pow, Module.End.isUnit_iff] at h
  exact h.surjective t

/-- Criterion for a morphism `φ : M^~ ⟶ N` of modules on `Spec R` to be an isomorphism, in
terms of the map `M → Γ(N, D(f))`, `m ↦ φ(m|_{D(f)})`:
* if the image of `m` in `Γ(N, D(f))` is zero, then near every point of `D(f)` some power
  `h ^ n` (with `h` nonvanishing at the point) kills `m`;
* every section of `N` is, near every point and up to a power `h ^ n`, the image of some `m`. -/
theorem isIso_of_tilde_hom (φ : tilde M ⟶ N)
    (hinj : ∀ (m : M) (f : R), φ.app (D f) (toSections M _ m) = 0 →
      ∀ x ∈ D f, ∃ h : R, x ∈ D h ∧ ∃ n : ℕ, h ^ n • m = 0)
    (hsurj : ∀ (V : (Spec R).Opens) (t : Γ(N, V)), ∀ x ∈ V, ∃ (h : R) (hle : D h ≤ V),
      x ∈ D h ∧ ∃ (m : M) (n : ℕ),
        h ^ n • N.presheaf.map (homOfLE hle).op t = φ.app (D h) (toSections M _ m)) :
    IsIso φ := by
  refine isIso_of_locally_bijective φ ?_ ?_
  · intro U s hs x hx
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU' : D f ≤ U⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
    obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (.powers f)
      (tilde.toOpen M (D f)).hom ((tilde M).presheaf.map (homOfLE hfU').op s)
    have hm' : f ^ k • (tilde M).presheaf.map (homOfLE hfU').op s = toSections M _ m := hm
    have h0 : φ.app (D f) (toSections M _ m) = 0 := by
      rw [← hm', app_smul_Spec, app_res, hs, map_zero, smul_zero]
    obtain ⟨h, hxh, n, hn⟩ := hinj m f h0 x hxf
    have hV1 : D f ⊓ D h ≤ D f := inf_le_left
    have hV2 : D f ⊓ D h ≤ D h := inf_le_right
    refine ⟨D f ⊓ D h, hV1.trans hfU', ⟨hxf, hxh⟩, ?_⟩
    apply smul_pow_injective (tilde M) hV1 k
    apply smul_pow_injective (tilde M) hV2 n
    have e1 : f ^ k • (tilde M).presheaf.map (homOfLE (hV1.trans hfU')).op s =
        toSections M _ m := by
      have := congrArg ((tilde M).presheaf.map (homOfLE hV1).op) hm'
      rw [res_smul_Spec, toSections_res] at this
      rw [← this]
      congr 1
    rw [e1, smul_zero, smul_zero, ← map_smul, hn, map_zero]
  · intro U t x hx
    obtain ⟨h, hle, hxh, m, n, hmn⟩ := hsurj U t x hx
    obtain ⟨s, hs⟩ := smul_pow_surjective (tilde M) (le_refl (D h)) n (toSections M _ m)
    refine ⟨D h, hle, hxh, s, ?_⟩
    apply smul_pow_injective N (le_refl (D h)) n
    rw [← app_smul_Spec, hs, hmn]

end Spec

end QHKernels.Omega
