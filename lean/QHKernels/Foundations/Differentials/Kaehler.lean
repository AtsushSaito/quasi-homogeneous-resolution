module

public import QHKernels.Foundations.Differentials.Sheafify
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section Algebra

/-- Kähler differentials commute with localisation at one element, elementwise form for the
map `CommRingCat.KaehlerDifferential.map` over a fixed base `k`. -/
theorem kaehler_map_localization {k S T : CommRingCat.{u}} {φ : k ⟶ S} {φ' : k ⟶ T} {ρ : S ⟶ T}
    (fac : 𝟙 k ≫ φ' = φ ≫ ρ) (s : S)
    (hloc : @IsLocalization.Away _ _ s T _ ρ.hom.toAlgebra) :
    (∀ x : CommRingCat.KaehlerDifferential φ,
      CommRingCat.KaehlerDifferential.map fac x = 0 → ∃ n : ℕ, s ^ n • x = 0) ∧
    (∀ y : CommRingCat.KaehlerDifferential φ', ∃ (x : CommRingCat.KaehlerDifferential φ) (n : ℕ),
      (ρ s) ^ n • y = CommRingCat.KaehlerDifferential.map fac x) := by
  let := φ.hom.toAlgebra
  let := φ'.hom.toAlgebra
  let := ρ.hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  have hL : IsLocalizedModule (Submonoid.powers s) (_root_.KaehlerDifferential.map k k S T) :=
    haveI : IsLocalization (Submonoid.powers s) T := hloc
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := S) (T := T) (Submonoid.powers s)
  constructor
  · intro x hx
    have hx' : _root_.KaehlerDifferential.map k k S T x = 0 := hx
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s)
      (_root_.KaehlerDifferential.map k k S T)).mp hx'
    exact ⟨n, hc⟩
  · intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalizedModule.surj (Submonoid.powers s)
      (_root_.KaehlerDifferential.map k k S T) y
    refine ⟨x, n, ?_⟩
    have h2 : (s ^ n) • (show _root_.KaehlerDifferential k T from y) =
        _root_.KaehlerDifferential.map k k S T x := hxy
    rw [← algebraMap_smul T (s ^ n), map_pow] at h2
    exact h2

end Algebra

section Spec

variable {k A : CommRingCat.{u}} (π : Spec A ⟶ Spec k)

lemma isLocalization_D (f : A) :
    @IsLocalization.Away _ _ ((Scheme.ΓSpecIso A).inv f) Γ(Spec A, D f) _
      ((Spec A).presheaf.map (homOfLE (le_top : D f ≤ ⊤)).op).hom.toAlgebra :=
  (isAffineOpen_top (Spec A)).isLocalization_of_eq_basicOpen _ (homOfLE le_top)
    (basicOpen_eq_of_affine f).symm

/-- The global sections `Ω_{Γ(Spec A, ⊤)/k}` of the presheaf of differentials, as an
`A`-module. -/
noncomputable def kaehlerTop : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).obj ((kaehlerPresheaf π).obj (op ⊤))

/-- The canonical morphism `(Ω_{Γ(Spec A, ⊤)/k})^~ ⟶ Ω_{Spec A/k}`. -/
noncomputable def tildeToDifferentials : tilde (kaehlerTop π) ⟶ differentials π :=
  tildeToSheafify (kaehlerPresheaf π) (𝟙 (kaehlerTop π))

instance isIso_tildeToDifferentials : IsIso (tildeToDifferentials π) := by
  refine isIso_tildeToSheafify _ _ ?_ ?_
  · intro f m hm
    obtain ⟨n, hn⟩ := (kaehler_map_localization
      ((structureMap π).naturality (homOfLE (le_top : D f ≤ ⊤)).op) _ (isLocalization_D f)).1 m hm
    refine ⟨n, (ModuleCat.restrictScalars.smul_def _ _ _).trans ?_⟩
    rw [map_pow]
    exact hn
  · intro f p
    exact (kaehler_map_localization ((structureMap π).naturality (homOfLE (le_top : D f ≤ ⊤)).op)
      _ (isLocalization_D f)).2 p

/-- `Ω_{Γ(Spec A, ⊤)/k} → Γ(Spec A, Ω_{Spec A/k})` is bijective. -/
theorem bijective_toSheafifyApp_kaehler :
    Function.Bijective (toSheafifyApp (kaehlerPresheaf π) ⊤) :=
  haveI : IsIso (tildeToSheafify (kaehlerPresheaf π) (𝟙 (kaehlerTop π))) :=
    isIso_tildeToDifferentials π
  bijective_toSheafifyApp_top (kaehlerPresheaf π) (𝟙 (kaehlerTop π)) Function.bijective_id

end Spec

end QHKernels.Omega
