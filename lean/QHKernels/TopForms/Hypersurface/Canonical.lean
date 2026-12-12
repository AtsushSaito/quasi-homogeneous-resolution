module

/-
TopForms/Hypersurface/Canonical.lean — (W-a) `Ω_{X/k}` and `ω = ⋀^D Ω_{X/k}` satisfy `Spec.SectionsExtend`
(from the localisation lemmas of Foundations/Differentials/General*.lean); affine vanishing and the Čech criterion
for `ω`, also with the Čech complex of the presheaf `U ↦ ⋀^D Ω_{Γ(X, U)/k}`; the case of a `Proj`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega
public import QHKernels.Foundations.Differentials.GeneralCanonical
public import QHKernels.Foundations.SchemeCoh.Cech
public import QHKernels.Foundations.ProjCoh.SheafSide

@[expose] public section

namespace QHKernels.RationalOmega

open QHKernels.Spec QHKernels.Omega QHKernels.SchemeCoh AlgebraicGeometry CategoryTheory Opposite

universe u w

variable {X : Scheme.{u}} {k : CommRingCat.{u}} (π : X ⟶ Spec k) (D : ℕ)

theorem omegaSectionsExtend : OmegaSectionsExtend.{u} := by
  intro k X π W hW f s
  obtain ⟨m, n, h⟩ := (localization_transfer (toSheafify (kaehlerPresheaf π)) (X.basicOpen_le f)
    (bijective_toSheafifyApp_kaehler_of_isAffineOpen hW π)
    (bijective_toSheafifyApp_kaehler_of_isAffineOpen (hW.basicOpen f) π) f
    (kaehler_map_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hW.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl)).1
    (kaehler_map_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hW.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl)).2).2 s
  exact ⟨n, m, h.symm⟩

theorem omegaCanonicalSectionsExtend : OmegaCanonicalSectionsExtend.{u} := by
  intro k X π D W hW f s
  obtain ⟨m, n, h⟩ := (localization_transfer (extKaehlerToExtDifferentials π D ≫
      toSheafify (presheafExteriorPower (R := X.presheaf) (differentials π).val D))
    (X.basicOpen_le f)
    (bijective_canonical_of_isAffineOpen π D hW)
    (bijective_canonical_of_isAffineOpen π D (hW.basicOpen f)) f
    (kaehler_exteriorPower_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hW.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl) D).1
    (kaehler_exteriorPower_localization
      ((structureMap π).naturality (homOfLE (X.basicOpen_le f)).op) f
      (hW.isLocalization_of_eq_basicOpen f (homOfLE (X.basicOpen_le f)) rfl) D).2).2 s
  exact ⟨n, m, h.symm⟩

theorem omegaCanonicalAffineVanishing : OmegaCanonicalAffineVanishing.{u} :=
  fun k X π D U hU i hi => affineVanishingOfSectionsExtend X _
    (omegaCanonicalSectionsExtend k X π D) U hU i hi

theorem omegaCanonicalCechVanishingIff : OmegaCanonicalCechVanishingIff.{u, w} :=
  fun k X π D ι _ U hcov haff n => cechVanishingIff X _ ι U hcov
    (fun p s i hi => omegaCanonicalAffineVanishing k X π D _ (haff p s) i hi) n

/-- Exactness of the unordered Čech complex is transported by a morphism of abelian presheaves
that is bijective on all the intersections. -/
theorem sheafCechExactAt_of_bijective {P Q : TopCat.Presheaf AddCommGrpCat.{u} X}
    (τ : P ⟶ Q) {ι : Type w} (U : ι → X.Opens)
    (hτ : ∀ (p : ℕ) (s : Fin (p + 1) → ι),
      Function.Bijective (τ.app (op (cechOpen U s))).hom) (n : ℕ) :
    SheafCechExactAt P U n ↔ SheafCechExactAt Q U n := by
  have hinj : ∀ {p : ℕ} (a b : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))),
      mapC τ U a = mapC τ U b → a = b := fun a b h => funext fun s => (hτ _ s).1 (congrFun h s)
  have hsurj : ∀ {p : ℕ} (c : ∀ s : Fin (p + 1) → ι, Q.obj (op (cechOpen U s))),
      ∃ a, mapC τ U a = c := fun c =>
    ⟨fun s => ((hτ _ s).2 (c s)).choose, funext fun s => ((hτ _ s).2 (c s)).choose_spec⟩
  constructor
  · intro h c hc
    obtain ⟨a, rfl⟩ := hsurj c
    obtain ⟨b, hb⟩ := h a (hinj _ _ (by
      rw [← sheafCechD_mapC, hc]; exact (mapC_zero U τ).symm))
    exact ⟨mapC τ U b, by rw [sheafCechD_mapC, hb]⟩
  · intro h c hc
    obtain ⟨b, hb⟩ := h (mapC τ U c) (by rw [sheafCechD_mapC, hc]; exact mapC_zero U τ)
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨a, hinj _ _ (by rw [← sheafCechD_mapC, hb])⟩

theorem omegaCanonicalCechVanishingIffKaehler : OmegaCanonicalCechVanishingIffKaehler.{u, w} := by
  intro k X π D ι _ U hcov haff n
  refine Iff.trans ?_ (omegaCanonicalCechVanishingIff k X π D ι U hcov haff n)
  refine sheafCechExactAt_of_bijective ((PresheafOfModules.toPresheaf _).map
    (extKaehlerToExtDifferentials π D ≫
      toSheafify (presheafExteriorPower (R := X.presheaf) (differentials π).val D))) U ?_ n
  intro p s
  exact bijective_canonical_of_isAffineOpen π D (haff p s)

theorem projOmegaCechVanishingIff : ProjOmegaCechVanishingIff.{u} := by
  intro S _ τ _ _ 𝒜 _ J _ _ f m hf hm hirr k π D n
  have hdeg : ∀ σ : Finset J, ∏ i ∈ σ, f i ∈ 𝒜 (∑ i ∈ σ, m i) := fun σ =>
    SetLike.prod_mem_graded 𝒜 m f fun i _ => hf i
  refine (omegaCanonicalCechVanishingIffKaehler k (Proj 𝒜) π D J
    (fun j => Proj.basicOpen 𝒜 (f j)) (ProjCoh.iSup_basicOpen_eq_top_of_radical 𝒜 f hirr)
    (fun p s => ?_) n).symm
  change IsAffineOpen (cechOpen (fun j => Proj.basicOpen 𝒜 (f j)) s)
  rw [ProjCoh.cechOpen_basicOpen 𝒜 f s]
  exact Proj.isAffineOpen_basicOpen 𝒜 _ (hdeg _)
    (Finset.sum_pos (fun i _ => hm i) (Finset.univ_nonempty.image s))

end QHKernels.RationalOmega


end
