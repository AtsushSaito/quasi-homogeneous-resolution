module

/-
Examples/Independent/Proj.lean — the statements L1 of Spec/TestsIndependent.lean: `H⁰`, Mayer–Vietoris
for two opens of a scheme, and for two charts `D₊(f)`, `D₊(g)` of a `Proj` in terms of the rings
`(S_f)_0`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Uses Mathlib (`Proj.basicOpenIsoAway`, `Proj.awayMap_awayToSection`, `Proj.basicOpen_mul`,
`Proj.isAffineOpen_basicOpen`) and Examples/Independent/MayerVietoris.lean.  No theorem of Foundations/SchemeCoh/,
Foundations/ProjCoh/, Foundations/CechRees/, StructureSheaf/.
-/
public import QHKernels.Spec.TestsIndependent
public import QHKernels.Examples.Independent.MayerVietoris

@[expose] public section

namespace QHKernels.TestsIndependent

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry HomogeneousLocalization
  QHKernels.Spec

universe u

/-! ### Schemes -/

theorem h0VanishesIff : Spec.H0VanishesIff.{u} := fun _ M U => isZero_h0_iff (abSheaf M) U

theorem structureH0Nonvanishing : Spec.StructureH0Nonvanishing.{u} := by
  intro X _ h
  have hs : Subsingleton Γ(X, ⊤) := (isZero_h0_iff (abSheaf (structureModule X)) ⊤).1 h
  have : Nontrivial Γ(X, ⊤) := inferInstance
  exact not_subsingleton _ hs

theorem mayerVietorisH1Necessary : Spec.MayerVietorisH1Necessary.{u} :=
  fun _ M U V h s => mv_necessary (abSheaf M) U V h s

theorem mayerVietorisH1Iff : Spec.MayerVietorisH1Iff.{u} :=
  fun _ M U V hU hV => ⟨fun h s => mv_necessary (abSheaf M) U V h s,
    fun hs => mv_sufficient (abSheaf M) U V hU hV hs⟩

theorem mayerVietorisHigher : Spec.MayerVietorisHigher.{u} :=
  fun _ M U V i hUV hU hV => mv_higher (abSheaf M) U V i hUV hU hV

/-! ### `Proj` -/

theorem res_res (X : Scheme.{u}) {A B C : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ C) (s : Γ(X, C)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op s) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem res_self (X : Scheme.{u}) {A : X.Opens} (h : A ≤ A) (s : Γ(X, A)) :
    X.presheaf.map (homOfLE h).op s = s := by
  have : (homOfLE h).op = 𝟙 (op A) := rfl
  rw [this, X.presheaf.map_id]
  rfl

variable {S : Type u} [CommRing S] {τ : Type u} [SetLike τ S] [AddSubgroupClass τ S]
  (ℬ : ℕ → τ) [GradedRing ℬ]

/-- `D₊(f) ∪ D₊(g) = Proj` when `S_+ ⊆ rad (f, g)`. -/
theorem basicOpen_sup_eq_top (f g : S)
    (h : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical) :
    Proj.basicOpen ℬ f ⊔ Proj.basicOpen ℬ g = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hf : f ∈ x.asHomogeneousIdeal := by_contra fun hf => hx (Or.inl hf)
  have hg : g ∈ x.asHomogeneousIdeal := by_contra fun hg => hx (Or.inr hg)
  have hle : (Ideal.span {f, g}).radical ≤ x.asHomogeneousIdeal.toIdeal :=
    (Ideal.IsPrime.radical_le_iff x.isPrime).2 (Ideal.span_le.2 (by
      rintro _ (rfl | rfl)
      · exact hf
      · exact hg))
  exact x.not_irrelevant_le (h.trans hle)

theorem awayToSection_bijective (f : S) {m : ℕ} (hf : f ∈ ℬ m) (hm : 0 < m) :
    Function.Bijective (Proj.awayToSection ℬ f).hom :=
  ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway ℬ f hf hm).hom

/-- Sections on `D₊(f) ∩ D₊(g)` are differences of restrictions iff the same holds for the rings
`(S_f)_0`, `(S_g)_0`, `(S_{fg})_0`. -/
theorem sections_iff_away (f g : S) {m n : ℕ} (hf : f ∈ ℬ m) (hg : g ∈ ℬ n) (hm : 0 < m)
    (hn : 0 < n) :
    (∀ s : Γ(Proj ℬ, Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g),
      ∃ (a : Γ(Proj ℬ, Proj.basicOpen ℬ f)) (b : Γ(Proj ℬ, Proj.basicOpen ℬ g)),
        (Proj ℬ).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g ≤ Proj.basicOpen ℬ f)).op a -
        (Proj ℬ).presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g ≤ Proj.basicOpen ℬ g)).op b = s) ↔
    ∀ c : Away ℬ (f * g), ∃ (a : Away ℬ f) (b : Away ℬ g),
      awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b = c := by
  have hW : Proj.basicOpen ℬ (f * g) = Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g :=
    Proj.basicOpen_mul ℬ f g
  have hfg : f * g ∈ ℬ (m + n) := SetLike.mul_mem_graded hf hg
  have bf := awayToSection_bijective ℬ f hf hm
  have bg := awayToSection_bijective ℬ g hg hn
  have bfg := awayToSection_bijective ℬ (f * g) hfg (by omega)
  have e₁ : ∀ a : Away ℬ f, (Proj.awayToSection ℬ (f * g)).hom (awayMap ℬ hg rfl a) =
      (Proj ℬ).presheaf.map (homOfLE (Proj.basicOpen_mono ℬ f (f * g) ⟨g, rfl⟩)).op
        ((Proj.awayToSection ℬ f).hom a) := fun a =>
    congr($(Proj.awayMap_awayToSection ℬ hg (rfl : f * g = f * g)) a)
  have e₂ : ∀ b : Away ℬ g, (Proj.awayToSection ℬ (f * g)).hom (awayMap ℬ hf (mul_comm f g) b) =
      (Proj ℬ).presheaf.map (homOfLE (Proj.basicOpen_mono ℬ g (f * g) ⟨f, mul_comm f g⟩)).op
        ((Proj.awayToSection ℬ g).hom b) := fun b =>
    congr($(Proj.awayMap_awayToSection ℬ hf (mul_comm f g)) b)
  have key : ∀ (a : Away ℬ f) (b : Away ℬ g),
      (Proj ℬ).presheaf.map (homOfLE hW.ge).op ((Proj.awayToSection ℬ (f * g)).hom
        (awayMap ℬ hg rfl a - awayMap ℬ hf (mul_comm f g) b)) =
      (Proj ℬ).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g ≤ Proj.basicOpen ℬ f)).op
        ((Proj.awayToSection ℬ f).hom a) -
      (Proj ℬ).presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen ℬ f ⊓ Proj.basicOpen ℬ g ≤ Proj.basicOpen ℬ g)).op
        ((Proj.awayToSection ℬ g).hom b) := by
    intro a b
    rw [map_sub, map_sub, e₁, e₂, res_res, res_res]
  constructor
  · intro h c
    obtain ⟨a₀, b₀, hab⟩ := h ((Proj ℬ).presheaf.map (homOfLE hW.ge).op
      ((Proj.awayToSection ℬ (f * g)).hom c))
    obtain ⟨a, rfl⟩ := bf.2 a₀
    obtain ⟨b, rfl⟩ := bg.2 b₀
    refine ⟨a, b, bfg.1 ?_⟩
    have h2 := congrArg ((Proj ℬ).presheaf.map (homOfLE hW.le).op) ((key a b).trans hab)
    rwa [res_res, res_res, res_self, res_self] at h2
  · intro h s
    obtain ⟨c, hc⟩ := bfg.2 ((Proj ℬ).presheaf.map (homOfLE hW.le).op s)
    obtain ⟨a, b, rfl⟩ := h c
    refine ⟨(Proj.awayToSection ℬ f).hom a, (Proj.awayToSection ℬ g).hom b, ?_⟩
    rw [← key, hc, res_res, res_self]

theorem projH1NecessaryAway : Spec.ProjH1NecessaryAway.{u} := by
  intro S _ τ _ _ ℬ _ f g m n hf hg hm hn hirr h
  have htop := basicOpen_sup_eq_top ℬ f g hirr
  have h' : CohomologyVanishesOn (structureModule (Proj ℬ)) 1
      (Proj.basicOpen ℬ f ⊔ Proj.basicOpen ℬ g) := htop ▸ h
  exact (sections_iff_away ℬ f g hf hg hm hn).1
    (mayerVietorisH1Necessary _ (structureModule (Proj ℬ)) _ _ h')

theorem projH1IffAway : Spec.ProjH1IffAway.{u} := by
  intro S _ τ _ _ ℬ _ f g m n hf hg hm hn hirr hU hV
  have htop := basicOpen_sup_eq_top ℬ f g hirr
  rw [← htop]
  exact (mayerVietorisH1Iff _ (structureModule (Proj ℬ)) _ _ hU hV).trans
    (sections_iff_away ℬ f g hf hg hm hn)

theorem projHigherOfCharts : Spec.ProjHigherOfCharts.{u} := by
  intro S _ τ _ _ ℬ _ f g hirr i hUV hU hV
  have htop := basicOpen_sup_eq_top ℬ f g hirr
  rw [← htop]
  refine mayerVietorisHigher _ (structureModule (Proj ℬ)) _ _ i ?_ hU hV
  rw [← Proj.basicOpen_mul]
  exact hUV

theorem projTwoChartsVanishing : Spec.ProjTwoChartsVanishing.{u} := by
  intro S _ τ _ _ ℬ _ f g m n hf hg hm hn hirr haff hc i hi
  have hUf := Proj.isAffineOpen_basicOpen ℬ f hf hm
  have hUg := Proj.isAffineOpen_basicOpen ℬ g hg hn
  have hUfg := Proj.isAffineOpen_basicOpen ℬ (f * g) (SetLike.mul_mem_graded hf hg)
    (by omega : 0 < m + n)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (projH1IffAway S τ ℬ f g m n hf hg hm hn hirr (haff _ hUf 1 one_pos)
      (haff _ hUg 1 one_pos)).2 hc
  · exact projHigherOfCharts S τ ℬ f g hirr j (haff _ hUfg j hj) (haff _ hUf _ (by omega))
      (haff _ hUg _ (by omega))

end QHKernels.TestsIndependent

end
