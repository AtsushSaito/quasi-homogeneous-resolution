module

/-
Foundations/SchemeCoh/Basic.lean — work package A of lean/PLAN-rationality.md, topological part 1:
`Sheaf.H'` of an abelian sheaf on a topological space, as `Ext` from the free sheaf `ℤ[U]`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `homEquivSections`: `Hom(ℤ[U], F) ≃ F(U)`, natural in `U` and `F`, additive.
* `res`: restriction on `Ext`-groups (definitionally `(F.cohomologyPresheaf n).map`).
* `injQ`, `injπ`, `injδ`: the sequence `0 → F → I → I / F → 0` for the chosen injective hull,
  and the dimension shift `exists_comp_injδ`.
* `exists_res_eq_zero`: a class of positive degree is locally zero.
-/

public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono

@[expose] public section

namespace QHKernels.SchemeCoh

open CategoryTheory TopologicalSpace Opposite Abelian

universe u

variable {X : TopCat.{u}}

/-- The free abelian sheaf `ℤ[U]` on an open `U`; `Sheaf.H' F n U` is `Ext.{u} (freeSheaf U) F n`. -/
noncomputable abbrev freeSheaf (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- `ℤ[V] ⟶ ℤ[U]` for `V ≤ U`. -/
noncomputable abbrev freeSheafMap {V U : Opens X} (i : V ⟶ U) : freeSheaf V ⟶ freeSheaf U :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)

/-- `Hom(ℤ[U], F) ≃ F(U)`. -/
noncomputable def homEquivSections (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (freeSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv _ _).trans
    (((Adjunction.whiskerRight _ AddCommGrpCat.adj).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

theorem homEquivSections_comp (U : Opens X) {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ : freeSheaf U ⟶ F) (g : F ⟶ G) :
    homEquivSections U G (φ ≫ g) = g.hom.app (op U) (homEquivSections U F φ) := by
  simp only [homEquivSections, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

theorem homEquivSections_map {V U : Opens X} (i : V ⟶ U) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ : freeSheaf U ⟶ F) :
    homEquivSections V F (freeSheafMap i ≫ φ) = F.obj.map i.op (homEquivSections U F φ) := by
  simp only [homEquivSections, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  refine Eq.trans (congrArg yonedaEquiv (Adjunction.homEquiv_naturality_left
    (Adjunction.whiskerRight _ AddCommGrpCat.adj) (yoneda.map i) _)) ?_
  exact (yonedaEquiv_naturality _ i).symm

theorem homEquivSections_add (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ ψ : freeSheaf U ⟶ F) :
    homEquivSections U F (φ + ψ) = homEquivSections U F φ + homEquivSections U F ψ := by
  have h : φ + ψ = Limits.biprod.lift φ ψ ≫ (Limits.biprod.fst + Limits.biprod.snd) := by simp
  rw [h, homEquivSections_comp, Sheaf.Hom.add_app]
  change (Limits.biprod.fst : F ⊞ F ⟶ F).hom.app (op U) _ +
    (Limits.biprod.snd : F ⊞ F ⟶ F).hom.app (op U) _ = _
  rw [← homEquivSections_comp, ← homEquivSections_comp, Limits.biprod.lift_fst,
    Limits.biprod.lift_snd]

theorem homEquivSections_sub (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ ψ : freeSheaf U ⟶ F) :
    homEquivSections U F (φ - ψ) = homEquivSections U F φ - homEquivSections U F ψ := by
  rw [eq_sub_iff_add_eq, ← homEquivSections_add, sub_add_cancel]

theorem freeSheafMap_comp {W V U : Opens X} (i : W ⟶ V) (j : V ⟶ U) :
    freeSheafMap i ≫ freeSheafMap j = freeSheafMap (i ≫ j) := by
  simp only [freeSheafMap, ← Functor.map_comp, ← Functor.whiskerRight_comp]

theorem freeSheafMap_id (U : Opens X) : freeSheafMap (𝟙 U) = 𝟙 (freeSheaf U) := by
  unfold freeSheafMap
  rw [CategoryTheory.Functor.map_id yoneda, Functor.whiskerRight_id',
    CategoryTheory.Functor.map_id]

section Res

variable {F : TopCat.Sheaf AddCommGrpCat.{u} X}

/-- Restriction `H^n(U, F) → H^n(V, F)` for `V ≤ U`, on `Ext`-groups.  It is definitionally
`(F.cohomologyPresheaf n).map (homOfLE h).op`. -/
noncomputable def res {V U : Opens X} (h : V ≤ U) {n : ℕ} (ξ : Ext.{u} (freeSheaf U) F n) :
    Ext.{u} (freeSheaf V) F n :=
  (Ext.mk₀ (freeSheafMap (homOfLE h))).comp ξ (zero_add n)

theorem res_res {W V U : Opens X} (h₁ : W ≤ V) (h₂ : V ≤ U) {n : ℕ}
    (ξ : Ext.{u} (freeSheaf U) F n) : res h₁ (res h₂ ξ) = res (h₁.trans h₂) ξ := by
  unfold res
  rw [Ext.mk₀_comp_mk₀_assoc, freeSheafMap_comp]
  rfl

theorem res_self {U : Opens X} {n : ℕ} (ξ : Ext.{u} (freeSheaf U) F n) : res le_rfl ξ = ξ := by
  unfold res
  have : freeSheafMap (homOfLE (le_refl U)) = 𝟙 (freeSheaf U) := freeSheafMap_id U
  rw [this, Ext.mk₀_id_comp]

@[simp]
theorem res_zero {V U : Opens X} (h : V ≤ U) {n : ℕ} :
    res h (0 : Ext.{u} (freeSheaf U) F n) = 0 := by
  unfold res; rw [Ext.comp_zero]

theorem res_sub {V U : Opens X} (h : V ≤ U) {n : ℕ} (ξ ζ : Ext.{u} (freeSheaf U) F n) :
    res h (ξ - ζ) = res h ξ - res h ζ := by
  unfold res
  rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← sub_eq_add_neg]

theorem res_comp {V U : Opens X} (h : V ≤ U) {G : TopCat.Sheaf AddCommGrpCat.{u} X} {a b c : ℕ}
    (ξ : Ext.{u} (freeSheaf U) F a) (β : Ext.{u} F G b) (hc : a + b = c) :
    res h (ξ.comp β hc) = (res h ξ).comp β hc := by
  unfold res
  exact (Ext.comp_assoc _ _ _ (zero_add a) hc (by omega)).symm

theorem res_mk₀ {V U : Opens X} (h : V ≤ U) (φ : freeSheaf U ⟶ F) :
    res h (Ext.mk₀ φ) = Ext.mk₀ (freeSheafMap (homOfLE h) ≫ φ) := by
  unfold res; rw [Ext.mk₀_comp_mk₀]

theorem exists_mk₀ {U : Opens X} (ξ : Ext.{u} (freeSheaf U) F 0) : ∃ φ, ξ = Ext.mk₀ φ :=
  ⟨Ext.addEquiv₀ ξ, (Ext.mk₀_addEquiv₀_apply ξ).symm⟩

end Res

/-- Dimension shift: if `Ext^{n+1}(A, S.X₂) = 0`, every class in `Ext^{n+1}(A, S.X₁)` is a
connecting image. -/
theorem exists_comp_extClass {A : TopCat.Sheaf AddCommGrpCat.{u} X}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) {n : ℕ}
    (hI : ∀ y : Ext.{u} A S.X₂ (n + 1), y = 0) (ξ : Ext.{u} A S.X₁ (n + 1)) :
    ∃ η : Ext.{u} A S.X₃ n, η.comp hS.extClass rfl = ξ :=
  Ext.covariant_sequence_exact₁ A hS ξ (hI _) rfl

/-- The short complex `F → I → I / F` for the chosen injective hull `I` of `F`. -/
noncomputable def injSC (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  ShortComplex.mk (Injective.ι F) (Limits.cokernel.π (Injective.ι F)) (Limits.cokernel.condition _)

theorem injSC_shortExact (F : TopCat.Sheaf AddCommGrpCat.{u} X) : (injSC F).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Injective.ι F))
    (inferInstanceAs (Mono (Injective.ι F)))
    (Limits.coequalizer.π_epi : Epi (Limits.cokernel.π (Injective.ι F)))

/-- The quotient `I / F` of the chosen injective hull. -/
noncomputable def injQ (F : TopCat.Sheaf AddCommGrpCat.{u} X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (injSC F).X₃

/-- The projection `I ⟶ I / F`. -/
noncomputable def injπ (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Injective.under F ⟶ injQ F :=
  (injSC F).g

/-- The extension class of `0 → F → I → I / F → 0`. -/
noncomputable def injδ (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Ext.{u} (injQ F) F 1 :=
  (injSC_shortExact F).extClass

theorem injπ_comp_injδ (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (Ext.mk₀ (injπ F)).comp (injδ F) (zero_add 1) = 0 :=
  (injSC_shortExact F).comp_extClass

theorem exists_comp_injδ (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    {A : TopCat.Sheaf AddCommGrpCat.{u} X} {n : ℕ} (ξ : Ext.{u} A F (n + 1)) :
    ∃ η : Ext.{u} A (injQ F) n, η.comp (injδ F) rfl = ξ :=
  exists_comp_extClass (injSC_shortExact F)
    (fun y => (Ext.eq_zero_of_injective (I := Injective.under F) y)) ξ

/-- `I → I / F` is locally surjective on sections. -/
theorem injπ_locally_surjective (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (q : (injQ F).obj.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (W : Opens X) (hW : W ≤ U) (s : (Injective.under F).obj.obj (op W)), x ∈ W ∧
      (injπ F).hom.app (op W) s = (injQ F).obj.map (homOfLE hW).op q := by
  have hls := (TopCat.Sheaf.isLocallySurjective_iff_epi (injSC F).g).mpr
    (injSC_shortExact F).epi_g
  obtain ⟨W, hW, ⟨s, hs⟩, hxW⟩ := (TopCat.Presheaf.isLocallySurjective_iff (injSC F).g.hom).mp
    hls U q x hx
  exact ⟨W, hW, s, hxW, hs⟩

/-- A cohomology class of positive degree is locally zero. -/
theorem exists_res_eq_zero (n : ℕ) : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (ξ : Ext.{u} (freeSheaf U) F (n + 1)) (x : X), x ∈ U →
    ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ res hW ξ = 0 := by
  induction n with
  | zero =>
    intro F U ξ x hx
    obtain ⟨η, rfl⟩ := exists_comp_injδ F ξ
    obtain ⟨φ, rfl⟩ := exists_mk₀ η
    obtain ⟨W, hW, s, hxW, hs⟩ :=
      injπ_locally_surjective F U (homEquivSections U (injQ F) φ) x hx
    refine ⟨W, hW, hxW, ?_⟩
    have h1 : freeSheafMap (homOfLE hW) ≫ φ =
        (homEquivSections W (Injective.under F)).symm s ≫ injπ F := by
      apply (homEquivSections W (injQ F)).injective
      rw [homEquivSections_map, homEquivSections_comp, Equiv.apply_symm_apply, hs]
    rw [res_comp, res_mk₀, h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      injπ_comp_injδ, Ext.comp_zero]
  | succ n ih =>
    intro F U ξ x hx
    obtain ⟨η, rfl⟩ := exists_comp_injδ F ξ
    obtain ⟨W, hW, hxW, h⟩ := ih (injQ F) U η x hx
    exact ⟨W, hW, hxW, by rw [res_comp, h, Ext.zero_comp]⟩

end QHKernels.SchemeCoh
