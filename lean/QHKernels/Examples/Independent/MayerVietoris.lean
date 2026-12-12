module

/-
Examples/Independent/MayerVietoris.lean — Mayer–Vietoris for `Sheaf.H'` of an abelian sheaf on a
topological space, in terms of sections, from Mathlib alone.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Uses from Mathlib: `GrothendieckTopology.MayerVietorisSquare.sequence_exact`,
`Opens.mayerVietorisSquare`, `Ext.homEquiv₀`, `sheafificationAdjunction`, `AddCommGrpCat.adj`,
`yonedaEquiv`.  Uses from this repository: the definitions of Spec/SchemeCoh.lean (imported; no
theorem).  `h0Equiv : H⁰(U, F) ≃+ F(U)` is proved here (the same construction as
Foundations/SchemeCoh/Basic.lean, written again so that this directory does not import Foundations/SchemeCoh/).
-/
public import QHKernels.Spec.SchemeCoh
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public section

namespace QHKernels.TestsIndependent

open CategoryTheory TopologicalSpace Opposite Abelian Limits

universe u

variable {X : TopCat.{u}}

/-- The free abelian sheaf `ℤ[U]`; `Sheaf.H' F n U` is `Ext (zSheaf U) F n` by definition. -/
noncomputable abbrev zSheaf (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- `ℤ[V] ⟶ ℤ[U]` for `V ⟶ U`. -/
noncomputable abbrev zMap {V U : Opens X} (i : V ⟶ U) : zSheaf V ⟶ zSheaf U :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)

/-- `Hom(ℤ[U], F) ≃ F(U)`: sheafification, free ⊣ forget, Yoneda. -/
noncomputable def homSec (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (zSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv _ _).trans
    (((Adjunction.whiskerRight _ AddCommGrpCat.adj).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

theorem homSec_comp (U : Opens X) {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ : zSheaf U ⟶ F) (g : F ⟶ G) :
    homSec U G (φ ≫ g) = g.hom.app (op U) (homSec U F φ) := by
  simp only [homSec, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

theorem homSec_map {V U : Opens X} (i : V ⟶ U) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ : zSheaf U ⟶ F) :
    homSec V F (zMap i ≫ φ) = F.obj.map i.op (homSec U F φ) := by
  simp only [homSec, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  refine Eq.trans (congrArg yonedaEquiv (Adjunction.homEquiv_naturality_left
    (Adjunction.whiskerRight _ AddCommGrpCat.adj) (yoneda.map i) _)) ?_
  exact (yonedaEquiv_naturality _ i).symm

theorem homSec_add (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ ψ : zSheaf U ⟶ F) : homSec U F (φ + ψ) = homSec U F φ + homSec U F ψ := by
  have h : φ + ψ = biprod.lift φ ψ ≫ (biprod.fst + biprod.snd) := by simp
  rw [h, homSec_comp, Sheaf.Hom.add_app]
  change (biprod.fst : F ⊞ F ⟶ F).hom.app (op U) _ + (biprod.snd : F ⊞ F ⟶ F).hom.app (op U) _ = _
  rw [← homSec_comp, ← homSec_comp, biprod.lift_fst, biprod.lift_snd]

variable (F : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- `Hom(ℤ[U], F) ≃+ F(U)`. -/
noncomputable def homSecAdd (U : Opens X) : (zSheaf U ⟶ F) ≃+ F.obj.obj (op U) where
  toEquiv := homSec U F
  map_add' := homSec_add U F

/-- `H^0(U, F) ≃+ F(U)`, on the `Ext` group. -/
noncomputable def h0Ext (U : Opens X) : Ext.{u} (zSheaf U) F 0 ≃+ F.obj.obj (op U) :=
  Ext.addEquiv₀.trans (homSecAdd F U)

/-- `H^0(U, F) ≃+ F(U)`. -/
noncomputable def h0Equiv (U : Opens X) : Sheaf.H'.{u} F 0 U ≃+ F.obj.obj (op U) :=
  h0Ext F U

theorem h0Ext_res {V U : Opens X} (i : V ⟶ U) (x : Ext.{u} (zSheaf U) F 0) :
    h0Ext F V ((Ext.mk₀ (zMap i)).comp x (zero_add 0)) = F.obj.map i.op (h0Ext F U x) := by
  change homSec V F (Ext.homEquiv₀ ((Ext.mk₀ (zMap i)).comp x (zero_add 0))) =
    F.obj.map i.op (homSec U F (Ext.homEquiv₀ x))
  rw [← homSec_map]
  congr 1
  apply (Ext.mk₀_bijective _ _).1
  rw [Ext.mk₀_homEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]

theorem h0Equiv_map {V U : Opens X} (i : V ⟶ U) (x : Sheaf.H'.{u} F 0 U) :
    h0Equiv F V ((F.cohomologyPresheaf 0).map i.op x) = F.obj.map i.op (h0Equiv F U x) :=
  h0Ext_res F i x

/-- `H^0(U, F) = 0` iff `F(U)` has one element. -/
theorem isZero_h0_iff (U : Opens X) :
    IsZero (Sheaf.H'.{u} F 0 U) ↔ Subsingleton (F.obj.obj (op U)) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact (h0Equiv F U).toEquiv.subsingleton_congr

variable (U V : Opens X)

/-- Mayer–Vietoris, necessity: if `H^1(U ∪ V, F) = 0`, every section on `U ∩ V` is a difference
of restrictions. -/
theorem mv_necessary (h : IsZero (Sheaf.H'.{u} F 1 (U ⊔ V))) (s : F.obj.obj (op (U ⊓ V))) :
    ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
      F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a -
        F.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = s := by
  let S := Opens.mayerVietorisSquare U V
  have hex := (S.sequence_exact F 0 1 rfl).exact 1
  obtain ⟨x, rfl⟩ := (h0Equiv F (U ⊓ V)).surjective s
  have hx : S.δ F 0 1 rfl x = 0 := by
    exact (AddCommGrpCat.subsingleton_of_isZero h).allEq _ _
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hex x hx
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ :=
    (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective y
  have h2 := S.fromBiprod_biprodIsoProd_inv_apply F y₁ y₂
  have e1 := h0Equiv_map F (homOfLE (inf_le_left : U ⊓ V ≤ U)) y₁
  have e2 := h0Equiv_map F (homOfLE (inf_le_right : U ⊓ V ≤ V)) y₂
  have key : h0Equiv F (U ⊓ V) x =
      h0Equiv F (U ⊓ V) ((F.cohomologyPresheaf 0).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op y₁) -
      h0Equiv F (U ⊓ V)
        ((F.cohomologyPresheaf 0).map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y₂) := by
    rw [← map_sub]
    exact congrArg _ (hy.symm.trans h2)
  exact ⟨h0Equiv F U y₁, h0Equiv F V y₂, (key.trans (congrArg₂ (· - ·) e1 e2)).symm⟩

/-- Mayer–Vietoris, sufficiency: if `H^1(U, F) = H^1(V, F) = 0` and every section on `U ∩ V` is a
difference of restrictions, then `H^1(U ∪ V, F) = 0`. -/
theorem mv_sufficient (hU : IsZero (Sheaf.H'.{u} F 1 U)) (hV : IsZero (Sheaf.H'.{u} F 1 V))
    (hs : ∀ s : F.obj.obj (op (U ⊓ V)), ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
      F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a -
        F.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = s) :
    IsZero (Sheaf.H'.{u} F 1 (U ⊔ V)) := by
  let S := Opens.mayerVietorisSquare U V
  have hex := (S.sequence_exact F 0 1 rfl).exact 2
  have hsub : Subsingleton (Sheaf.H'.{u} F 1 (U ⊔ V)) := by
    refine ⟨fun x x' => ?_⟩
    suffices h0 : ∀ z : Sheaf.H'.{u} F 1 (U ⊔ V), z = 0 by rw [h0 x, h0 x']
    intro z
    have hz : S.toBiprod F 1 z = 0 := by
      have h0 : S.toBiprod F 1 = 0 := by
        apply biprod.hom_ext
        · exact hU.eq_of_tgt _ _
        · exact hV.eq_of_tgt _ _
      rw [h0]; rfl
    obtain ⟨x0, hx0⟩ := (ShortComplex.ab_exact_iff _).1 hex z hz
    let x : Sheaf.H'.{u} F 0 (U ⊓ V) := x0
    have hxz : S.δ F 0 1 rfl x = z := hx0
    obtain ⟨a, b, hab⟩ := hs (h0Equiv F (U ⊓ V) x)
    let y₁ : Sheaf.H'.{u} F 0 U := (h0Equiv F U).symm a
    let y₂ : Sheaf.H'.{u} F 0 V := (h0Equiv F V).symm b
    have h2 := S.fromBiprod_biprodIsoProd_inv_apply F y₁ y₂
    have e1 := h0Equiv_map F (homOfLE (inf_le_left : U ⊓ V ≤ U)) y₁
    have e2 := h0Equiv_map F (homOfLE (inf_le_right : U ⊓ V ≤ V)) y₂
    have hx : x = S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨y₁, y₂⟩) := by
      apply (h0Equiv F (U ⊓ V)).injective
      exact (hab.symm.trans (congrArg₂ (· - ·) (e1.trans (by simp [y₁]))
        (e2.trans (by simp [y₂]))).symm).trans
        ((map_sub (h0Equiv F (U ⊓ V)) _ _).symm.trans (congrArg _ h2).symm)
    rw [← hxz, hx]
    exact congr($(S.fromBiprod_δ F 0 1 rfl) _)
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Mayer–Vietoris in higher degrees: `H^i(U ∩ V) = 0` and `H^{i+1}(U) = H^{i+1}(V) = 0` imply
`H^{i+1}(U ∪ V) = 0`. -/
theorem mv_higher (i : ℕ) (hUV : IsZero (Sheaf.H'.{u} F i (U ⊓ V)))
    (hU : IsZero (Sheaf.H'.{u} F (i + 1) U)) (hV : IsZero (Sheaf.H'.{u} F (i + 1) V)) :
    IsZero (Sheaf.H'.{u} F (i + 1) (U ⊔ V)) := by
  let S := Opens.mayerVietorisSquare U V
  have hex := (S.sequence_exact F i (i + 1) rfl).exact 2
  have hsub : Subsingleton (Sheaf.H'.{u} F (i + 1) (U ⊔ V)) := by
    refine ⟨fun x x' => ?_⟩
    suffices h0 : ∀ z : Sheaf.H'.{u} F (i + 1) (U ⊔ V), z = 0 by rw [h0 x, h0 x']
    intro z
    have hz : S.toBiprod F (i + 1) z = 0 := by
      have h0 : S.toBiprod F (i + 1) = 0 := by
        apply biprod.hom_ext
        · exact hU.eq_of_tgt _ _
        · exact hV.eq_of_tgt _ _
      rw [h0]; rfl
    obtain ⟨x0, hx0⟩ := (ShortComplex.ab_exact_iff _).1 hex z hz
    let x : Sheaf.H'.{u} F i (U ⊓ V) := x0
    have hxz : S.δ F i (i + 1) rfl x = z := hx0
    have hx0' : x = 0 := (AddCommGrpCat.subsingleton_of_isZero hUV).allEq _ _
    rw [← hxz, hx0']
    exact map_zero _
  exact AddCommGrpCat.isZero_of_subsingleton _

end QHKernels.TestsIndependent

end
