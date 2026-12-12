module

/-
Foundations/SchemeCoh/Vanishing.lean — work package A of lean/PLAN-rationality.md, topological part 2:
vanishing of `Ext (ℤ[W]) F (n + 1)` by Mayer–Vietoris and the "ideal argument".

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `ext_bot_eq_zero`: cohomology of the empty open is zero.
* `mv_step`: a class on `U ⊔ V` vanishing on `U` and `V` is zero if every class one degree lower
  on `U ⊓ V` is a difference of restrictions (Mathlib's Mayer–Vietoris sequence).
* `ext_eq_zero_of_ideal`: for an open `W` with a ring-indexed basis `D f` behaving like the basic
  opens of an affine scheme, the `f` with `ξ|_{D f} = 0` form an ideal whose `D f` cover `W`
  (classes are locally zero), so `ξ = 0`.
-/

public import QHKernels.Foundations.SchemeCoh.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.RingTheory.Ideal.Basic

@[expose] public section

namespace QHKernels.SchemeCoh

open CategoryTheory TopologicalSpace Opposite Abelian

universe u

variable {X : TopCat.{u}}

theorem sections_bot_subsingleton (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Subsingleton (F.obj.obj (op (⊥ : Opens X))) :=
  AddCommGrpCat.subsingleton_of_isZero (Limits.IsZero.of_iso (Limits.isZero_zero _)
    ((TopCat.Sheaf.isTerminalOfEmpty F).uniqueUpToIso Limits.HasZeroObject.zeroIsTerminal))

/-- Cohomology of the empty open vanishes in all degrees. -/
theorem ext_bot_eq_zero (n : ℕ) : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (ξ : Ext.{u} (freeSheaf (⊥ : Opens X)) F n), ξ = 0 := by
  induction n with
  | zero =>
    intro F ξ
    obtain ⟨φ, rfl⟩ := exists_mk₀ ξ
    have := sections_bot_subsingleton F
    have h : φ = 0 := (homEquivSections ⊥ F).injective (Subsingleton.elim _ _)
    rw [h, Ext.mk₀_zero]
  | succ n ih =>
    intro F ξ
    obtain ⟨η, rfl⟩ := exists_comp_injδ F ξ
    rw [ih (injQ F) η, Ext.zero_comp]

theorem ext_eq_zero_of_eq_bot {U : Opens X} (h : U = ⊥) {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    {n : ℕ} (ξ : Ext.{u} (freeSheaf U) F n) : ξ = 0 := by
  subst h; exact ext_bot_eq_zero n F ξ

theorem mk₀_sub {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f g : A ⟶ B) :
    Ext.mk₀.{u} (f - g) = Ext.mk₀ f - Ext.mk₀ g := by
  rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, ← sub_eq_add_neg]

/-- Degree `0`: if every section on `U ⊓ V` is a difference of sections on `U` and `V`, the
same holds in `H⁰`. -/
theorem ext0_diff (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X)
    (h : ∀ s : F.obj.obj (op (U ⊓ V)), ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
      s = F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b)
    (ζ : Ext.{u} (freeSheaf (U ⊓ V)) F 0) :
    ∃ (a : Ext.{u} (freeSheaf U) F 0) (b : Ext.{u} (freeSheaf V) F 0),
      ζ = res inf_le_left a - res inf_le_right b := by
  obtain ⟨φ, rfl⟩ := exists_mk₀ ζ
  obtain ⟨a, b, hab⟩ := h (homEquivSections _ F φ)
  refine ⟨Ext.mk₀ ((homEquivSections U F).symm a), Ext.mk₀ ((homEquivSections V F).symm b), ?_⟩
  rw [res_mk₀, res_mk₀, ← mk₀_sub]
  congr 1
  apply (homEquivSections _ F).injective
  rw [homEquivSections_sub, homEquivSections_map, homEquivSections_map,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab]

/-- Mayer–Vietoris step: a class on `U ⊔ V` that vanishes on `U` and on `V` is zero, provided
every class of one degree less on `U ⊓ V` is a difference of restrictions. -/
theorem mv_step (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X) (n : ℕ)
    (hsurj : ∀ ζ : Ext.{u} (freeSheaf (U ⊓ V)) F n, ∃ (a : Ext.{u} (freeSheaf U) F n)
      (b : Ext.{u} (freeSheaf V) F n), ζ = res inf_le_left a - res inf_le_right b)
    (ξ : Ext.{u} (freeSheaf (U ⊔ V)) F (n + 1)) (hU : res le_sup_left ξ = 0)
    (hV : res le_sup_right ξ = 0) : ξ = 0 := by
  let S := Opens.mayerVietorisSquare U V
  have hex := GrothendieckTopology.MayerVietorisSquare.sequence_exact.{u} S F n (n + 1) rfl
  have h2 := (ShortComplex.ab_exact_iff _).1 (hex.exact 2)
  let ξ' : Sheaf.H'.{u} F (n + 1) S.X₄ := ξ
  have e1 : (F.cohomologyPresheaf (n + 1)).map S.f₂₄.op ξ' = 0 := hU
  have e2 : (F.cohomologyPresheaf (n + 1)).map S.f₃₄.op ξ' = 0 := hV
  have hξ : S.toBiprod F (n + 1) ξ' = 0 :=
    (S.toBiprod_apply F ξ').trans ((congrArg _ (Prod.ext e1 e2)).trans (map_zero _))
  obtain ⟨ζ, hζ⟩ := h2 ξ' hξ
  obtain ⟨a, b, hab⟩ := hsurj ζ
  let a' : Sheaf.H'.{u} F n S.X₂ := a
  let b' : Sheaf.H'.{u} F n S.X₃ := b
  have h3 : S.fromBiprod F n ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨a', b'⟩) = ζ :=
    (S.fromBiprod_biprodIsoProd_inv_apply F a' b').trans hab.symm
  have h4 := ConcreteCategory.congr_hom (S.fromBiprod_δ F n (n + 1) rfl)
    ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨a', b'⟩)
  rw [ConcreteCategory.comp_apply, h3] at h4
  exact hζ.symm.trans h4

/-- The "ideal argument".  `W` is an open with a family of opens `D f ≤ W` indexed by a
commutative ring (for an affine open: the basic opens), forming a basis of `W`, with
`D (f + g) ≤ D f ⊔ D g`, `D (a * f) ≤ D f`, and such that an ideal whose `D f` cover `W` is the
unit ideal.  If Mayer–Vietoris applies in degree `n` to the pairs
`D f ⊓ D (f + g)`, `D g ⊓ D (f + g)`, then `H^{n+1}(W, F) = 0`. -/
theorem ext_eq_zero_of_ideal (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X)
    {R : Type*} [CommRing R] (D : R → Opens X) (hle : ∀ f, D f ≤ W) (hone : W ≤ D 1)
    (hzero : D 0 = ⊥) (hmul : ∀ a f, D (a * f) ≤ D f) (hadd : ∀ f g, D (f + g) ≤ D f ⊔ D g)
    (hcov : ∀ I : Ideal R, (W ≤ ⨆ f : I, D (f : R)) → I = ⊤)
    (hbasis : ∀ x ∈ W, ∀ W' : Opens X, x ∈ W' → ∃ f, x ∈ D f ∧ D f ≤ W') (n : ℕ)
    (hMV : ∀ f g, ∀ ζ : Ext.{u} (freeSheaf ((D f ⊓ D (f + g)) ⊓ (D g ⊓ D (f + g)))) F n,
      ∃ (a : Ext.{u} (freeSheaf (D f ⊓ D (f + g))) F n)
        (b : Ext.{u} (freeSheaf (D g ⊓ D (f + g))) F n),
        ζ = res inf_le_left a - res inf_le_right b)
    (ξ : Ext.{u} (freeSheaf W) F (n + 1)) : ξ = 0 := by
  let I : Ideal R :=
    { carrier := {f | res (hle f) ξ = 0}
      add_mem' := by
        intro f g hf hg
        have hf' : res (hle f) ξ = 0 := hf
        have hg' : res (hle g) ξ = 0 := hg
        have hUV : (D f ⊓ D (f + g)) ⊔ (D g ⊓ D (f + g)) ≤ W :=
          sup_le (inf_le_left.trans (hle f)) (inf_le_left.trans (hle g))
        have h0 : res hUV ξ = 0 := by
          refine mv_step F _ _ n (hMV f g) _ ?_ ?_
          · rw [res_res, ← res_res (inf_le_left : D f ⊓ D (f + g) ≤ D f) (hle f), hf', res_zero]
          · rw [res_res, ← res_res (inf_le_left : D g ⊓ D (f + g) ≤ D g) (hle g), hg', res_zero]
        have hsub : D (f + g) ≤ (D f ⊓ D (f + g)) ⊔ (D g ⊓ D (f + g)) := by
          rw [← inf_sup_right]
          exact le_inf (hadd f g) le_rfl
        change res (hle (f + g)) ξ = 0
        rw [← res_res hsub hUV, h0, res_zero]
      zero_mem' := ext_eq_zero_of_eq_bot hzero _
      smul_mem' := by
        intro a f hf
        have hf' : res (hle f) ξ = 0 := hf
        change res (hle (a * f)) ξ = 0
        rw [← res_res (hmul a f) (hle f), hf', res_zero] }
  have hI : I = ⊤ := by
    apply hcov
    intro x hx
    obtain ⟨W', hW', hxW', h0⟩ := exists_res_eq_zero n F W ξ x hx
    obtain ⟨f, hxf, hfW'⟩ := hbasis x hx W' hxW'
    have hfI : f ∈ I := by
      change res (hle f) ξ = 0
      rw [← res_res hfW' hW', h0, res_zero]
    exact Opens.mem_iSup.2 ⟨⟨f, hfI⟩, hxf⟩
  have h1 : res (hle 1) ξ = 0 := by
    have : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    exact this
  rw [← res_self ξ, ← res_res hone (hle 1), h1, res_zero]

end QHKernels.SchemeCoh
