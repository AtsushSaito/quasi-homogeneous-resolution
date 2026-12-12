module

/-
Foundations/SchemeCoh/Affine.lean — work package A6 of lean/PLAN-rationality.md: vanishing of the higher
cohomology (`Sheaf.H'`) of the structure sheaf on affine opens of a scheme, and of every module
whose sections extend from basic opens up to powers (`Spec.SectionsExtend`).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Proof: `ext_eq_zero_of_ideal` (Foundations/SchemeCoh/Vanishing.lean) with `D f = X.basicOpen f`, by induction
on the degree.  The degree-`0` Mayer–Vietoris surjectivity `M(D f) × M(D g) → M(D (f g))` on an
affine open where `f + g` is a unit is `mv_surj_of_sectionsExtend`.
NOT done here: `Spec.AffineVanishing` for Mathlib's `IsQuasicoherent` (missing:
`IsQuasicoherent → SectionsExtend`, i.e. the restriction of a quasi-coherent module to an affine
open is `tilde`, transported along `IsAffineOpen.fromSpec`).
-/

public import QHKernels.Spec.SchemeCoh
public import QHKernels.Foundations.SchemeCoh.Vanishing

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Abelian

universe u

variable {X : Scheme.{u}}

/-- `H^i(U, M) = 0` from the vanishing of all `Ext` classes. -/
theorem cohomologyVanishesOn_of_ext (M : X.Modules) (i : ℕ) (U : X.Opens)
    (h : ∀ ξ : Ext.{u} (freeSheaf (X := X.carrier) U) (abSheaf M) i, ξ = 0) :
    CohomologyVanishesOn M i U := by
  have : Subsingleton (Sheaf.H'.{u} (abSheaf M) i U) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Affine vanishing for an abelian sheaf on a scheme for which Mayer–Vietoris is surjective in
degree `0` on pairs of basic opens of affine opens. -/
theorem ext_eq_zero_of_affine (F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier)
    (hF : ∀ (W : X.Opens), IsAffineOpen W → ∀ (f g : Γ(X, W))
      (s : F.obj.obj (op ((X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓
        (X.basicOpen g ⊓ X.basicOpen (f + g))))),
      ∃ (a : F.obj.obj (op (X.basicOpen f ⊓ X.basicOpen (f + g))))
        (b : F.obj.obj (op (X.basicOpen g ⊓ X.basicOpen (f + g)))),
        s = F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b)
    (n : ℕ) : ∀ (W : X.Opens), IsAffineOpen W →
      ∀ ξ : Ext.{u} (freeSheaf (X := X.carrier) W) F (n + 1), ξ = 0 := by
  induction n with
  | zero =>
    intro W hW ξ
    refine ext_eq_zero_of_ideal F W (fun f : Γ(X, W) => X.basicOpen f) (fun f => X.basicOpen_le f)
      (X.basicOpen_of_isUnit isUnit_one).ge (X.basicOpen_zero W)
      (fun a f => (X.basicOpen_mul a f).le.trans inf_le_right) (fun f g => X.basicOpen_add_le f g)
      (fun I hI => ?_) (fun x hx W' hxW' => ?_) 0 (fun f g ζ => ?_) ξ
    · have := hW.self_le_iSup_basicOpen_iff (s := (I : Set Γ(X, W))) |>.1 hI
      rwa [Ideal.span_eq] at this
    · obtain ⟨f, hf₁, hf₂⟩ := hW.exists_basicOpen_le (V := W') ⟨x, hxW'⟩ hx
      exact ⟨f, hf₂, hf₁⟩
    · exact ext0_diff F _ _ (hF W hW f g) ζ
  | succ n ih =>
    intro W hW ξ
    refine ext_eq_zero_of_ideal F W (fun f : Γ(X, W) => X.basicOpen f) (fun f => X.basicOpen_le f)
      (X.basicOpen_of_isUnit isUnit_one).ge (X.basicOpen_zero W)
      (fun a f => (X.basicOpen_mul a f).le.trans inf_le_right) (fun f g => X.basicOpen_add_le f g)
      (fun I hI => ?_) (fun x hx W' hxW' => ?_) (n + 1) (fun f g ζ => ?_) ξ
    · have := hW.self_le_iSup_basicOpen_iff (s := (I : Set Γ(X, W))) |>.1 hI
      rwa [Ideal.span_eq] at this
    · obtain ⟨f, hf₁, hf₂⟩ := hW.exists_basicOpen_le (V := W') ⟨x, hxW'⟩ hx
      exact ⟨f, hf₂, hf₁⟩
    · have haff : IsAffineOpen ((X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓
          (X.basicOpen g ⊓ X.basicOpen (f + g))) := by
        rw [← X.basicOpen_mul, ← X.basicOpen_mul, ← X.basicOpen_mul]
        exact hW.basicOpen _
      refine ⟨0, 0, ?_⟩
      rw [ih _ haff ζ, res_zero, res_zero, sub_zero]

section Extend

variable (M : X.Modules)

theorem mres_mres {A B C : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ C) (t : Γ(M, C)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op t) =
      M.presheaf.map (homOfLE (h₁.trans h₂)).op t := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem rres_rres {A B C : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ C) (r : Γ(X, C)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op r) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op r := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem sectionsExtend_eq (hE : SectionsExtend M) {W : X.Opens} (hW : IsAffineOpen W)
    (f : Γ(X, W)) (O : X.Opens) (hO : O = X.basicOpen f) (s : Γ(M, O)) :
    ∃ (n : ℕ) (t : Γ(M, W)),
      M.presheaf.map (homOfLE (hO.le.trans (X.basicOpen_le f))).op t =
        (X.presheaf.map (homOfLE (hO.le.trans (X.basicOpen_le f))).op f) ^ n • s := by
  subst hO
  exact hE W hW f s

theorem isUnit_res_of_le {W U : X.Opens} (r : Γ(X, W)) (hUW : U ≤ W) (h : U ≤ X.basicOpen r) :
    IsUnit (X.presheaf.map (homOfLE hUW).op r) := by
  have h1 := (X.toRingedSpace.isUnit_res_basicOpen r).map (X.presheaf.map (homOfLE h).op).hom
  have h2 := rres_rres h (X.basicOpen_le r) r
  exact h2 ▸ h1

/-- Degree-`0` Mayer–Vietoris surjectivity for the pair `D(f) ∩ D(f+g)`, `D(g) ∩ D(f+g)`. -/
theorem mv_surj_of_sectionsExtend (hE : SectionsExtend M) (W : X.Opens) (hW : IsAffineOpen W)
    (f g : Γ(X, W))
    (s : Γ(M, (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)))) :
    ∃ (a : Γ(M, X.basicOpen f ⊓ X.basicOpen (f + g)))
      (b : Γ(M, X.basicOpen g ⊓ X.basicOpen (f + g))),
      s = M.presheaf.map (homOfLE inf_le_left).op a - M.presheaf.map (homOfLE inf_le_right).op b := by
  have hUW : X.basicOpen f ⊓ X.basicOpen (f + g) ≤ W := inf_le_left.trans (X.basicOpen_le f)
  have hVW : X.basicOpen g ⊓ X.basicOpen (f + g) ≤ W := inf_le_left.trans (X.basicOpen_le g)
  have hUaff : IsAffineOpen (X.basicOpen f ⊓ X.basicOpen (f + g)) := by
    rw [← X.basicOpen_mul]; exact hW.basicOpen _
  have hVaff : IsAffineOpen (X.basicOpen g ⊓ X.basicOpen (f + g)) := by
    rw [← X.basicOpen_mul]; exact hW.basicOpen _
  have hO₁ : (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)) =
      X.basicOpen (X.presheaf.map (homOfLE hUW).op g) := by
    rw [X.basicOpen_res]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  have hO₂ : (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)) =
      X.basicOpen (X.presheaf.map (homOfLE hVW).op f) := by
    rw [X.basicOpen_res]
    exact le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_left))
      (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_right)) inf_le_left)
  obtain ⟨n, a₀, ha₀⟩ := sectionsExtend_eq M hE hUaff _ _ hO₁ s
  obtain ⟨m, b₀, hb₀⟩ := sectionsExtend_eq M hE hVaff _ _ hO₂ s
  rw [rres_rres] at ha₀ hb₀
  obtain ⟨x, y, hxy⟩ : ∃ x y : Γ(X, W), x * f ^ m + y * g ^ n = (f + g) ^ (m + n) :=
    Ideal.mem_span_pair.1 (Ideal.add_pow_mem_of_pow_mem_of_le _
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) (Nat.le_succ _))
  obtain ⟨uU, huU⟩ := (isUnit_res_of_le (f + g) hUW inf_le_right).exists_left_inv
  obtain ⟨uV, huV⟩ := (isUnit_res_of_le (f + g) hVW inf_le_right).exists_left_inv
  have hv1 := congrArg (X.presheaf.map (homOfLE (inf_le_left :
    (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)) ≤ _)).op) huU
  have hv2 := congrArg (X.presheaf.map (homOfLE (inf_le_right :
    (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)) ≤ _)).op) huV
  rw [map_mul, rres_rres, map_one] at hv1 hv2
  have hvv := left_inv_eq_right_inv hv2 ((mul_comm _ _).trans hv1)
  have hxy' := congrArg (X.presheaf.map (homOfLE (inf_le_left.trans hUW :
    (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓ (X.basicOpen g ⊓ X.basicOpen (f + g)) ≤ W)).op) hxy
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow] at hxy'
  refine ⟨(uU ^ (m + n) * X.presheaf.map (homOfLE hUW).op y) • a₀,
    -((uV ^ (m + n) * X.presheaf.map (homOfLE hVW).op x) • b₀), ?_⟩
  rw [map_neg, sub_neg_eq_add, M.map_smul, M.map_smul, map_mul, map_mul, map_pow, map_pow,
    rres_rres, rres_rres, ha₀, hb₀, smul_smul, smul_smul, ← add_smul, hvv]
  have h1 := congrArg (· ^ (m + n)) hv1
  simp only [one_pow, mul_pow] at h1
  rw [← hxy'] at h1
  refine (one_smul Γ(X, (X.basicOpen f ⊓ X.basicOpen (f + g)) ⊓
    (X.basicOpen g ⊓ X.basicOpen (f + g))) s).symm.trans ?_
  congr 1
  rw [← h1]
  ring

/-- Work package A6 (engine): affine vanishing for modules whose sections extend. -/
theorem affineVanishingOfSectionsExtend : AffineVanishingOfSectionsExtend.{u} := by
  intro X M hE U hU i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  exact cohomologyVanishesOn_of_ext M (n + 1) U
    (ext_eq_zero_of_affine (abSheaf M) (fun W hW f g s => mv_surj_of_sectionsExtend M hE W hW f g s)
      n U hU)

/-- Sections of the structure sheaf extend from basic opens of affine opens, up to powers. -/
theorem sectionsExtend_structureModule (X : Scheme.{u}) : SectionsExtend (structureModule X) := by
  intro W hW f s
  have := hW.isLocalization_basicOpen f
  let s' : Γ(X, X.basicOpen f) := s
  obtain ⟨n, t, h⟩ := IsLocalization.Away.surj f (S := Γ(X, X.basicOpen f)) s'
  exact ⟨n, t, h.symm.trans (mul_comm _ _)⟩

/-- Work package A6 for the structure sheaf: `H^i(U, O_X) = 0` for `U` affine, `i > 0`. -/
theorem affineVanishingStructure : AffineVanishingStructure.{u} := fun X U hU i hi =>
  affineVanishingOfSectionsExtend X (structureModule X) (sectionsExtend_structureModule X) U hU i hi

end Extend

end QHKernels.SchemeCoh
