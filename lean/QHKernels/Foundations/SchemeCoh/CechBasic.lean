module

/-
Foundations/SchemeCoh/CechBasic.lean — work package A1/A2 of lean/PLAN-rationality.md (elementary part):
the unordered Čech cochains `Spec.sheafCechD` of an abelian presheaf: restriction maps,
`d ∘ d = 0`, additivity, functoriality in the presheaf.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.SchemeCoh
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec CategoryTheory TopologicalSpace Opposite

universe u w

variable {X : TopCat.{u}}

/-- The intersection `⋂ₖ U (s k)`. -/
abbrev cechOpen {ι : Type w} (U : ι → Opens X) {p : ℕ} (s : Fin p → ι) : Opens X := ⨅ k, U (s k)

/-- Restriction of sections, as an additive map. -/
noncomputable def rs (P : TopCat.Presheaf AddCommGrpCat.{u} X) {V W : Opens X} (h : V ≤ W) :
    P.obj (op W) →+ P.obj (op V) :=
  (P.map (homOfLE h).op).hom

section

variable (P : TopCat.Presheaf AddCommGrpCat.{u} X)

theorem rs_rs {V₁ V₂ V₃ : Opens X} (h₁ : V₁ ≤ V₂) (h₂ : V₂ ≤ V₃) (a : P.obj (op V₃)) :
    rs P h₁ (rs P h₂ a) = rs P (h₁.trans h₂) a := by
  have h : P.map (homOfLE h₂).op ≫ P.map (homOfLE h₁).op = P.map (homOfLE (h₁.trans h₂)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom a) h

theorem rs_self {V : Opens X} (a : P.obj (op V)) : rs P le_rfl a = a := by
  have h : P.map (homOfLE (le_refl V)).op = 𝟙 _ := P.map_id _
  exact congrArg (fun φ => φ.hom a) h

variable {ι : Type w} (U : ι → Opens X)

theorem face_le {p : ℕ} (t : Fin (p + 1) → ι) (j : Fin (p + 1)) :
    cechOpen U t ≤ cechOpen U (t ∘ j.succAbove) :=
  le_iInf fun k => iInf_le (fun k => U (t k)) (j.succAbove k)

theorem sheafCechD_apply {p : ℕ} (c : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s)))
    (t : Fin (p + 2) → ι) :
    sheafCechD P U c t =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • rs P (face_le U t j) (c (t ∘ j.succAbove)) :=
  rfl

theorem rs_congr {p : ℕ} {s s' : Fin p → ι} (e : s = s')
    (c : ∀ s : Fin p → ι, P.obj (op (cechOpen U s))) {V : Opens X} (h : V ≤ cechOpen U s)
    (h' : V ≤ cechOpen U s') : rs P h (c s) = rs P h' (c s') := by
  subst e; rfl

theorem sheafCechD_sub {p : ℕ} (c c' : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))) :
    sheafCechD P U (fun s => c s - c' s) = fun t => sheafCechD P U c t - sheafCechD P U c' t := by
  funext t
  simp only [sheafCechD_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

theorem sheafCechD_zero {p : ℕ} :
    sheafCechD P U (0 : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))) = 0 := by
  funext t
  simp only [sheafCechD_apply, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]

theorem neg_one_pow_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (-1 : ℤ) ^ ((i.succAbove j : Fin (n + 2)) : ℕ) * (-1) ^ ((j.predAbove i : Fin (n + 1)) : ℕ) =
      -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) := by
  rcases lt_or_ge j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨i - 1, by
      have : (j : ℕ) < i := h
      omega⟩
    simp only [Fin.val_castSucc, Fin.val_pred, hm, Nat.add_sub_cancel, pow_succ]
    ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
    ring

/-- `d ∘ d = 0`. -/
theorem sheafCechD_comp {p : ℕ} (c : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))) :
    sheafCechD P U (sheafCechD P U c) = 0 := by
  funext u
  have hle : ∀ a : Fin (p + 3) × Fin (p + 2),
      cechOpen U u ≤ cechOpen U ((u ∘ a.1.succAbove) ∘ a.2.succAbove) :=
    fun a => (face_le U u a.1).trans (face_le U _ a.2)
  have h1 : sheafCechD P U (sheafCechD P U c) u = ∑ a : Fin (p + 3) × Fin (p + 2),
      ((-1 : ℤ) ^ (a.1 : ℕ) * (-1) ^ (a.2 : ℕ)) •
        rs P (hle a) (c ((u ∘ a.1.succAbove) ∘ a.2.succAbove)) := by
    rw [Fintype.sum_prod_type]
    simp only [sheafCechD_apply, map_sum, map_zsmul, rs_rs, Finset.smul_sum, smul_smul]
  rw [h1]
  refine Finset.sum_involution (fun a _ => (a.1.succAbove a.2, a.2.predAbove a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    have e : (u ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (u ∘ i.succAbove) ∘ j.succAbove := by
      funext k
      simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    dsimp only
    rw [rs_congr P U e c (hle (i.succAbove j, j.predAbove i)) (hle (i, j)), neg_one_pow_swap,
      neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · intro a _
    exact Finset.mem_univ _
  · rintro ⟨i, j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

end

section Map

variable {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (τ : P ⟶ Q) {ι : Type w} (U : ι → Opens X)

/-- The map induced on cochains by a morphism of presheaves. -/
noncomputable def mapC {p : ℕ} (c : ∀ s : Fin p → ι, P.obj (op (cechOpen U s))) :
    ∀ s : Fin p → ι, Q.obj (op (cechOpen U s)) :=
  fun s => (τ.app (op (cechOpen U s))).hom (c s)

theorem app_rs {V W : Opens X} (h : V ≤ W) (a : P.obj (op W)) :
    (τ.app (op V)).hom (rs P h a) = rs Q h ((τ.app (op W)).hom a) := by
  have h' := τ.naturality (homOfLE h).op
  exact congrArg (fun φ => φ.hom a) h'

theorem sheafCechD_mapC {p : ℕ} (c : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))) :
    sheafCechD Q U (mapC τ U c) = mapC τ U (sheafCechD P U c) := by
  funext t
  simp only [sheafCechD_apply, mapC, map_sum, map_zsmul, app_rs]

end Map

end QHKernels.SchemeCoh
