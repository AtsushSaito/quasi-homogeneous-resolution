module

/-
TopForms/StepRoot/StepRootContract.lean — contraction and wedge on the exterior powers of a module
`E` with a linear form `s : E → S` and a vector `u`; used for Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md (`Spec.ReesRootTopForm`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `contr s n : ⋀^{n+1} E → ⋀^n E`, `v_0 ∧ … ∧ v_n ↦ Σ_i (-1)^i s(v_i) v_0 ∧ … (omit i) … ∧ v_n`.
* `wedgeL u n : ⋀^n E → ⋀^{n+1} E`, `ω ↦ u ∧ ω`.
* `projU s u = id - s(·) u`.
* `contr_wedgeL_succ`: `contr (u ∧ η) = s(u) η - u ∧ contr η`.
* `wedgeL_map_projU`: `u ∧ ⋀^n(π) ω = u ∧ ω`;  `map_projU_wedgeL`: `⋀^{n+1}(π)(u ∧ ω) = 0`;
  `contr_wedgeL`: `contr (u ∧ ω) = ⋀^n(π) ω` when `s u = 1`.
* `alt_snoc`: an alternating map at `(v, u)` is `(-1)^n` times its value at `(u, v)`.
-/
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace QHKernels.RationalOmega4

noncomputable section

variable {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E]
  {N : Type*} [AddCommGroup N] [Module S N]

/-! ### Alternating maps -/

theorem alt_cons_smul_self {n : ℕ} (f : E [⋀^Fin (n + 1)]→ₗ[S] N) (u : E) (w : Fin n → E)
    (j : Fin n) (c : S) (h : w j = c • u) : f (Fin.cons u w) = 0 := by
  have e : (Fin.cons u w : Fin (n + 1) → E) =
      Function.update (Fin.cons u w) j.succ (c • u) := by
    rw [Function.eq_update_iff]
    exact ⟨by rw [Fin.cons_succ, h], fun _ _ => rfl⟩
  rw [e, f.map_update_smul]
  rw [f.map_eq_zero_of_eq (i := 0) (j := j.succ) _
    (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (Fin.succ_ne_zero j).symm,
    smul_zero]

theorem alt_cons_sub {n : ℕ} (f : E [⋀^Fin (n + 1)]→ₗ[S] N) (u : E) (v : Fin n → E)
    (c : Fin n → S) : f (Fin.cons u fun i => v i - c i • u) = f (Fin.cons u v) := by
  classical
  have key : ∀ T : Finset (Fin n),
      f (Fin.cons u fun i => if i ∈ T then v i - c i • u else v i) = f (Fin.cons u v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have e : (fun i => if i ∈ insert a T then v i - c i • u else v i) =
          Function.update (fun i => if i ∈ T then v i - c i • u else v i) a (v a - c a • u) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [Finset.mem_insert, hi]
      rw [e, Fin.cons_update, f.map_update_sub, f.map_update_smul]
      have h0 : f (Function.update
          (Fin.cons u fun i => if i ∈ T then v i - c i • u else v i) a.succ u) = 0 :=
        f.map_eq_zero_of_eq (i := 0) (j := a.succ) _
          (by simp [Function.update_of_ne (Fin.succ_ne_zero a).symm]) (Fin.succ_ne_zero a).symm
      rw [h0, smul_zero, sub_zero, ← Fin.cons_update]
      have e2 : Function.update (fun i => if i ∈ T then v i - c i • u else v i) a (v a) =
          fun i => if i ∈ T then v i - c i • u else v i := by
        rw [Function.update_eq_iff]
        exact ⟨by simp [ha], fun _ _ => rfl⟩
      rw [e2, ih]
  simpa using key Finset.univ

theorem alt_snoc {n : ℕ} (f : E [⋀^Fin (n + 1)]→ₗ[S] N) (u : E) (v : Fin n → E) :
    f (Fin.snoc v u) = (-1 : ℤ) ^ n • f (Fin.cons u v) := by
  have e : (Fin.snoc v u : Fin (n + 1) → E) = (Fin.cons u v : Fin (n + 1) → E) ∘ finRotate _ :=
    Fin.snoc_eq_cons_rotate _ _
  rw [e, f.map_perm, sign_finRotate]
  simp [Units.smul_def]

/-! ### Contraction and wedge -/

/-- The contraction with a linear form, as an alternating map. -/
def contrAlt (s : E →ₗ[S] S) (n : ℕ) : E [⋀^Fin (n + 1)]→ₗ[S] ⋀[S]^n E :=
  AlternatingMap.alternatizeUncurryFin (s.smulRight (exteriorPower.ιMulti S n))

/-- The contraction with a linear form: `⋀^{n+1} E → ⋀^n E`. -/
def contr (s : E →ₗ[S] S) (n : ℕ) : ⋀[S]^(n + 1) E →ₗ[S] ⋀[S]^n E :=
  exteriorPower.alternatingMapLinearEquiv (contrAlt s n)

theorem contr_ιMulti (s : E →ₗ[S] S) (n : ℕ) (v : Fin (n + 1) → E) :
    contr s n (exteriorPower.ιMulti S (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (s (v i) • exteriorPower.ιMulti S n (i.removeNth v)) := by
  rw [contr, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, contrAlt,
    AlternatingMap.alternatizeUncurryFin_apply]
  rfl

/-- `ω ↦ u ∧ ω`: `⋀^n E → ⋀^{n+1} E`. -/
def wedgeL (u : E) (n : ℕ) : ⋀[S]^n E →ₗ[S] ⋀[S]^(n + 1) E :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti S (n + 1)).curryLeft u)

theorem wedgeL_ιMulti (u : E) (n : ℕ) (v : Fin n → E) :
    wedgeL u n (exteriorPower.ιMulti S n v) = exteriorPower.ιMulti S (n + 1) (Fin.cons u v) := by
  rw [wedgeL, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- `π = id - s(·) u`. -/
def projU (s : E →ₗ[S] S) (u : E) : E →ₗ[S] E := LinearMap.id - s.smulRight u

theorem projU_apply (s : E →ₗ[S] S) (u : E) (v : E) : projU s u v = v - s v • u := rfl

theorem projU_self (s : E →ₗ[S] S) (u : E) (hu : s u = 1) : projU s u u = 0 := by
  rw [projU_apply, hu, one_smul, sub_self]

theorem apply_projU (s : E →ₗ[S] S) (u : E) (hu : s u = 1) (v : E) : s (projU s u v) = 0 := by
  rw [projU_apply, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]

theorem removeNth_succ_cons {α : Type*} {n : ℕ} (j : Fin (n + 1)) (u : α) (v : Fin (n + 1) → α) :
    j.succ.removeNth (Fin.cons u v : Fin (n + 2) → α) = Fin.cons u (j.removeNth v) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply]

/-- `contr (u ∧ η) = s(u) η - u ∧ contr η`. -/
theorem contr_wedgeL_succ (s : E →ₗ[S] S) (u : E) (n : ℕ) (η : ⋀[S]^(n + 1) E) :
    contr s (n + 1) (wedgeL u (n + 1) η) = s u • η - wedgeL u n (contr s n η) := by
  have h : (contr s (n + 1)) ∘ₗ (wedgeL u (n + 1)) =
      s u • LinearMap.id - (wedgeL u n) ∘ₗ (contr s n) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change contr s (n + 1) (wedgeL u (n + 1) (exteriorPower.ιMulti S (n + 1) v)) =
      s u • exteriorPower.ιMulti S (n + 1) v -
        wedgeL u n (contr s n (exteriorPower.ιMulti S (n + 1) v))
    rw [wedgeL_ιMulti, contr_ιMulti, contr_ιMulti, Fin.sum_univ_succ, map_sum]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
      Fin.tail_cons, removeNth_succ_cons, Fin.val_succ, map_smul, map_zsmul, wedgeL_ιMulti]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
  exact LinearMap.congr_fun h η

theorem wedgeL_map_projU (s : E →ₗ[S] S) (u : E) (n : ℕ) (ω : ⋀[S]^n E) :
    wedgeL u n (exteriorPower.map n (projU s u) ω) = wedgeL u n ω := by
  have h : (wedgeL u n) ∘ₗ (exteriorPower.map n (projU s u)) = wedgeL u n := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change wedgeL u n (exteriorPower.map n (projU s u) (exteriorPower.ιMulti S n v)) =
      wedgeL u n (exteriorPower.ιMulti S n v)
    rw [exteriorPower.map_apply_ιMulti, wedgeL_ιMulti, wedgeL_ιMulti]
    exact alt_cons_sub _ u v fun i => s (v i)
  exact LinearMap.congr_fun h ω

theorem map_projU_wedgeL (s : E →ₗ[S] S) (u : E) (hu : s u = 1) (n : ℕ) (ω : ⋀[S]^n E) :
    exteriorPower.map (n + 1) (projU s u) (wedgeL u n ω) = 0 := by
  have h : (exteriorPower.map (n + 1) (projU s u)) ∘ₗ (wedgeL u n) = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change exteriorPower.map (n + 1) (projU s u) (wedgeL u n (exteriorPower.ιMulti S n v)) = 0
    rw [wedgeL_ιMulti, exteriorPower.map_apply_ιMulti]
    exact (exteriorPower.ιMulti S (n + 1)).map_coord_zero 0
      (by simp only [Function.comp_apply, Fin.cons_zero]; exact projU_self s u hu)
  exact LinearMap.congr_fun h ω

/-- `contr (u ∧ ω) = ⋀^n(π) ω` when `s u = 1`. -/
theorem contr_wedgeL (s : E →ₗ[S] S) (u : E) (hu : s u = 1) (n : ℕ) (ω : ⋀[S]^n E) :
    contr s n (wedgeL u n ω) = exteriorPower.map n (projU s u) ω := by
  rw [← wedgeL_map_projU s u n ω]
  have h : (contr s n) ∘ₗ (wedgeL u n) ∘ₗ (exteriorPower.map n (projU s u)) =
      exteriorPower.map n (projU s u) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change contr s n (wedgeL u n (exteriorPower.map n (projU s u) (exteriorPower.ιMulti S n v))) =
      exteriorPower.map n (projU s u) (exteriorPower.ιMulti S n v)
    rw [exteriorPower.map_apply_ιMulti, wedgeL_ιMulti, contr_ιMulti, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
      Fin.tail_cons, hu, Function.comp_apply, apply_projU s u hu, zero_smul, smul_zero,
      Finset.sum_const_zero, add_zero]
  exact LinearMap.congr_fun h ω

/-- If `⋀^{n+1}(π) = 0` then every `η ∈ ⋀^{n+1} E` is `u ∧ contr η`. -/
theorem eq_wedgeL_contr (s : E →ₗ[S] S) (u : E) (hu : s u = 1) (n : ℕ) (η : ⋀[S]^(n + 1) E)
    (h : exteriorPower.map (n + 1) (projU s u) η = 0) : η = wedgeL u n (contr s n η) := by
  have h1 := contr_wedgeL_succ s u n η
  rw [contr_wedgeL s u hu, h, hu, one_smul] at h1
  exact (sub_eq_zero.mp h1.symm)

end

end QHKernels.RationalOmega4

end
