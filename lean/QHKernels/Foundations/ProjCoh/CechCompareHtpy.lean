module

/-
Foundations/ProjCoh/CechCompareHtpy.lean — chain-level part of the comparison of the unordered and the
alternating Čech complex, continued: the projection `P` onto increasing chains and the homotopy
`H` between `P` and the identity.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `P n`: a local chain map (`bd_P`) with increasing values, the identity on increasing tuples.
* `H n`: local, `bd ∘ H + H ∘ bd = id - P` (`H_htpy`).
-/
public import QHKernels.Foundations.ProjCoh.CechCompareChain

@[expose] public section

namespace QHKernels.ProjCoh

open Finsupp

variable {J : Type} [LinearOrder J]

open scoped Classical in
/-- The projection onto increasing chains: the identity on increasing tuples; a tuple `s` that is
not increasing goes to the increasing cone, from the least entry of `s`, of `P (bd s)`. -/
noncomputable def P : (n : ℕ) → Chain J n →ₗ[ℤ] Chain J n
  | 0 => LinearMap.id
  | n + 1 => linearCombination ℤ fun s =>
      if StrictMono s then (single s 1 : Chain J (n + 1))
      else coneInc (Finset.univ.inf' Finset.univ_nonempty s) n (P n (bd n (single s 1)))

theorem P_single_pos (n : ℕ) (s : Fin n → J) (hs : StrictMono s) :
    P n (single s 1) = single s 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [P, hs]

theorem P_single_neg (n : ℕ) (s : Fin (n + 1) → J) (hs : ¬ StrictMono s) :
    P (n + 1) (single s 1) =
      coneInc (Finset.univ.inf' Finset.univ_nonempty s) n (P n (bd n (single s 1))) := by
  simp [P, hs]

theorem P_mem_Inc (n : ℕ) (z : Chain J n) : P n z ∈ Inc J n := by
  cases n with
  | zero => exact (mem_supported ℤ _).2 fun t _ => Subsingleton.strictMono t
  | succ n =>
    refine mem_of_single (P (n + 1)) (Inc J (n + 1)) (fun s => ?_) z
    by_cases hs : StrictMono s
    · rw [P_single_pos _ s hs]
      exact single_mem_supported ℤ _ hs
    · rw [P_single_neg n s hs]
      exact coneInc_mem_Inc _ _ _

theorem inf'_mem_image {n : ℕ} (s : Fin (n + 1) → J) :
    Finset.univ.inf' Finset.univ_nonempty s ∈ Finset.univ.image s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  rw [hi]
  exact Finset.mem_image_of_mem s (Finset.mem_univ i)

theorem P_local (n : ℕ) : IsLocal (P (J := J) n) := by
  induction n with
  | zero => exact fun s => single_mem_Sup s
  | succ n ih =>
    intro s
    by_cases hs : StrictMono s
    · rw [P_single_pos _ s hs]
      exact single_mem_Sup s
    · rw [P_single_neg n s hs]
      exact coneInc_mem_Sup (inf'_mem_image s) ((ih.comp (bd_local n)) s)

theorem P_eq_of_mem_Inc (n : ℕ) {z : Chain J n} (hz : z ∈ Inc J n) : P n z = z :=
  eqOn_supported {t : Fin n → J | StrictMono t} (P n) LinearMap.id
    (fun t ht => P_single_pos n t ht) hz

theorem strictMono_one (s : Fin 1 → J) : StrictMono s := Subsingleton.strictMono s

/-- `P` is a chain map. -/
theorem bd_P (n : ℕ) (z : Chain J (n + 1)) : bd n (P (n + 1) z) = P n (bd n z) := by
  induction n with
  | zero =>
    refine lin_ext_apply (bd 0 ∘ₗ P 1) (P 0 ∘ₗ bd 0) (fun s => ?_) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, P_single_pos 1 s (strictMono_one s)]
    rfl
  | succ k ih =>
    refine lin_ext_apply (bd (k + 1) ∘ₗ P (k + 2)) (P (k + 1) ∘ₗ bd (k + 1)) (fun s => ?_) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hs : StrictMono s
    · rw [P_single_pos _ s hs, P_eq_of_mem_Inc _ (bd_mem_Inc _ s hs)]
    · rw [P_single_neg _ s hs]
      have hy1 := P_mem_Inc (k + 1) (bd (k + 1) (single s 1))
      have hy2 := ((P_local (k + 1)).comp (bd_local (k + 1))) s
      rw [LinearMap.comp_apply] at hy2
      have hy : P (k + 1) (bd (k + 1) (single s 1)) ∈ supported ℤ ℤ
          {t : Fin (k + 1) → J | StrictMono t ∧
            ∀ i, Finset.univ.inf' Finset.univ_nonempty s ≤ t i} := by
        refine (mem_supported ℤ _).2 fun t ht => ⟨(mem_supported ℤ _).1 hy1 ht, fun i => ?_⟩
        obtain ⟨i', _, hi'⟩ := Finset.mem_image.1 ((mem_supported ℤ _).1 hy2 ht i)
        rw [← hi']
        exact Finset.inf'_le s (Finset.mem_univ i')
      have h := coneInc_htpy _ k hy
      rw [ih, bd_bd_apply, map_zero, map_zero, add_zero] at h
      exact h

/-- The homotopy between `P` and the identity. -/
noncomputable def H : (n : ℕ) → Chain J n →ₗ[ℤ] Chain J (n + 1)
  | 0 => 0
  | n + 1 => linearCombination ℤ fun s =>
      cone (s 0) (n + 1) (single s 1 - P (n + 1) (single s 1) - H n (bd n (single s 1)))

theorem H_single (n : ℕ) (s : Fin (n + 1) → J) :
    H (n + 1) (single s 1) =
      cone (s 0) (n + 1) (single s 1 - P (n + 1) (single s 1) - H n (bd n (single s 1))) := by
  simp [H]

theorem H_local (n : ℕ) : IsLocal (H (J := J) n) := by
  induction n with
  | zero => exact fun s => Submodule.zero_mem _
  | succ n ih =>
    intro s
    rw [H_single]
    refine cone_mem_Sup (Finset.mem_image_of_mem s (Finset.mem_univ 0)) ?_
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (single_mem_Sup s) (P_local _ s))
      ((ih.comp (bd_local n)) s)

/-- `bd ∘ H + H ∘ bd = id - P` (in positive degrees). -/
theorem H_htpy (n : ℕ) (z : Chain J (n + 1)) :
    bd (n + 1) (H (n + 1) z) + H n (bd n z) = z - P (n + 1) z := by
  induction n with
  | zero =>
    refine lin_ext_apply (bd 1 ∘ₗ H 1 + H 0 ∘ₗ bd 0) (LinearMap.id - P 1) (fun s => ?_) z
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, H_single, P_single_pos 1 s (strictMono_one s)]
    simp [H]
  | succ k ih =>
    refine lin_ext_apply (bd (k + 2) ∘ₗ H (k + 2) + H (k + 1) ∘ₗ bd (k + 1))
      (LinearMap.id - P (k + 2)) (fun s => ?_) z
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, H_single]
    have h1 := bd_cone_succ (s 0) (k + 1)
      (single s 1 - P (k + 2) (single s 1) - H (k + 1) (bd (k + 1) (single s 1)))
    have h2 := ih (bd (k + 1) (single s 1))
    rw [bd_bd_apply, map_zero, add_zero] at h2
    have h3 : bd (k + 1)
        (single s 1 - P (k + 2) (single s 1) - H (k + 1) (bd (k + 1) (single s 1))) = 0 := by
      rw [map_sub, map_sub, bd_P, h2]
      abel
    rw [h3, map_zero, add_zero] at h1
    refine (congrArg (· + H (k + 1) (bd (k + 1) (single s 1))) h1).trans ?_
    abel

end QHKernels.ProjCoh

end
