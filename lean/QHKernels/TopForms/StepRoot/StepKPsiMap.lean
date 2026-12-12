module

/-
TopForms/StepRoot/StepKPsiMap.lean — generic part of the map `ψτ = (·) ∧ dτ` of Lemma K-ω
(docs/notes-ja/rationality-route-c-2026-12-10.md §5.3; `Spec.ReesOmegaPsiDegreeZero`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

For `k`-algebras `C → B`:
* `topPull n : ⋀^n Ω_{C/k} → ⋀^n Ω_{B/k}`, the pull-back of forms (`C`-linear);
* `top_induction`: `⋀^n Ω_{C/k}` is generated as a group by the `a · db_1 ∧ … ∧ db_n`;
* `psiT u d : ⋀^d Ω_{C/k} → ⋀^{d+1} Ω_{B/k}`, `a · db_1 ∧ … ∧ db_d ↦ a · db_1 ∧ … ∧ db_d ∧ du`;
* `contr_psiT`: for a linear form `s` on `Ω_{B/k}` vanishing on the `d(c)`, `c ∈ C`:
  `contr s (ψ η) = ± s(du) · pull η`;
* `psiT_injective`: `ψ` is injective if moreover `C → B` has a retraction `B → C` mapping
  `s(du)` to a unit.
-/
public import QHKernels.TopForms.StepRoot.StepRootContract
public import QHKernels.TopForms.ProjStart.StartKaehler
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

namespace QHKernels.RationalOmega4

open KaehlerDifferential

noncomputable section

section Pull

variable (k : Type*) [CommRing k] {C B : Type*} [CommRing C] [CommRing B] [Algebra k C]
  [Algebra k B] [Algebra C B] [IsScalarTower k C B]

/-- The pull-back of forms `⋀^n Ω_{C/k} → ⋀^n Ω_{B/k}`. -/
def topPull (n : ℕ) : ⋀[C]^n Ω[C⁄k] →ₗ[C] ⋀[B]^n Ω[B⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    (QHKernels.RationalOmega3.altComp (exteriorPower.ιMulti B n) (KaehlerDifferential.map k k C B))

theorem topPull_ιMulti_D (n : ℕ) (b : Fin n → C) :
    topPull k (B := B) n (exteriorPower.ιMulti C n (fun j => D k C (b j))) =
      exteriorPower.ιMulti B n (fun j => D k B (algebraMap C B (b j))) := by
  rw [topPull, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    QHKernels.RationalOmega3.altComp_apply]
  simp only [KaehlerDifferential.map_D]

theorem topPull_smul_ιMulti (n : ℕ) (a : C) (b : Fin n → C) :
    topPull k (B := B) n (a • exteriorPower.ιMulti C n (fun j => D k C (b j))) =
      algebraMap C B a • exteriorPower.ιMulti B n (fun j => D k B (algebraMap C B (b j))) := by
  rw [map_smul, topPull_ιMulti_D, algebraMap_smul]

omit [Algebra k B] [Algebra C B] [IsScalarTower k C B] in
/-- `⋀^n Ω_{C/k}` is generated as a group by the `a · db_1 ∧ … ∧ db_n`. -/
theorem top_induction (n : ℕ) {P : ⋀[C]^n Ω[C⁄k] → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (a : C) (b : Fin n → C), P (a • exteriorPower.ιMulti C n (fun j => D k C (b j))))
    (x : ⋀[C]^n Ω[C⁄k]) : P x := by
  have hs := exteriorPower.ιMulti_span_of_span C n Ω[C⁄k]
    (KaehlerDifferential.span_range_derivation k C)
  have hx : x ∈ Submodule.span C
      (exteriorPower.ιMulti C n '' {a : Fin n → Ω[C⁄k] | Set.range a ⊆ Set.range (D k C)}) :=
    hs ▸ Submodule.mem_top
  have key : ∀ a : C, P (a • x) := by
    refine Submodule.span_induction (p := fun x _ => ∀ a : C, P (a • x)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, hv, rfl⟩ a
      choose b hb using fun j => hv ⟨j, rfl⟩
      have e : v = fun j => D k C (b j) := funext fun j => (hb j).symm
      rw [e]
      exact hgen a b
    · intro a
      rw [smul_zero]
      exact h0
    · intro x y _ _ hx hy a
      rw [smul_add]
      exact hadd _ _ (hx a) (hy a)
    · intro c x _ hx a
      rw [smul_smul]
      exact hx _
  simpa using key 1

/-- `η ↦ η ∧ du` (`du` in the last place). -/
def psiT (u : B) (d : ℕ) : ⋀[C]^d Ω[C⁄k] →+ ⋀[B]^(d + 1) Ω[B⁄k] :=
  ((-1 : ℤ) ^ d • (wedgeL (D k B u) d).toAddMonoidHom).comp (topPull k (B := B) d).toAddMonoidHom

theorem psiT_apply (u : B) (d : ℕ) (η : ⋀[C]^d Ω[C⁄k]) :
    psiT k u d η = (-1 : ℤ) ^ d • wedgeL (D k B u) d (topPull k (B := B) d η) := rfl

theorem psiT_smul (u : B) (d : ℕ) (c : C) (η : ⋀[C]^d Ω[C⁄k]) :
    psiT k u d (c • η) = algebraMap C B c • psiT k u d η := by
  rw [psiT_apply, psiT_apply, map_smul, ← algebraMap_smul B c (topPull k (B := B) d η), map_smul,
    smul_comm]

theorem psiT_smul_ιMulti (u : B) (d : ℕ) (a : C) (b : Fin d → C) :
    psiT k u d (a • exteriorPower.ιMulti C d (fun j => D k C (b j))) =
      algebraMap C B a • exteriorPower.ιMulti B (d + 1) (fun j =>
        D k B (Fin.lastCases u (fun i => algebraMap C B (b i)) j)) := by
  have hsnoc : (fun j => D k B (Fin.lastCases u (fun i => algebraMap C B (b i)) j)) =
      (Fin.snoc (fun j => D k B (algebraMap C B (b j))) (D k B u) : Fin (d + 1) → Ω[B⁄k]) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  rw [psiT_apply, topPull_smul_ιMulti, map_smul, wedgeL_ιMulti, hsnoc, alt_snoc, smul_comm]

/-- See the file header. -/
theorem contr_psiT (s : Ω[B⁄k] →ₗ[B] B) (hs : ∀ c : C, s (D k B (algebraMap C B c)) = 0)
    (u : B) (d : ℕ) (η : ⋀[C]^d Ω[C⁄k]) :
    contr s d (psiT k u d η) = (-1 : ℤ) ^ d • (s (D k B u) • topPull k (B := B) d η) := by
  induction η using top_induction k d with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add, smul_add]
  | hgen a b =>
    have h0 : ∀ i : Fin d, s ((Fin.cons (D k B u) (fun j => D k B (algebraMap C B (b j))) :
        Fin (d + 1) → Ω[B⁄k]) i.succ) = 0 := fun i => by
      rw [Fin.cons_succ]
      exact hs _
    rw [psiT_apply, topPull_smul_ιMulti, map_zsmul, map_smul, wedgeL_ιMulti, map_smul,
      contr_ιMulti, Fin.sum_univ_succ]
    simp only [h0, zero_smul, smul_zero, Finset.sum_const_zero, add_zero, Fin.cons_zero,
      Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons]
    rw [smul_comm (algebraMap C B a)]

end Pull

section Retract

variable (k : Type*) [CommRing k] {C B : Type*} [CommRing C] [CommRing B] [Algebra k C]
  [Algebra k B] [Algebra C B] [IsScalarTower k C B] [Algebra B C] [IsScalarTower k B C]

theorem topPull_topPull (h : ∀ c : C, algebraMap B C (algebraMap C B c) = c) (n : ℕ)
    (η : ⋀[C]^n Ω[C⁄k]) : topPull k (C := B) (B := C) n (topPull k (C := C) (B := B) n η) = η := by
  induction η using top_induction k n with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hgen a b =>
    rw [topPull_smul_ιMulti, topPull_smul_ιMulti]
    simp only [h]

/-- See the file header. -/
theorem psiT_injective (h : ∀ c : C, algebraMap B C (algebraMap C B c) = c)
    (s : Ω[B⁄k] →ₗ[B] B) (hs : ∀ c : C, s (D k B (algebraMap C B c)) = 0) (u : B)
    (hu : IsUnit (algebraMap B C (s (D k B u)))) (d : ℕ) :
    Function.Injective (psiT k (C := C) u d) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  have h1 := contr_psiT k s hs u d η
  rw [hη, map_zero] at h1
  have h2 : s (D k B u) • topPull k (B := B) d η = 0 := by
    rcases neg_one_pow_eq_or ℤ d with e | e
    · rw [e, one_smul] at h1
      exact h1.symm
    · rw [e, neg_smul, one_smul, eq_comm, neg_eq_zero] at h1
      exact h1
  have h3 := congrArg (topPull k (C := B) (B := C) d) h2
  rw [map_smul, topPull_topPull k h, map_zero, ← algebraMap_smul C (s (D k B u)) η] at h3
  exact (hu.smul_eq_zero).mp h3

end Retract

end

end QHKernels.RationalOmega4

end
