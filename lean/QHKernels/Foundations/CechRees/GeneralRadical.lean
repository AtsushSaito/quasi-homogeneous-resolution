module

/-
Foundations/CechRees/GeneralRadical.lean — one step of "exactness of the Čech complex depends only on the
radical of the ideal" (T1-b of docs/notes-ja/rationality-route-c-2026-12-10.md), ambient form:
target `ambCechInsertIff`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

The complex on `U` of the family `ρ ↦ A (ρ ∪ {j₀})` is exact by the unit ideal case
(`ambCechExactOfUnitIdeal`) for the ring `A {j₀}`; then the two halves of the cone
(`ambCechInsert`, `ambCechErase`).
-/
public import QHKernels.Foundations.CechRees.General
public import QHKernels.Foundations.CechRees.GeneralCone

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe v

theorem ambCechInsertIff : AmbCechInsertIff.{v} := by
  intro K _ J _ _ U A j₀ u hj₀ hmono hmul h1 hu hsum hpole p
  classical
  let R₀ : Subring K :=
    { carrier := {z | z ∈ A {j₀}}
      mul_mem' := fun {x y} hx hy => by
        have h := hmul {j₀} {j₀} x hx y hy
        rwa [Finset.union_self] at h
      one_mem' := hmono ∅ {j₀} (Finset.empty_subset _) h1
      add_mem' := fun hx hy => AddSubgroup.add_mem _ hx hy
      zero_mem' := AddSubgroup.zero_mem _
      neg_mem' := fun hx => AddSubgroup.neg_mem _ hx }
  let u' : J → R₀ := fun i => if h : i ∈ U then ⟨u i, hu i h⟩ else 0
  have hu' : ∀ i ∈ U, ((u' i : R₀) : K) = u i := fun i hi => by
    change ((if h : i ∈ U then (⟨u i, hu i h⟩ : R₀) else 0 : R₀) : K) = u i
    rw [dite_eq_left hi]
  have hC₂ : ∀ q : ℕ, AmbCechExactOn U (fun ρ => A (insert j₀ ρ)) q := by
    refine ambCechExactOfUnitIdeal.{v, v} R₀ K J U (fun ρ => A (insert j₀ ρ)) u' ?_ ?_ ?_
    · intro r σ z hz
      have h := hmul {j₀} (insert j₀ σ) r.1 r.2 z hz
      rwa [← Finset.insert_eq, Finset.insert_idem] at h
    · refine (Ideal.eq_top_iff_one _).mpr ?_
      have h1' : (1 : R₀) = ∑ i ∈ U, u' i := by
        refine Subtype.ext ?_
        change (1 : K) = R₀.subtype (∑ i ∈ U, u' i)
        rw [map_sum]
        exact hsum.symm.trans (Finset.sum_congr rfl fun i hi => (hu' i hi).symm)
      rw [h1']
      exact Ideal.sum_mem _ fun i hi => Ideal.subset_span ⟨i, hi, rfl⟩
    · intro i hi σ hσ hiσ z hz
      obtain ⟨k, hk⟩ := hpole i hi σ hσ hiσ z hz
      refine ⟨k, ?_⟩
      change ((u' i ^ k : R₀) : K) * z ∈ A (insert j₀ σ)
      rw [SubmonoidClass.coe_pow, hu' i hi]
      exact hk
  have hm : ∀ ρ : Finset J, ρ ⊆ U → A ρ ≤ A (insert j₀ ρ) :=
    fun ρ _ => hmono _ _ (Finset.subset_insert _ _)
  exact ⟨fun h => ambCechErase K J U A j₀ p hj₀ hm h (hC₂ p),
    fun h => ambCechInsert K J U A j₀ p hj₀ hm h fun q _ => hC₂ q⟩

end QHKernels.CechRees

end
