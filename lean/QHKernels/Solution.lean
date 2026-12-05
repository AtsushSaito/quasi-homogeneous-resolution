/-
Solution.lean — proofs of the propositions in Spec.lean.

STATUS 2026-12-06: drafted by an AI assistant and NOT YET COMPILED (no Lean toolchain was
available in the drafting session).  Lemma names are from memory and may need repair.
Nothing here counts as verified until scripts/verify.sh passes.
-/
import QHKernels.Spec

namespace QHKernels

universe u v

theorem k1 : Spec.K1.{u} := by
  intro M _ t a b
  simp only [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]

theorem k2 : Spec.K2.{u, v} := by
  intro K _ _ ι s c d t
  rw [← orderOf_dvd_iff_pow_eq_one, Finset.dvd_gcd_iff]
  constructor
  · intro h i hi
    rw [Finset.mem_filter] at hi
    rw [orderOf_dvd_iff_pow_eq_one]
    exact (mul_eq_right₀ hi.2).mp (h i hi.1)
  · intro h i hi
    by_cases hc : c i = 0
    · simp [hc]
    · have h1 := h i (Finset.mem_filter.mpr ⟨hi, hc⟩)
      rw [orderOf_dvd_iff_pow_eq_one] at h1
      simp [h1]

theorem k3 : Spec.K3.{u} := by
  intro K _ t s hs h
  exact inv_eq_one₀.mp ((mul_eq_right₀ hs).mp h)

theorem k4 : Spec.K4.{u, v} := by
  intro G _ X _ t s u
  rw [smul_smul, mul_comm t⁻¹ s, inv_mul_cancel_right]

theorem k5 : Spec.K5 := by
  intro r x
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨-m, by simp [zsmul_eq_mul]⟩

theorem k6 : Spec.K6 := by
  intro d a n
  omega

end QHKernels
