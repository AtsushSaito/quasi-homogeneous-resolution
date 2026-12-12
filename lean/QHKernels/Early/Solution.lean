/-
Early/Solution.lean — proofs of the propositions in Spec.lean.

STATUS 2026-12-06: drafted by an AI assistant; builds and passes `verify.sh` in draft mode.
Nothing here counts as verified until `verify.sh --strict` passes in CI on main.
-/
import QHKernels.Spec

namespace QHKernels

universe u v w

theorem k1 : Spec.K1.{u} := by
  intro M _ t a b
  simp only [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]

theorem k2 : Spec.K2.{u, v, w} := by
  intro K _ _ A _ _ ι s c d t
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    Finset.dvd_gcd_iff]
  constructor
  · intro h i hi
    rw [Finset.mem_filter] at hi
    have hu : IsUnit (algebraMap K A (c i)) := (IsUnit.mk0 _ hi.2).map (algebraMap K A)
    rw [orderOf_dvd_iff_pow_eq_one, ← Units.val_eq_one, Units.val_pow_eq_pow_val]
    exact hu.mul_eq_right.mp (h i hi.1)
  · intro h i hi
    by_cases hc : c i = 0
    · simp [hc]
    · have h1 := h i (Finset.mem_filter.mpr ⟨hi, hc⟩)
      rw [orderOf_dvd_iff_pow_eq_one] at h1
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one, one_mul]

theorem k3 : Spec.K3.{u, v} := by
  intro K _ A _ _ s t hs h
  have hu : IsUnit (algebraMap K A s) := (IsUnit.mk0 _ hs).map (algebraMap K A)
  have h1 : ((t⁻¹ : Aˣ) : A) = 1 := hu.mul_eq_right.mp h
  rw [Units.val_eq_one, inv_eq_one] at h1
  exact h1

theorem k4 : Spec.K4.{u, v} := by
  intro M _ X _ t s u
  rw [smul_smul, mul_comm _ s, mul_assoc, Units.inv_mul, mul_one]

theorem k5 : Spec.K5 := by
  intro r x
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨-m, by simp [zsmul_eq_mul]⟩

theorem k6 : Spec.K6 := by
  intro d a n
  omega

end QHKernels
