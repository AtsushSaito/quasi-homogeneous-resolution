module

/-
Resolution/StepCertificates.lean — proof of `Spec.StepCertificates` ((g) of
docs/notes-ja/route-c-proof-2026-12-10.md §5.4); task T055, milestone M4 of
lean/PLAN-scheme-M.md.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Resolution.StepBelow

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w w₁ w₂

theorem stepFunctional_apply {ι : Type v} [AddCommGroup ι] (μ : ι →+ ℤ) (e : ℤ) (m : ι) (n : ℤ) :
    stepFunctional μ e (m, n) = μ m + e * n := by
  simp [stepFunctional]

/-- (g): certificates of the new pair. -/
theorem stepCertificates : Spec.StepCertificates.{u, v, w, w₁, w₂} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h κ b J x d y τ hx hy hτ G Λ c χ L hI3 hΛ hL
  have hr : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stepLattice, map_zsmul, zsmul_eq_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd L r).2 hL, zero_mul]
    simp
  · rintro ξ (rfl | ⟨lam, hlam, rfl | rfl⟩)
    · rw [stepFunctional_apply]; simpa using hr
    · obtain ⟨h1, h2, -, h4⟩ := hΛ lam hlam
      rw [stepFunctional_apply, map_zsmul, smul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2, -, h4⟩ := hΛ lam hlam
      rw [stepFunctional_apply, map_zsmul, smul_eq_mul]
      nlinarith
  · intro P'' hP hnot
    have hPprime : (stepBelow 𝒜 r φ P'').IsPrime :=
      stepBelowPrime k A ι 𝒜 r ω B ℬ φ h κ b P'' hP
    have hPhom : (stepBelow 𝒜 r φ P'').IsHomogeneous 𝒜 := stepBelow_isHomogeneous h hP
    by_cases hcase : ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P''
    · have hPG : stepBelow 𝒜 r φ P'' ∉ G := fun hG => hnot ⟨hG, hcase⟩
      obtain ⟨lam, hlam, hcert⟩ := hI3 _ hPprime hPhom hPG
      obtain ⟨-, hc0, hcle, -⟩ := hΛ lam hlam
      by_cases hτP : τ ∈ P''
      · refine ⟨stepFunctional lam (-(c lam)), Or.inr ⟨lam, hlam, Or.inr rfl⟩, ?_, ?_⟩
        · intro i hyi
          rw [stepFunctional_apply]
          by_cases hωi : ω (d i) = 0
          · have hxi : x i ∉ stepBelow 𝒜 r φ P'' := by
              intro hxP
              have h1 := mem_of_stepPull h (pow_mem_stepPull_of_mem_stepBelow h hP (hx i) hxP)
                (map_y_pow_mul_tau_pow (hy i) hτ)
              rw [hωi, ZMod.val_zero, pow_zero, mul_one] at h1
              exact hyi (hP.mem_of_pow_mem _ h1)
            have := hcert i hxi
            rw [(stepWeight_eq_zero ω).2 hωi]
            linarith
          · have h1 : 1 ≤ stepWeight ω (d i) := by
              have := stepWeight_nonneg ω (d i)
              have hne : stepWeight ω (d i) ≠ 0 := fun h0 => hωi ((stepWeight_eq_zero ω).1 h0)
              omega
            have := hcle i
            nlinarith
        · intro h'; exact absurd hτP h'
      · refine ⟨stepFunctional lam 0, Or.inr ⟨lam, hlam, Or.inl rfl⟩, ?_, ?_⟩
        · intro i hyi
          rw [stepFunctional_apply, zero_mul, add_zero]
          refine hcert i fun hxP => hyi ?_
          have h1 := mem_of_stepPull h (pow_mem_stepPull_of_mem_stepBelow h hP (hx i) hxP)
            (map_y_pow_mul_tau_pow (hy i) hτ)
          rcases hP.mem_or_mem h1 with h2 | h2
          · exact hP.mem_of_pow_mem _ h2
          · exact absurd (hP.mem_of_pow_mem _ h2) hτP
        · intro _
          rw [stepFunctional_apply, map_zero, zero_mul, add_zero]
    · refine ⟨stepFunctional 0 1, Or.inl rfl, ?_, ?_⟩
      · intro i hyi
        rw [stepFunctional_apply, AddMonoidHom.zero_apply, zero_add, one_mul]
        have hωi : ω (d i) = 0 := by
          by_contra hne
          exact hcase ⟨i, hne, hyi⟩
        rw [(stepWeight_eq_zero ω).2 hωi]
      · intro _
        rw [stepFunctional_apply, AddMonoidHom.zero_apply, zero_add, one_mul]
        linarith

end QHKernels.RouteC

end
