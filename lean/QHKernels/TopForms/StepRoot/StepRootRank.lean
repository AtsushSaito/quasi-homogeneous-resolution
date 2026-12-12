module

/-
TopForms/StepRoot/StepRootRank.lean — for `A′ = weightedReesAdjoin 𝒜 1`, `τ = T⁻¹` and a linear
form `s` on `Ω_{A′/k}` with `s(dτ) = 1`: if `⋀^d Ω_{A/k} = 0` and `Ω_{A′/k}` is projective then
`⋀^d` of the projection of `Ω_{A′/k}` along `dτ` is zero (Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md, the rank of `Ω_{A′/k}`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootSpan
public import QHKernels.TopForms.StepRoot.StepRootDeg

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- `A′` as an `A`-algebra. -/
abbrev reesCAlgebra : Algebra A (weightedReesAdjoin 𝒜 1) := (reesC 𝒜).toAlgebra

attribute [local instance] reesCAlgebra

omit [NeZero r] in
theorem reesC_tower : IsScalarTower k A (weightedReesAdjoin 𝒜 1) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

attribute [local instance] reesC_tower

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesTau_pow_mul_eq_zero (N : ℕ) (x : weightedReesAdjoin 𝒜 1)
    (h : reesTau 𝒜 ^ N * x = 0) : x = 0 := by
  apply Subtype.ext
  have h1 := congrArg (fun z : weightedReesAdjoin 𝒜 1 => (z : A[T;T⁻¹])) h
  simp only [Subalgebra.coe_mul, reesTau_pow_coe, Subalgebra.coe_zero] at h1
  have h2 := congrArg (fun z => T (N : ℤ) * z) h1
  simp only [← mul_assoc, ← T_add, mul_zero] at h2
  simpa using h2

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesTau_pow_smul_eq_zero [Module.Projective (weightedReesAdjoin 𝒜 1)
    Ω[weightedReesAdjoin 𝒜 1⁄k]] (n N : ℕ)
    (y : ⋀[weightedReesAdjoin 𝒜 1]^n Ω[weightedReesAdjoin 𝒜 1⁄k])
    (h : reesTau 𝒜 ^ N • y = 0) : y = 0 :=
  extPow_smul_eq_zero _ (reesTau_pow_mul_eq_zero 𝒜 N) n y h

theorem rees_rkP (sB : Ω[weightedReesAdjoin 𝒜 1⁄k] →ₗ[weightedReesAdjoin 𝒜 1] weightedReesAdjoin 𝒜 1)
    (hτ : sB (D k _ (reesTau 𝒜)) = 1) (x : weightedReesAdjoin 𝒜 1) :
    RkP k A sB (reesTau 𝒜) x := by
  obtain ⟨z, hz⟩ := x
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · exact rkP_tau sB (reesTau 𝒜) hτ
    · refine rkP_of_mul sB (reesTau 𝒜) hτ _ c.val a (Subtype.ext ?_)
      rw [Subalgebra.coe_mul, reesTau_pow_coe]
      change T (-(c.val : ℤ)) * (C a * T (c.val : ℤ)) = C a
      rw [mul_left_comm, ← T_add]
      simp
  | algebraMap t =>
    refine rkP_of_mul sB (reesTau 𝒜) hτ _ 0 (algebraMap k A t) (Subtype.ext ?_)
    rw [Subalgebra.coe_mul, reesTau_pow_coe]
    change T (-((0 : ℕ) : ℤ)) * algebraMap k A[T;T⁻¹] t = C (algebraMap k A t)
    rw [Nat.cast_zero, neg_zero, T_zero, one_mul]
    rfl
  | add x y hx hy ihx ihy =>
    exact (congrArg (RkP k A sB (reesTau 𝒜)) (Subtype.ext rfl :
      (⟨x + y, add_mem hx hy⟩ : weightedReesAdjoin 𝒜 1) = ⟨x, hx⟩ + ⟨y, hy⟩)).mpr
      (rkP_add sB (reesTau 𝒜) ihx ihy)
  | mul x y hx hy ihx ihy =>
    exact (congrArg (RkP k A sB (reesTau 𝒜)) (Subtype.ext rfl :
      (⟨x * y, mul_mem hx hy⟩ : weightedReesAdjoin 𝒜 1) = ⟨x, hx⟩ * ⟨y, hy⟩)).mpr
      (rkP_mul sB (reesTau 𝒜) ihx ihy)

/-- The rank statement for `A′`. -/
theorem rees_rank_zero
    (sB : Ω[weightedReesAdjoin 𝒜 1⁄k] →ₗ[weightedReesAdjoin 𝒜 1] weightedReesAdjoin 𝒜 1)
    (hτ : sB (D k _ (reesTau 𝒜)) = 1) (d : ℕ) [Subsingleton (⋀[A]^d Ω[A⁄k])]
    [Module.Projective (weightedReesAdjoin 𝒜 1) Ω[weightedReesAdjoin 𝒜 1⁄k]] :
    exteriorPower.map d (projU sB (D k (weightedReesAdjoin 𝒜 1) (reesTau 𝒜))) = 0 :=
  rank_zero sB (reesTau 𝒜) (rees_rkP 𝒜 sB hτ) d (fun N y h => reesTau_pow_smul_eq_zero 𝒜 d N y h)

end

end QHKernels.RationalOmega4

end
