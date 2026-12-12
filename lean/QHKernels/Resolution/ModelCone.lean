module

/-
Resolution/ModelCone.lean — proofs for package S of lean/PLAN-rationality.md, part 1: the invariant
(I6) of docs/notes-ja/rationality-route-c-review-2026-12-10.md (MAJOR-1): `Spec.StepCone`
(a step preserves (I6)) and `Spec.ConeGoodSubsetSemistable` ((I6) gives `G ⊆ U_χ`).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Proof of `StepCone` (the review's argument, with one simplification: no case distinction on
`τ″ ∈ P″`).  Let `p = (m, n)`, `y_i ∉ P″` with `w = ω(d i) ≥ 1`.  The certificates
`(0, 1)`, `(λ, 0)`, `(λ, −c λ)` give `n ≥ 0`, `λ m ≥ 0`, `λ m ≥ c λ · n`.  Put
`m' = w m − n d_i`; then `λ m' ≥ 0`, so (I6) gives `a ∈ A_{N' m'}` outside `P = stepBelow P″`.
`a^r` is an element `b₀` of `A″` of degree `(r N' m', 0)`, and `b₀ ∉ P″` by the definition of
`stepBelow`.  Then `y_i^{r N' n} · b₀ ∉ P″` has degree `(r N' w) • (m, n)`.
-/
public import QHKernels.Spec.RouteCModel
public import QHKernels.Resolution.StepCertificates

@[expose] public section

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w w₁

/-- Target for `Spec.StepCone`. -/
theorem stepCone : Spec.StepCone.{u, v, w, w₁} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ hstep J x d y hx hy G Λ c hc hcone P'' hP hbelow
    ⟨i, hi, hyi⟩ p hp
  obtain ⟨⟨m, n⟩, hmn⟩ := p
  -- the three kinds of certificates
  have h0n : 0 ≤ n := by
    have := hp (stepFunctional 0 1) (Or.inl rfl)
    rw [stepFunctional_apply] at this
    simpa using this
  have hΛ : ∀ lam ∈ Λ, 0 ≤ lam m ∧ c lam * n ≤ lam m := by
    intro lam hlam
    have h1 := hp (stepFunctional lam 0) (Or.inr ⟨lam, hlam, Or.inl rfl⟩)
    have h2 := hp (stepFunctional lam (-(c lam))) (Or.inr ⟨lam, hlam, Or.inr rfl⟩)
    rw [stepFunctional_apply] at h1 h2
    constructor <;> linarith
  obtain ⟨nn, rfl⟩ := Int.eq_ofNat_of_zero_le h0n
  have hw0 : stepWeight ω (d i) ≠ 0 := fun h => hi ((stepWeight_eq_zero ω).mp h)
  obtain ⟨ww, hww⟩ := Int.eq_ofNat_of_zero_le (stepWeight_nonneg ω (d i))
  have hww1 : 1 ≤ ww := by
    rcases Nat.eq_zero_or_pos ww with h | h
    · exact absurd (by rw [hww, h]; rfl) hw0
    · exact h
  -- (I6) for `m' = w m − n d_i`
  obtain ⟨N', hN', a, ha, haP⟩ := hcone _ hbelow (ww • m - nn • d i) (by
    intro lam hlam
    obtain ⟨h1, h2⟩ := hΛ lam hlam
    have h3 := hc lam hlam i
    rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    have h4 : (nn : ℤ) * lam (d i) ≤ nn * c lam :=
      mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg nn)
    have h5 : (1 : ℤ) ≤ ww := by exact_mod_cast hww1
    nlinarith)
  -- `a^r` as an element of `A″`
  have hmem0 : (r • (N' • (ww • m - nn • d i)), (0 : ℤ)) ∈ stepLattice ω := by
    rw [mem_stepLattice, map_nsmul]; simp
  obtain ⟨b₀, hb₀mem, hb₀⟩ := hstep.exists_mem hmem0 (SetLike.pow_mem_graded r ha)
    (by rw [stepFiltration_eq_top 𝒜 ω le_rfl]; exact Submodule.mem_top)
  rw [T_zero, mul_one] at hb₀
  have hb₀P : b₀ ∉ P'' := fun h =>
    haP (mem_stepBelow_of_pow ha (mem_stepPull.mpr ⟨b₀, h, hb₀⟩))
  -- `y_i` is homogeneous
  obtain ⟨y', hy'mem, hy'⟩ := hstep.exists_y (hx i)
  have hyy : y' = y i := hstep.1 (hy'.trans (hy i).symm)
  rw [hyy] at hy'mem
  -- the product
  refine ⟨r * (N' * ww), Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne r)) (Nat.mul_pos hN' hww1),
    y i ^ (r * (N' * nn)) * b₀, ?_, fun h => (hP.mem_or_mem h).elim
      (fun h' => hyi (hP.mem_of_pow_mem _ h')) hb₀P⟩
  have hprod := SetLike.mul_mem_graded (SetLike.pow_mem_graded (r * (N' * nn)) hy'mem) hb₀mem
  have hdeg : (r * (N' * nn)) • (⟨(d i, stepWeight ω (d i)), stepWeight_mem ω (d i)⟩ :
      stepLattice ω) + ⟨(r • (N' • (ww • m - nn • d i)), (0 : ℤ)), hmem0⟩ =
      (r * (N' * ww)) • (⟨(m, (nn : ℤ)), hmn⟩ : stepLattice ω) := by
    apply Subtype.ext
    apply Prod.ext
    · change (r * (N' * nn)) • d i + r • (N' • (ww • m - nn • d i)) = (r * (N' * ww)) • m
      simp only [smul_sub, smul_smul]
      abel
    · change (r * (N' * nn)) • stepWeight ω (d i) + 0 = (r * (N' * ww)) • (nn : ℤ)
      rw [hww]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  rwa [hdeg] at hprod

/-- Target for `Spec.ConeGoodSubsetSemistable`. -/
theorem coneGoodSubsetSemistable : Spec.ConeGoodSubsetSemistable.{u, v, w} := by
  intro A _ ι _ σ _ 𝒜 G Λ χ hpos hcone P hP
  exact hcone P hP χ fun lam hlam => (hpos lam hlam).le

end QHKernels.RouteC

end
