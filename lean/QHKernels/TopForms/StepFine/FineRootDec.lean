module

/-
TopForms/StepFine/FineRootDec.lean — the decomposition of the elements of `A′` homogeneous for the fine
grading: an element of degree `(m, n)` with `ω m − n = j` in `ZMod r`, `j < r`, is `τ^j` times an
element of `A″` of degree `(m, n + j)`.  Generalisation of the second half of
TopForms/StepRoot/StepRootDec.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.FineRootDeg
public import QHKernels.TopForms.StepRoot.StepRootDec

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

attribute [local instance] stepCoarseGradedAlgebra reesIncAlgebra reesInc_tower

theorem fineBiComp_eq_zero_of_mem_rees_r {z : A[T;T⁻¹]}
    (hz : z ∈ weightedReesAdjoin (stepCoarse 𝒜 ω) r)
    (g : ι × ℤ) (hg : ((g.2 : ℤ) : ZMod r) ≠ ω g.1) : fineBiComp 𝒜 g z = 0 := by
  classical
  induction hz using Algebra.adjoin_induction generalizing g with
  | mem y hy =>
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · have e : (T (-(r : ℤ)) : A[T;T⁻¹]) = C 1 * T (-(r : ℤ)) := by rw [map_one, one_mul]
      rw [e, fineBiComp_of 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
      split_ifs with h
      · exact absurd (by rw [h]; simp) hg
      · rfl
    · refine Submodule.iSup_induction (fun m : {m : ι // ω m = c} => 𝒜 m)
        (motive := fun a => fineBiComp 𝒜 g (C a * T (c.val : ℤ)) = 0) ha (fun m a ha => ?_) ?_
        (fun a b ha hb => ?_)
      · rw [fineBiComp_of 𝒜 ha]
        split_ifs with h
        · exact absurd (by rw [h]; simp [m.2]) hg
        · rfl
      · simp
      · rw [map_add, add_mul, map_add, ha, hb, add_zero]
  | algebraMap t =>
    have e : algebraMap k A[T;T⁻¹] t = C (algebraMap k A t) * T 0 := by
      rw [T_zero, mul_one]; rfl
    have h0 : algebraMap k A t ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ t SetLike.GradedOne.one_mem
    rw [e, fineBiComp_of 𝒜 h0]
    split_ifs with h
    · exact absurd (by rw [h]; simp) hg
    · rfl
  | add x y _ _ hx hy => rw [map_add, hx g hg, hy g hg, add_zero]
  | mul x y _ _ hx hy =>
    obtain ⟨F, -, hF⟩ := exists_sum_fineBiComp 𝒜 y
    rw [hF, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : ((h.2 : ℤ) : ZMod r) = ω h.1
    · obtain ⟨a, ha, e⟩ := fineBiComp_mem 𝒜 h y
      rw [e, fineBiComp_mul 𝒜 ha, hx, zero_mul]
      intro hc
      apply hg
      have h2 : ((g.2 : ℤ) : ZMod r) - ((h.2 : ℤ) : ZMod r) = ω g.1 - ω h.1 := by
        simpa using hc
      rw [hh] at h2
      exact sub_left_injective h2
    · rw [hy h hh, mul_zero, map_zero]

theorem fineComp_eq_zero_of_not_cong (β : weightedReesAdjoin (stepCoarse 𝒜 ω) r) (g : ι × ℤ)
    (hg : ((g.2 : ℤ) : ZMod r) ≠ ω g.1) : fineComp 𝒜 ω r g β = 0 :=
  Subtype.ext (fineBiComp_eq_zero_of_mem_rees_r 𝒜 ω β.2 g hg)

omit [NeZero r] in
theorem fineComp_algebraMap (g : ι × ℤ) (β : weightedReesAdjoin (stepCoarse 𝒜 ω) r) :
    fineComp 𝒜 ω 1 g (algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) β) =
      algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (fineComp 𝒜 ω r g β) :=
  Subtype.ext rfl

omit [NeZero r] in
theorem reesTauR_pow_mem_fine (m : ℕ) :
    reesTauR (stepCoarse 𝒜 ω) ^ m ∈ reesFinePiece 𝒜 ω r (0, -((r * m : ℕ) : ℤ)) := by
  refine (mem_reesFinePiece 𝒜 ω r).mpr ⟨1, SetLike.GradedOne.one_mem, ?_⟩
  rw [Subalgebra.coe_pow]
  change (T (-(r : ℤ)) : A[T;T⁻¹]) ^ m = _
  rw [T_pow, map_one, one_mul]
  congr 1
  push_cast
  ring

/-- The decomposition of a homogeneous element of `A′`. -/
theorem rees_dec_fine {c : ι} {n : ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) 1}
    (hz : z ∈ reesFinePiece 𝒜 ω 1 (c, n)) (j : ℕ) (hj : j < r)
    (hcj : ω c - ((n : ℤ) : ZMod r) = (j : ZMod r)) :
    ∃ γ ∈ reesFinePiece 𝒜 ω r (c, n + j),
      z = reesTau (stepCoarse 𝒜 ω) ^ j * algebraMap (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) γ := by
  classical
  obtain ⟨P, hP⟩ := rees_aeval_surjective (stepCoarse 𝒜 ω) z
  let term : ℕ → weightedReesAdjoin (stepCoarse 𝒜 ω) r := fun i =>
    if i % r = j then fineComp 𝒜 ω r (c, n + i) (P.coeff i) * reesTauR (stepCoarse 𝒜 ω) ^ (i / r) else 0
  refine ⟨∑ i ∈ P.support, term i, sum_mem fun i _ => ?_, ?_⟩
  · by_cases hi : i % r = j
    · have hi' : (i : ℤ) = j + ((r * (i / r) : ℕ) : ℤ) := by
        rw [← hi]
        exact_mod_cast (Nat.mod_add_div i r).symm
      simp only [term, hi, ↓reduceIte]
      refine cast_mem_reesFinePiece 𝒜 ω r (mul_mem_reesFinePiece 𝒜 ω r (fineComp_mem 𝒜 ω r _ _)
        (reesTauR_pow_mem_fine 𝒜 ω (i / r))) (Prod.ext (by simp) ?_)
      simp only [Prod.snd_add]
      rw [hi']
      ring
    · simp only [term, hi, ↓reduceIte]
      exact zero_mem _
  · have hz' : z = fineComp 𝒜 ω 1 (c, n) z := by rw [fineComp_of_mem 𝒜 ω 1 hz]; simp
    rw [hz']
    conv_lhs => rw [← hP, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : ((c, n) : ι × ℤ) - (0, -(i : ℤ)) = (c, n + i) :=
      Prod.ext (by simp) (by simp)
    rw [fineComp_mul_of_mem 𝒜 ω 1 (reesTau_pow_mem_fine 𝒜 ω i), fineComp_algebraMap, hg]
    by_cases hi : i % r = j
    · have hpow : reesTau (stepCoarse 𝒜 ω) ^ i = reesTau (stepCoarse 𝒜 ω) ^ j * (reesTau (stepCoarse 𝒜 ω) ^ r) ^ (i / r) := by
        rw [← pow_mul, ← pow_add, ← hi, Nat.mod_add_div]
      rw [hpow]
      simp only [term, hi, ↓reduceIte]
      rw [map_mul, map_pow, algebraMap_reesTauR]
      ring
    · have hne : (((n + i : ℤ) : ℤ) : ZMod r) ≠ ω c := by
        intro h
        apply hi
        have h2 : ((i : ℕ) : ZMod r) = (j : ZMod r) := by
          rw [← hcj, ← h]
          push_cast
          ring
        have h3 := (ZMod.natCast_eq_natCast_iff' i j r).mp h2
        rwa [Nat.mod_eq_of_lt hj] at h3
      simp only [term, hi, ↓reduceIte]
      rw [fineComp_eq_zero_of_not_cong 𝒜 ω _ _ hne, map_zero, zero_mul, mul_zero]

end

end QHKernels.RationalOmega5

end
