module

/-
TopForms/StepRoot/StepRootDec.lean — `A′ = A″[X]/(X^r − τ″)` in the form used by `psi0_injective`,
a retraction `A′ → A″`, and the decomposition of the homogeneous elements of `A′`:
an element of degree `(c, n)` with `c − n = j` in `ZMod r`, `j < r`, is `τ^j` times an element of
`A″` of degree `(c, n + j)` (Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootDeg

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

attribute [local instance] reesIncAlgebra reesInc_tower

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesRootHom_mk (P : Polynomial (weightedReesAdjoin 𝒜 r)) :
    reesRootHom (k := k) 𝒜 (AdjoinRoot.mk _ P) = Polynomial.aeval (reesTau 𝒜) P := by
  simp only [reesRootHom, AdjoinRoot.coe_liftAlgHom, Polynomial.aeval_def]
  rfl

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem rees_aeval_surjective (b : weightedReesAdjoin 𝒜 1) :
    ∃ P : Polynomial (weightedReesAdjoin 𝒜 r), Polynomial.aeval (reesTau 𝒜) P = b := by
  obtain ⟨y, hy⟩ := reesRootHom_surjective (k := k) 𝒜 b
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨P, by rw [← reesRootHom_mk, hy]⟩

theorem rees_aeval_ker (P : Polynomial (weightedReesAdjoin 𝒜 r))
    (hP : Polynomial.aeval (reesTau 𝒜) P = 0) :
    ∃ Q, P = (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜)) * Q := by
  have h0 : AdjoinRoot.mk (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜)) P = 0 := by
    apply reesRootHom_injective (k := k) 𝒜
    rw [reesRootHom_mk, hP, map_zero]
  exact AdjoinRoot.mk_eq_zero.mp h0

/-- A retraction `A′ → A″`. -/
theorem exists_rees_retraction :
    ∃ ρ₀ : weightedReesAdjoin 𝒜 1 →ₗ[weightedReesAdjoin 𝒜 r] weightedReesAdjoin 𝒜 r,
      ρ₀ 1 = 1 := by
  rcases subsingleton_or_nontrivial (weightedReesAdjoin 𝒜 r) with hS | hS
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hmon : (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜) :
      Polynomial (weightedReesAdjoin 𝒜 r)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (NeZero.ne r)
  let pb := AdjoinRoot.powerBasis' hmon
  have h0 : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C]
    exact NeZero.pos r
  let e : AdjoinRoot (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜) :
      Polynomial (weightedReesAdjoin 𝒜 r)) →ₗ[weightedReesAdjoin 𝒜 r] weightedReesAdjoin 𝒜 1 :=
    { toFun := reesRootHom (k := k) 𝒜
      map_add' := map_add _
      map_smul' := fun c y => by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
        congr 1
        exact AdjoinRoot.liftAlgHom_of _ _ _ _ _ }
  let ee := LinearEquiv.ofBijective e ⟨reesRootHom_injective 𝒜, reesRootHom_surjective 𝒜⟩
  refine ⟨(pb.basis.coord ⟨0, h0⟩) ∘ₗ ee.symm.toLinearMap, ?_⟩
  have e1 : ee.symm 1 = 1 := (LinearEquiv.symm_apply_eq ee).mpr (map_one (reesRootHom 𝒜)).symm
  have e2 : pb.basis ⟨0, h0⟩ = 1 := by rw [pb.coe_basis]; exact pow_zero _
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1, ← e2, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-! ### Degrees in `A″` -/

theorem biComp_eq_zero_of_mem_rees_r {z : A[T;T⁻¹]} (hz : z ∈ weightedReesAdjoin 𝒜 r)
    (g : ZMod r × ℤ) (hg : ((g.2 : ℤ) : ZMod r) ≠ g.1) : biComp 𝒜 g z = 0 := by
  classical
  induction hz using Algebra.adjoin_induction generalizing g with
  | mem y hy =>
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · have e : (T (-(r : ℤ)) : A[T;T⁻¹]) = C 1 * T (-(r : ℤ)) := by rw [map_one, one_mul]
      rw [e, biComp_of 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
      split_ifs with h
      · exact absurd (by rw [h]; simp) hg
      · rfl
    · rw [biComp_of 𝒜 ha]
      split_ifs with h
      · exact absurd (by rw [h]; simp) hg
      · rfl
  | algebraMap t =>
    have e : algebraMap k A[T;T⁻¹] t = C (algebraMap k A t) * T 0 := by
      rw [T_zero, mul_one]; rfl
    have h0 : algebraMap k A t ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ t SetLike.GradedOne.one_mem
    rw [e, biComp_of 𝒜 h0]
    split_ifs with h
    · exact absurd (by rw [h]; simp) hg
    · rfl
  | add x y _ _ hx hy => rw [map_add, hx g hg, hy g hg, add_zero]
  | mul x y _ _ hx hy =>
    obtain ⟨F, -, hF⟩ := exists_sum_biComp 𝒜 y
    rw [hF, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : ((h.2 : ℤ) : ZMod r) = h.1
    · obtain ⟨a, ha, e⟩ := biComp_mem 𝒜 h y
      rw [e, biComp_mul 𝒜 ha, hx, zero_mul]
      intro hc
      apply hg
      have h2 : ((g.2 : ℤ) : ZMod r) - ((h.2 : ℤ) : ZMod r) = g.1 - h.1 := by
        simpa using hc
      rw [hh] at h2
      exact sub_left_injective h2
    · rw [hy h hh, mul_zero, map_zero]

theorem compS_eq_zero_of_not_cong (β : weightedReesAdjoin 𝒜 r) (g : ZMod r × ℤ)
    (hg : ((g.2 : ℤ) : ZMod r) ≠ g.1) : compS 𝒜 r g β = 0 :=
  Subtype.ext (biComp_eq_zero_of_mem_rees_r 𝒜 β.2 g hg)

theorem compS_algebraMap (g : ZMod r × ℤ) (β : weightedReesAdjoin 𝒜 r) :
    compS 𝒜 1 g (algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) β) =
      algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) (compS 𝒜 r g β) :=
  Subtype.ext rfl

omit [NeZero r] in
theorem reesTauR_pow_mem (m : ℕ) :
    reesTauR 𝒜 ^ m ∈ reesBiPiece 𝒜 r (0, -((r * m : ℕ) : ℤ)) := by
  refine (mem_reesBiPiece 𝒜 r).mpr ⟨1, SetLike.GradedOne.one_mem, ?_⟩
  rw [Subalgebra.coe_pow]
  change (T (-(r : ℤ)) : A[T;T⁻¹]) ^ m = _
  rw [T_pow, map_one, one_mul]
  congr 1
  push_cast
  ring

/-- The decomposition of a homogeneous element of `A′`. -/
theorem rees_dec {c : ZMod r} {n : ℤ} {z : weightedReesAdjoin 𝒜 1}
    (hz : z ∈ reesBiPiece 𝒜 1 (c, n)) (j : ℕ) (hj : j < r)
    (hcj : c - ((n : ℤ) : ZMod r) = (j : ZMod r)) :
    ∃ γ ∈ reesBiPiece 𝒜 r (c, n + j),
      z = reesTau 𝒜 ^ j * algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) γ := by
  classical
  obtain ⟨P, hP⟩ := rees_aeval_surjective 𝒜 z
  let term : ℕ → weightedReesAdjoin 𝒜 r := fun i =>
    if i % r = j then compS 𝒜 r (c, n + i) (P.coeff i) * reesTauR 𝒜 ^ (i / r) else 0
  refine ⟨∑ i ∈ P.support, term i, sum_mem fun i _ => ?_, ?_⟩
  · by_cases hi : i % r = j
    · have hi' : (i : ℤ) = j + ((r * (i / r) : ℕ) : ℤ) := by
        rw [← hi]
        exact_mod_cast (Nat.mod_add_div i r).symm
      simp only [term, hi, ↓reduceIte]
      refine cast_mem_reesBiPiece 𝒜 r (mul_mem_reesBiPiece 𝒜 r (compS_mem 𝒜 r _ _)
        (reesTauR_pow_mem 𝒜 (i / r))) (Prod.ext (by simp) ?_)
      simp only [Prod.snd_add]
      rw [hi']
      ring
    · simp only [term, hi, ↓reduceIte]
      exact zero_mem _
  · have hz' : z = compS 𝒜 1 (c, n) z := by rw [compS_of_mem 𝒜 1 hz]; simp
    rw [hz']
    conv_lhs => rw [← hP, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : ((c, n) : ZMod r × ℤ) - (0, -(i : ℤ)) = (c, n + i) :=
      Prod.ext (by simp) (by simp)
    rw [compS_mul_of_mem 𝒜 1 (reesTau_pow_mem 𝒜 i), compS_algebraMap, hg]
    by_cases hi : i % r = j
    · have hpow : reesTau 𝒜 ^ i = reesTau 𝒜 ^ j * (reesTau 𝒜 ^ r) ^ (i / r) := by
        rw [← pow_mul, ← pow_add, ← hi, Nat.mod_add_div]
      rw [hpow]
      simp only [term, hi, ↓reduceIte]
      rw [map_mul, map_pow, algebraMap_reesTauR]
      ring
    · have hne : (((n + i : ℤ) : ℤ) : ZMod r) ≠ c := by
        intro h
        apply hi
        have h2 : ((i : ℕ) : ZMod r) = (j : ZMod r) := by
          rw [← hcj, ← h]
          push_cast
          ring
        have h3 := (ZMod.natCast_eq_natCast_iff' i j r).mp h2
        rwa [Nat.mod_eq_of_lt hj] at h3
      simp only [term, hi, ↓reduceIte]
      rw [compS_eq_zero_of_not_cong 𝒜 _ _ hne, map_zero, zero_mul, mul_zero]

end

end QHKernels.RationalOmega4

end
