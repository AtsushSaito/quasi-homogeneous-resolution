module

/-
Foundations/CechRees/ReesLocal.lean — lemma K, step (1): exactness of a graded piece of the Čech complex of
the weighted Rees algebra `A′` can be checked locally on `Spec A`
(docs/notes-ja/rationality-route-c-2026-12-10.md §4.3 (1); the review's remark that no gluing
is needed).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

The proof applies `locCechExactOfLocal` to `ψ = reesC : A → A′`; the only thing to check is
that multiplication by `a ∈ A` preserves the `t`-degree pieces of the localisations.
-/
public import QHKernels.Foundations.CechRees.Complex
public import QHKernels.Resolution.ReesSmooth

@[expose] public section

namespace QHKernels.CechRees

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC

universe u

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- Multiplication by `a ∈ A` preserves the `t`-degree pieces of `A′`. -/
theorem reesC_mul_mem_tpiece (a : A) (N : ℤ) {m : weightedReesAdjoin 𝒜 1}
    (hm : m ∈ reesTPiece 𝒜 1 N) : reesC 𝒜 a * m ∈ reesTPiece 𝒜 1 N := by
  refine (AddSubgroup.closure_le
    (K := AddSubgroup.comap (AddMonoidHom.mulLeft (reesC 𝒜 a)) (reesTPiece 𝒜 1 N))).mpr ?_ hm
  rintro z ⟨a', hz⟩
  refine AddSubgroup.subset_closure ⟨a * a', ?_⟩
  rw [AddMonoidHom.coe_mulLeft, MulMemClass.coe_mul, reesC_coe, hz, ← mul_assoc, ← map_mul]

/-- Multiplication by `a ∈ A` preserves the `t`-degree pieces of the localisations of `A′`. -/
theorem reesC_smul_mem_piece {J : Type} (y : J → weightedReesAdjoin 𝒜 1) (e : J → ℤ) (n : ℤ)
    (a : A) (σ : Finset J) {z : LocCechObj y (weightedReesAdjoin 𝒜 1) σ}
    (hz : z ∈ locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ) :
    reesC 𝒜 a • z ∈ locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ := by
  refine (AddSubgroup.closure_le
    (K := AddSubgroup.comap
      (DistribSMul.toAddMonoidHom (LocCechObj y (weightedReesAdjoin 𝒜 1) σ) (reesC 𝒜 a))
      (locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ))).mpr ?_ hz
  rintro z ⟨k', m, hm, hz⟩
  refine AddSubgroup.subset_closure ⟨k', reesC 𝒜 a * m, reesC_mul_mem_tpiece 𝒜 a _ hm, ?_⟩
  change (∏ i ∈ σ, y i) ^ k' • (reesC 𝒜 a • z) = _
  rw [smul_comm, hz, ← map_smul, smul_eq_mul]

theorem reesCechExactOfLocal : ReesCechExactOfLocal.{u} := by
  intro k _ A _ _ r _ 𝒜 _ J _ y e n p hloc
  refine locCechExactOfLocal (weightedReesAdjoin 𝒜 1) J y (weightedReesAdjoin 𝒜 1) _ A
    (reesC 𝒜) p (fun a σ z hz => reesC_smul_mem_piece 𝒜 y e n a σ hz) ?_
  intro q hq
  obtain ⟨u, hu, u', hu', h⟩ := hloc q hq
  have hu'' : u' = reesC 𝒜 u := Subtype.ext (hu'.trans (reesC_coe 𝒜 u).symm)
  rw [hu''] at h
  exact ⟨u, hu, h⟩

end QHKernels.CechRees

end
