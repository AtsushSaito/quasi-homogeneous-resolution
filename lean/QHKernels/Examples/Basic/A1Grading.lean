module

/-
Examples/Basic/A1Grading.lean — proofs for task T059, part 2: gradings of `k[x, y, z] / (x y − z²)`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `quotientPiece`, `quotientGradedAlgebra`: for an ℕ-graded algebra `(P, ℬ)` and a homogeneous
  ideal `I`, the images of the `ℬ n` grade `P ⧸ I`.
* `a1ConeGradingExists`: the case `P = k[X 0, X 1, X 2]` with weights `(a, b, c)`, `a + b = 2 c`,
  and `I = (X 0 * X 1 − X 2 ^ 2)`.
-/
public import QHKernels.Spec.Examples
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec DirectSum

universe u

section Quotient

variable {k P : Type*} [CommRing k] [CommRing P] [Algebra k P] (ℬ : ℕ → Submodule k P)
  (I : Ideal P)

/-- The image of `ℬ n` in `P ⧸ I`. -/
def quotientPiece (n : ℕ) : Submodule k (P ⧸ I) :=
  (ℬ n).map (Ideal.Quotient.mkₐ k I).toLinearMap

variable {ℬ I} in
theorem mk_mem_quotientPiece {n : ℕ} {p : P} (hp : p ∈ ℬ n) :
    Ideal.Quotient.mk I p ∈ quotientPiece ℬ I n :=
  ⟨p, hp, rfl⟩

/-- The map `ℬ n → quotientPiece ℬ I n`. -/
def quotientPieceMap (n : ℕ) : ℬ n →ₗ[k] quotientPiece ℬ I n :=
  ((Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (ℬ n)).codRestrict _
    fun p => mk_mem_quotientPiece p.2

theorem coe_quotientPieceMap (n : ℕ) (p : ℬ n) :
    ((quotientPieceMap ℬ I n p : quotientPiece ℬ I n) : P ⧸ I) = Ideal.Quotient.mk I (p : P) :=
  rfl

variable [GradedAlgebra ℬ]

instance quotientPiece.gradedMonoid : SetLike.GradedMonoid (quotientPiece ℬ I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mkₐ k I)⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, SetLike.GradedMul.mul_mem hp hq, map_mul (Ideal.Quotient.mkₐ k I) p q⟩

/-- `⨁ ℬ n → ⨁ quotientPiece ℬ I n`. -/
noncomputable def quotientSumMap : (⨁ n, ℬ n) →ₐ[k] ⨁ n, quotientPiece ℬ I n :=
  DirectSum.toAlgebra k _
    (fun n => (DirectSum.lof k ℕ (fun n => quotientPiece ℬ I n) n).comp (quotientPieceMap ℬ I n))
    (by
      change DirectSum.of _ 0 _ = 1
      rw [DirectSum.one_def]
      congr 1)
    (by
      intro i j a b
      change DirectSum.of _ (i + j) _ = DirectSum.of _ i _ * DirectSum.of _ j _
      rw [DirectSum.of_mul_of]
      congr 1)

theorem quotientSumMap_of (n : ℕ) (p : ℬ n) :
    quotientSumMap ℬ I (DirectSum.of _ n p) = DirectSum.of _ n (quotientPieceMap ℬ I n p) := by
  exact DirectSum.toAddMonoid_of (β := fun n => ℬ n) _ n p

theorem coe_comp_quotientSumMap :
    (DirectSum.coeAlgHom (quotientPiece ℬ I)).comp (quotientSumMap ℬ I) =
      (Ideal.Quotient.mkₐ k I).comp (DirectSum.coeAlgHom ℬ) := by
  refine DirectSum.algHom_ext _ _ fun n p => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, quotientSumMap_of, DirectSum.coeAlgHom_of,
    DirectSum.coeAlgHom_of]
  rfl

variable {I} in
theorem quotientSumMap_decompose_eq_zero (hI : I.IsHomogeneous ℬ) {p : P} (hp : p ∈ I) :
    quotientSumMap ℬ I (DirectSum.decompose ℬ p) = 0 := by
  classical
  rw [← DirectSum.sum_support_of (DirectSum.decompose ℬ p), map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [quotientSumMap_of]
  have h0 : quotientPieceMap ℬ I n (DirectSum.decompose ℬ p n) = 0 := by
    apply Subtype.ext
    rw [coe_quotientPieceMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI n hp)
  rw [h0, map_zero]

/-- The decomposition map of `P ⧸ I`. -/
noncomputable def quotientDecompose (hI : I.IsHomogeneous ℬ) :
    P ⧸ I →ₐ[k] ⨁ n, quotientPiece ℬ I n :=
  Ideal.Quotient.liftₐ I ((quotientSumMap ℬ I).comp (DirectSum.decomposeAlgEquiv ℬ).toAlgHom)
    fun _ hp => quotientSumMap_decompose_eq_zero ℬ hI hp

/-- The images of the pieces of a graded algebra grade the quotient by a homogeneous ideal. -/
@[instance_reducible]
noncomputable def quotientGradedAlgebra (hI : I.IsHomogeneous ℬ) :
    GradedAlgebra (quotientPiece ℬ I) :=
  GradedAlgebra.ofAlgHom _ (quotientDecompose ℬ I hI)
    (by
      refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun p => ?_)
      change DirectSum.coeAlgHom (quotientPiece ℬ I)
        (quotientSumMap ℬ I (DirectSum.decompose ℬ p)) = Ideal.Quotient.mk I p
      have h := AlgHom.congr_fun (coe_comp_quotientSumMap ℬ I) (DirectSum.decompose ℬ p)
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
      rw [h]
      change Ideal.Quotient.mk I (DirectSum.coeAlgHom ℬ (DirectSum.decompose ℬ p)) = _
      exact congrArg _ ((DirectSum.decompose ℬ).symm_apply_apply p))
    (by
      rintro n ⟨_, p, hp, rfl⟩
      change quotientSumMap ℬ I (DirectSum.decompose ℬ p) = _
      rw [DirectSum.decompose_of_mem ℬ hp, quotientSumMap_of]
      rfl)

end Quotient

section A1

variable (k : Type u) [Field k]

/-- Target for `Spec.A1ConeGradingExists`. -/
theorem a1ConeGradingExists : Spec.A1ConeGradingExists.{u} := by
  intro k _ a b c habc
  let w : Fin 3 → ℕ := ![a, b, c]
  let : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule k w) :=
    MvPolynomial.weightedGradedAlgebra k w
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) k) ∈
      MvPolynomial.weightedHomogeneousSubmodule k w (w i) := fun i =>
    (MvPolynomial.mem_weightedHomogeneousSubmodule k w _ _).mpr
      (MvPolynomial.isWeightedHomogeneous_X k w i)
  have hf : a1Eq k ∈ MvPolynomial.weightedHomogeneousSubmodule k w (2 * c) := by
    refine sub_mem ?_ ?_
    · have h := SetLike.GradedMul.mul_mem (hX 0) (hX 1)
      rwa [show w 0 + w 1 = 2 * c from habc] at h
    · have h := SetLike.pow_mem_graded 2 (hX 2)
      rwa [show 2 • w 2 = 2 * c from rfl] at h
  have hI : (Ideal.span {a1Eq k}).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule k w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨_, hf⟩
  exact ⟨quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w) (Ideal.span {a1Eq k}),
    quotientGradedAlgebra _ _ hI, mk_mem_quotientPiece (hX 0), mk_mem_quotientPiece (hX 1),
    mk_mem_quotientPiece (hX 2)⟩

end A1

end QHKernels.Examples

end
