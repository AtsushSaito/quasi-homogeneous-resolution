module

/-
Resolution/ReesNorm.lean — auxiliary results for Spec/RouteCRees.lean, part (iv) (task T054 = M3 of
lean/PLAN-scheme-M.md; note docs/notes-ja/route-c-proof-2026-12-10.md §7, observation (★) and
the cited fact "a basis `df_i` of `Ω` gives an étale map from the polynomial ring").

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `gradedNorm 𝒜 g`: the circulant determinant `det (g_{i-j})`; it is of degree 0, a multiple of
  `g`, and congruent to `g^r` modulo any ideal containing `I`.  Target
  `fixedPointInvariantNeighbourhood`.
* `formallyEtale_of_mapBaseChange_bijective`: for `R → S → T` with `T` formally smooth over `R`
  and `T ⊗_S Ω_{S/R} → Ω_{T/R}` bijective, `T` is formally étale over `S` (Jacobi–Zariski).
* `derivLift`: a derivation `A → M` into a module over a formally étale `A`-algebra `T` extends
  to a `T`-linear map `Ω_{T/k} → M`.
-/
public import QHKernels.Spec.RouteCRees
public import QHKernels.Resolution.ReesFixed
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Algebra TensorProduct
open QHKernels.Spec (fixedIdeal)

universe u v

section Norm

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- The matrix of multiplication by `g` on `A ⊗ k[ZMod r]`: the circulant matrix `(g_{i-j})`. -/
noncomputable def normMatrix (g : A) : Matrix (ZMod r) (ZMod r) A :=
  Matrix.circulant fun c => GradedAlgebra.proj 𝒜 c g

/-- The norm of `g`: `det (g_{i-j})`. -/
noncomputable def gradedNorm (g : A) : A := (normMatrix 𝒜 g).det

theorem sum_proj (g : A) : ∑ c : ZMod r, GradedAlgebra.proj 𝒜 c g = g := by
  classical
  conv_rhs => rw [← sum_support_decompose 𝒜 g]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
  simpa using hc

theorem gradedNorm_mem (g : A) : gradedNorm 𝒜 g ∈ 𝒜 0 := by
  rw [gradedNorm, Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  have h : ∏ i, normMatrix 𝒜 g (σ i) i ∈ 𝒜 (∑ i : ZMod r, (σ i - i)) :=
    SetLike.prod_mem_graded _ _ _ fun i _ => by
      rw [normMatrix, Matrix.circulant_apply, GradedAlgebra.proj_apply]
      exact SetLike.coe_mem _
  have h0 : ∑ i : ZMod r, (σ i - i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => i), sub_self]
  rw [h0] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using h
  · simpa using neg_mem h

theorem dvd_gradedNorm (g : A) : g ∣ gradedNorm 𝒜 g := by
  have h1 : (normMatrix 𝒜 g).mulVec (fun _ => (1 : A)) = fun _ => g := by
    funext i
    simp only [Matrix.mulVec, dotProduct, normMatrix, Matrix.circulant_apply, mul_one]
    exact (Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => rfl).trans (sum_proj 𝒜 g)
  have h2 := congrArg (fun M : Matrix (ZMod r) (ZMod r) A => M.mulVec (fun _ => (1 : A)))
    (Matrix.adjugate_mul (normMatrix 𝒜 g))
  simp only [← Matrix.mulVec_mulVec, h1] at h2
  have h3 := congrFun h2 0
  refine ⟨((normMatrix 𝒜 g).adjugate.mulVec fun _ => (1 : A)) 0, ?_⟩
  have h4 : (normMatrix 𝒜 g).adjugate.mulVec (fun _ => g) =
      g • (normMatrix 𝒜 g).adjugate.mulVec (fun _ => (1 : A)) := by
    rw [← Matrix.mulVec_smul]; congr 1; funext i; simp
  rw [h4] at h3
  simpa [gradedNorm, Matrix.smul_mulVec, Matrix.one_mulVec] using h3.symm

theorem gradedNorm_notMem {q : Ideal A} [q.IsPrime] (hq : fixedIdeal 𝒜 ≤ q) {g : A}
    (hg : g ∉ q) : gradedNorm 𝒜 g ∉ q := by
  classical
  intro h
  have h1 : Ideal.Quotient.mk q (gradedNorm 𝒜 g) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [gradedNorm, RingHom.map_det] at h1
  have h2 : (Ideal.Quotient.mk q).mapMatrix (normMatrix 𝒜 g) =
      Matrix.diagonal fun _ => Ideal.Quotient.mk q g := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, normMatrix, Matrix.circulant_apply,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [sub_self]
      exact (Ideal.Quotient.eq.mpr (hq (sub_proj_zero_mem 𝒜 g))).symm
    · rw [Ideal.Quotient.eq_zero_iff_mem]
      apply hq
      refine mem_fixedIdeal_of_mem 𝒜 (sub_ne_zero.mpr hij) ?_
      rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _
  rw [h2, Matrix.det_diagonal, Finset.prod_const] at h1
  exact hg (Ideal.Quotient.eq_zero_iff_mem.mp ((pow_eq_zero_iff (Finset.card_ne_zero.mpr Finset.univ_nonempty)).mp h1))

end Norm

theorem fixedPointInvariantNeighbourhood : Spec.FixedPointInvariantNeighbourhood.{u} := by
  intro k _ A _ _ r _ 𝒜 _ q hq hI g hg
  exact ⟨gradedNorm 𝒜 g, gradedNorm_mem 𝒜 g, gradedNorm_notMem 𝒜 hI hg, dvd_gradedNorm 𝒜 g⟩

section Etale

/-- Jacobi–Zariski: if `T` is formally smooth over `R` and `T ⊗_S Ω_{S/R} → Ω_{T/R}` is
bijective, then `T` is formally étale over `S`. -/
theorem formallyEtale_of_mapBaseChange_bijective (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  refine ⟨?_, ?_⟩
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R S T x
    obtain ⟨z, rfl⟩ := h.2 y
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T _).mpr ⟨z, rfl⟩
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    have hδ : Algebra.H1Cotangent.δ R S T x = 0 := by
      apply h.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T x).mp hδ
    rw [Subsingleton.elim y 0, map_zero]

variable {k A T M : Type*} [CommRing k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
  [Algebra A T] [IsScalarTower k A T] [Algebra.FormallyEtale A T]
  [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M] [Module k M]
  [IsScalarTower k A M]

/-- A derivation `A → M` into a module over a formally étale `A`-algebra `T` extends to a
`T`-linear map `Ω_{T/k} → M`. -/
noncomputable def derivLift (D : Derivation k A M) : Ω[T⁄k] →ₗ[T] M :=
  (D.liftKaehlerDifferential.liftBaseChange T) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A T).symm.toLinearMap

theorem derivLift_D (D : Derivation k A M) (a : A) :
    derivLift (T := T) D (KaehlerDifferential.D k T (algebraMap A T a)) = D a := by
  simp [derivLift, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end Etale

end QHKernels.RouteC

end
