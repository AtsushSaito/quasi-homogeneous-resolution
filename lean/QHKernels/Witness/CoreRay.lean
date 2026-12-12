module

/-
Witness/CoreRay.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/RouteCRay.lean.

Instance: `A = ℚ[x₀, x₁]` with the standard `ℤ`-grading (weights `(1, 1)`) and `χ = 2`.  The ray
subring `⊕_j A_{2j}` is `ℚ[x₀², x₀x₁, x₁²]`, the `A₁` cone; its model is the one constructed in
Resolution/Ray.lean (`rayAlgebra`, `rayGrading`).

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CoreRing
public import QHKernels.Resolution.Ray

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.RouteC

/-- The weights `(1, 1)` in `ℤ`. -/
def rayWeight : Fin 2 → ℤ := ![1, 1]

theorem rayChi_injective : Function.Injective fun j : ℕ => j • (2 : ℤ) := by
  intro i j h
  simp only [nsmul_eq_mul] at h
  omega

@[instance_reducible]
noncomputable def rayPlaneGradedAlgebra : GradedAlgebra (planeGrading rayWeight) :=
  MvPolynomial.weightedGradedAlgebra ℚ rayWeight

attribute [local instance] rayPlaneGradedAlgebra

@[instance_reducible]
noncomputable def rayModelGradedAlgebra :
    GradedAlgebra (rayGrading (planeGrading rayWeight) (2 : ℤ)) :=
  rayGrading.gradedAlgebra (planeGrading rayWeight) 2 rayChi_injective

theorem rayModel_isRaySubring :
    IsRaySubring (planeGrading rayWeight) (2 : ℤ) (rayGrading (planeGrading rayWeight) (2 : ℤ))
      ((rayAlgebra (planeGrading rayWeight) (2 : ℤ)).val : _ →+* Plane) := by
  refine ⟨Subtype.val_injective, fun j a =>
    ⟨?_, fun ha => ⟨⟨a, mem_rayAlgebra_of_mem _ _ ha⟩, ha, rfl⟩⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact hb

theorem raySubringExists : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (χ : ι)
    (_ : Function.Injective fun j : ℕ => j • χ), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    planeGrading rayWeight, rayPlaneGradedAlgebra, 2, rayChi_injective, trivial⟩⟩

theorem rayGradeZeroFiniteType : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (_ : Algebra.FiniteType k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    planeGrading rayWeight, rayPlaneGradedAlgebra, inferInstance, trivial⟩⟩

theorem raySubringFiniteTypeOver : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (χ : ι)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] A) (_ : Algebra.FiniteType k A) (_ : IsRaySubring 𝒜 χ ℬ (φ : S →+* A)), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    planeGrading rayWeight, rayPlaneGradedAlgebra, 2,
    rayAlgebra (planeGrading rayWeight) (2 : ℤ), inferInstance, inferInstance,
    rayGrading (planeGrading rayWeight) (2 : ℤ), rayModelGradedAlgebra,
    (rayAlgebra (planeGrading rayWeight) (2 : ℤ)).val, inferInstance, rayModel_isRaySubring,
    trivial⟩⟩

theorem raySubringFiniteType : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (χ : ι)
    (S : Type) (_ : CommRing S) (τ : Type) (_ : SetLike τ S) (_ : AddSubgroupClass τ S)
    (ℬ : ℕ → τ) (_ : GradedRing ℬ) (φ : S →+* A) (_ : Algebra.FiniteType k A)
    (_ : IsRaySubring 𝒜 χ ℬ φ), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    planeGrading rayWeight, rayPlaneGradedAlgebra, 2,
    rayAlgebra (planeGrading rayWeight) (2 : ℤ), inferInstance,
    Submodule ℚ (rayAlgebra (planeGrading rayWeight) (2 : ℤ)), inferInstance, inferInstance,
    rayGrading (planeGrading rayWeight) (2 : ℤ), rayModelGradedAlgebra,
    ((rayAlgebra (planeGrading rayWeight) (2 : ℤ)).val : _ →+* Plane), inferInstance,
    rayModel_isRaySubring, trivial⟩⟩

end QHKernels.Witness

end
