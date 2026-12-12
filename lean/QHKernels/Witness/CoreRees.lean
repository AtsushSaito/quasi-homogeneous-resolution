module

/-
Witness/CoreRees.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/RouteCRees.lean.

Instance (all statements): `k = ℚ`, `A = ℚ[x₀, x₁]`, `r = 2`, both variables of degree
`1 ∈ ZMod 2` (the action of `μ₂` by `−1`, whose quotient is the `A₁` cone).  The fixed ideal is
`(x₀, x₁)`; the prime `q ⊇ I` is the origin; the element of `I ∩ A₀` is `x₀ x₁`; the element
`g ∉ q` is `1 + x₀`.  In `WeightedReesEtaleOverMonomial` the étale algebra over the monomial model
is the monomial model itself.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CoreRing
public import QHKernels.Resolution.ReesFixed
public import QHKernels.Resolution.ReesSmooth

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec LaurentPolynomial

/-- The weights `(1, 1)` in `ZMod 2`. -/
def muWeight : Fin 2 → ZMod 2 := ![1, 1]

@[instance_reducible]
noncomputable def muGradedAlgebra : GradedAlgebra (planeGrading muWeight) :=
  MvPolynomial.weightedGradedAlgebra ℚ muWeight

attribute [local instance] muGradedAlgebra

/-- The origin of the plane, as the kernel of "constant coefficient". -/
noncomputable def planeOrigin : Ideal Plane :=
  RingHom.ker (MvPolynomial.constantCoeff : Plane →+* ℚ)

theorem planeOrigin_isPrime : planeOrigin.IsPrime := RingHom.ker_isPrime _

theorem mu_fixedIdeal_le_origin : fixedIdeal (planeGrading muWeight) ≤ planeOrigin := by
  refine Ideal.span_le.2 ?_
  rintro a ⟨c, hc, ha⟩
  exact constantCoeff_eq_zero_of_mem muWeight hc ha

theorem one_add_X_notMem_origin : (1 + MvPolynomial.X 0 : Plane) ∉ planeOrigin := by
  intro h
  have h' : MvPolynomial.constantCoeff (1 + MvPolynomial.X 0 : Plane) = 0 := h
  simp at h'

theorem mu_fixedIdeal_eq : fixedIdeal (planeGrading muWeight) =
    Ideal.span (Set.range fun i : {i // muWeight i ≠ 0} => (MvPolynomial.X i.1 : Plane)) :=
  RouteC.fixedIdeal_eq_span_generators (planeGrading muWeight) MvPolynomial.X muWeight
    (X_mem_planeGrading muWeight) adjoin_range_X_plane

theorem X_mul_X_mem_fixedIdeal :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : Plane) ∈ fixedIdeal (planeGrading muWeight) :=
  Ideal.mul_mem_right _ _
    (Ideal.subset_span ⟨muWeight 0, by decide, X_mem_planeGrading muWeight 0⟩)

theorem X_mul_X_mem_zero :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : Plane) ∈ planeGrading muWeight 0 := by
  have h := MvPolynomial.IsWeightedHomogeneous.mul (MvPolynomial.isWeightedHomogeneous_X ℚ muWeight 0)
    (MvPolynomial.isWeightedHomogeneous_X ℚ muWeight 1)
  have h0 : muWeight 0 + muWeight 1 = 0 := by decide
  rw [h0] at h
  exact h

theorem mu_rees_formallySmooth :
    Algebra.FormallySmooth ℚ (weightedReesAdjoin (planeGrading muWeight) 1) :=
  (RouteC.extendedWeightedReesSmooth ℚ Plane 2 (planeGrading muWeight) inferInstance).1

theorem fixedLocusFormallySmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddMonoid ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.FormallySmooth k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    planeGrading muWeight, muGradedAlgebra, inferInstance, trivial⟩⟩

theorem fixedLocusSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
    (_ : GradedAlgebra 𝒜) (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    planeGrading muWeight, muGradedAlgebra, inferInstance, trivial⟩⟩

theorem fixedIdealDegreeZeroLeSq : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddMonoid ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜)
    (a : A) (_ : a ∈ fixedIdeal 𝒜) (_ : a ∈ 𝒜 0), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    planeGrading muWeight, muGradedAlgebra, MvPolynomial.X 0 * MvPolynomial.X 1,
    X_mul_X_mem_fixedIdeal, X_mul_X_mem_zero, trivial⟩⟩

theorem fixedConormalSplit : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (ι : Type) (_ : AddMonoid ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.FormallySmooth k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    planeGrading muWeight, muGradedAlgebra, inferInstance, trivial⟩⟩

theorem monomialWeightedRees : Nonempty (Σ' (k : Type) (_ : CommRing k) (σ : Type) (r : ℕ) (_ : NeZero r)
    (w : σ → ZMod r) (𝒢 : ZMod r → Submodule k (MvPolynomial σ k)) (_ : GradedAlgebra 𝒢)
    (_ : ∀ i, (MvPolynomial.X i : MvPolynomial σ k) ∈ 𝒢 (w i)) (s : ℕ) (_ : s ∣ r), True) :=
  ⟨⟨ℚ, inferInstance, Fin 2, 2, inferInstance, muWeight, planeGrading muWeight, muGradedAlgebra,
    X_mem_planeGrading muWeight, 2, dvd_rfl, trivial⟩⟩

theorem monomialWeightedReesSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (σ : Type) (_ : Finite σ) (r : ℕ)
    (_ : NeZero r) (w : σ → ZMod r) (𝒢 : ZMod r → Submodule k (MvPolynomial σ k))
    (_ : GradedAlgebra 𝒢) (_ : ∀ i, (MvPolynomial.X i : MvPolynomial σ k) ∈ 𝒢 (w i)) (s : ℕ)
    (_ : s ∣ r), True) :=
  ⟨⟨ℚ, inferInstance, Fin 2, inferInstance, 2, inferInstance, muWeight, planeGrading muWeight,
    muGradedAlgebra, X_mem_planeGrading muWeight, 2, dvd_rfl, trivial⟩⟩

theorem weightedReesGeneratedOverBase : Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B)
    (_ : Algebra k B) (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ)
    (σ : Type) (w : σ → ZMod r) (f : σ → B) (_ : ∀ i, f i ∈ ℬ (w i))
    (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} => f i)), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    Fin 2, muWeight, MvPolynomial.X, X_mem_planeGrading muWeight, mu_fixedIdeal_eq, trivial⟩⟩

theorem weightedReesEtaleOverMonomial : Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B)
    (_ : Algebra k B) (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ)
    (σ : Type) (w : σ → ZMod r) (_ : Algebra (MvPolynomial σ k) B)
    (_ : IsScalarTower k (MvPolynomial σ k) B)
    (_ : ∀ i, algebraMap (MvPolynomial σ k) B (MvPolynomial.X i) ∈ ℬ (w i))
    (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial σ k) B (MvPolynomial.X i)))
    (_ : Algebra.Etale (MvPolynomial σ k) B), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    Fin 2, muWeight, Algebra.id Plane, inferInstance, X_mem_planeGrading muWeight, mu_fixedIdeal_eq,
    inferInstance, trivial⟩⟩

theorem linearisation : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.Smooth k A) (q : Ideal A) (_ : q.IsPrime) (_ : fixedIdeal 𝒜 ≤ q), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    inferInstance, planeOrigin, planeOrigin_isPrime, mu_fixedIdeal_le_origin, trivial⟩⟩

theorem homogeneousEtaleCoordinates : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.Smooth k A) (q : Ideal A) (_ : q.IsPrime) (_ : fixedIdeal 𝒜 ≤ q), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    inferInstance, planeOrigin, planeOrigin_isPrime, mu_fixedIdeal_le_origin, trivial⟩⟩

theorem fixedPointInvariantNeighbourhood : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (q : Ideal A) (_ : q.IsPrime) (_ : fixedIdeal 𝒜 ≤ q) (g : A) (_ : g ∉ q), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    planeOrigin, planeOrigin_isPrime, mu_fixedIdeal_le_origin, 1 + MvPolynomial.X 0,
    one_add_X_notMem_origin, trivial⟩⟩

theorem extendedWeightedReesSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    inferInstance, trivial⟩⟩

theorem weightedReesDescent : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.FormallySmooth k (weightedReesAdjoin 𝒜 1)), True) :=
  ⟨⟨ℚ, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    mu_rees_formallySmooth, trivial⟩⟩

theorem weightedReesSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (_ : IsNoetherianRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, inferInstance, Plane, inferInstance, inferInstance, 2, inferInstance, planeGrading muWeight, muGradedAlgebra,
    inferInstance, trivial⟩⟩

end QHKernels.Witness

end
