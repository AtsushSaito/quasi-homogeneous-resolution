module

/-
Witness/RatRees.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the étale
local model statements of Spec/RationalOmega3Step.lean: `ReesEtaleTopFormEquiv`,
`ReesOmegaCechLocalModel`, `ReesOmegaLocalDegreeZero`.

Instance used: `B = ℚ[X_0, X_1]` over itself (the identity is étale), `r = 2`, the `ZMod 2`-grading
with weights `(1, 0)` (the fixed locus is the line `X_0 = 0`), and the coordinates `τ = T⁻¹`,
`Y_i = X_i T^{ω_i}` of the weighted Rees algebra.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Spec.RationalOmega3Step
public import QHKernels.Resolution.ReesBaseChange
public import QHKernels.Resolution.ReesMonomial
public import QHKernels.Resolution.ReesFixed

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec LaurentPolynomial

/-- The weights `(1, 0)` in `ZMod 2`. -/
def Rat.reesW : Fin 2 → ZMod 2 := ![1, 0]

/-- The `ZMod 2`-grading of `ℚ[X_0, X_1]` with weights `(1, 0)`. -/
noncomputable abbrev Rat.reesGr : ZMod 2 → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ Rat.reesW

noncomputable instance Rat.reesGrGraded : GradedAlgebra Rat.reesGr :=
  MvPolynomial.weightedGradedAlgebra ℚ Rat.reesW

theorem Rat.reesX_mem (i : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i) ∈
      Rat.reesGr (Rat.reesW i) :=
  MvPolynomial.isWeightedHomogeneous_X ℚ Rat.reesW i

theorem Rat.reesFixed :
    fixedIdeal Rat.reesGr = Ideal.span (Set.range fun i : {i // Rat.reesW i ≠ 0} =>
      algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i)) :=
  RouteC.fixedIdeal_eq_span_generators Rat.reesGr MvPolynomial.X Rat.reesW Rat.reesX_mem
    MvPolynomial.adjoin_range_X

/-- `τ = T⁻¹`. -/
noncomputable def Rat.reesTau : weightedReesAdjoin Rat.reesGr 1 :=
  ⟨T (-1), by simpa using RouteC.T_mem_rees Rat.reesGr 1⟩

/-- `Y_i = X_i T^{ω_i}`. -/
noncomputable def Rat.reesY (i : Fin 2) : weightedReesAdjoin Rat.reesGr 1 :=
  ⟨C (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i)) *
    T ((Rat.reesW i).val : ℤ), RouteC.C_mul_T_mem_rees Rat.reesGr 1 (Rat.reesX_mem i)⟩

/-- The constants `X_i`. -/
noncomputable def Rat.reesC (i : Fin 2) : weightedReesAdjoin Rat.reesGr 1 :=
  ⟨C (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i)),
    RouteC.C_mem_rees_one Rat.reesGr _⟩

/-- The coordinates `k[Y, τ] → B′`. -/
noncomputable def Rat.reesPsi :
    MvPolynomial (Option (Fin 2)) ℚ →ₐ[ℚ] weightedReesAdjoin Rat.reesGr 1 :=
  MvPolynomial.aeval fun o => o.elim Rat.reesTau Rat.reesY

theorem reesEtaleTopFormEquiv :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ) (N : ℕ)
      (w : Fin N → ZMod r) (_ : Algebra (MvPolynomial (Fin N) k) B)
      (_ : IsScalarTower k (MvPolynomial (Fin N) k) B)
      (_ : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
      (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
        algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
      (_ : Algebra.Etale (MvPolynomial (Fin N) k) B)
      (ψ : MvPolynomial (Option (Fin N)) k →ₐ[k] weightedReesAdjoin ℬ 1)
      (_ : (ψ (MvPolynomial.X none) : B[T;T⁻¹]) = T (-1))
      (_ : ∀ i, (ψ (MvPolynomial.X (some i)) : B[T;T⁻¹]) =
        C (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)) * T ((w i).val : ℤ)),
      True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, 2, inferInstance,
    Rat.reesGr, Rat.reesGrGraded, 2, Rat.reesW, inferInstance, inferInstance, Rat.reesX_mem,
    Rat.reesFixed, inferInstance, Rat.reesPsi,
    by simp [Rat.reesPsi, Rat.reesTau], fun i => by simp [Rat.reesPsi, Rat.reesY], trivial⟩⟩

theorem reesOmegaCechLocalModel :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ) (N : ℕ)
      (w : Fin N → ZMod r) (_ : Algebra (MvPolynomial (Fin N) k) B)
      (_ : IsScalarTower k (MvPolynomial (Fin N) k) B)
      (_ : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
      (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
        algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
      (_ : Algebra.Etale (MvPolynomial (Fin N) k) B)
      (y : {i : Fin N // w i ≠ 0} → weightedReesAdjoin ℬ 1)
      (_ : ∀ i, (y i : B[T;T⁻¹]) =
        C (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i.1)) * T ((w i.1).val : ℤ))
      (n : ℤ) (_ : -1 < n) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, 2, inferInstance,
    Rat.reesGr, Rat.reesGrGraded, 2, Rat.reesW, inferInstance, inferInstance, Rat.reesX_mem,
    Rat.reesFixed, inferInstance, fun i => Rat.reesY i.1, fun _ => rfl, 0, by norm_num, 1,
    trivial⟩⟩

theorem reesOmegaLocalDegreeZero :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ) (N : ℕ)
      (w : Fin N → ZMod r) (_ : Algebra (MvPolynomial (Fin N) k) B)
      (_ : IsScalarTower k (MvPolynomial (Fin N) k) B)
      (_ : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
      (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
        algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
      (_ : Algebra.Etale (MvPolynomial (Fin N) k) B)
      (τ : weightedReesAdjoin ℬ 1) (c : Fin N → weightedReesAdjoin ℬ 1)
      (_ : (τ : B[T;T⁻¹]) = T (-1))
      (_ : ∀ i, (c i : B[T;T⁻¹]) = C (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
      (_ : ⋀[weightedReesAdjoin ℬ 1]^(N + 1) Ω[weightedReesAdjoin ℬ 1⁄k]), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, 2, inferInstance,
    Rat.reesGr, Rat.reesGrGraded, 2, Rat.reesW, inferInstance, inferInstance, Rat.reesX_mem,
    Rat.reesFixed, inferInstance, Rat.reesTau, Rat.reesC, rfl, fun _ => rfl,
    exteriorPower.ιMulti _ 3 (fun j => KaehlerDifferential.D ℚ _
      (Fin.lastCases Rat.reesTau Rat.reesY j)), trivial⟩⟩

end QHKernels.Witness

end
