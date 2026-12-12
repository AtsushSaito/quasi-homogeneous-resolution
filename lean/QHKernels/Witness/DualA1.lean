module

/-
Witness/DualA1.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the statements
of Spec/OmegaDuality.lean and Spec/OmegaDualityCI.lean, and for
`Spec.CompleteIntersectionRationalOmega` (Spec/CompleteIntersection.lean).

Instances used.
* `CompleteIntersectionResidueMap`, `CompleteIntersectionTopTorsion`: `k = ℚ`, `N = 4`, `c = 2`,
  the two quadrics `x₀² + x₁² + x₂² + x₃²`, `x₀² + 2x₁² + 3x₂² + 4x₃²` (the cone over a `(2, 2)`
  complete intersection curve in `ℙ³`); for the second, `φ = (0, 1)`, `y = 0`.
* All the others: the `A_1` cone `ℚ[x, y, z] / (x y − z²)` with the standard grading `(1, 1, 1)`,
  viewed as a complete intersection with `c = 1`, `d = (2)` (as in Witness/CIA1.lean); the
  Jacobian condition comes from `completeIntersectionJacobianOfSmooth` and `QHSetting`; the
  generator of top forms is the residue map of `completeIntersectionTopFormGenerator`
  (`D = 2`, `a = 2 - 3 = -1`); the family is `x, y, z`; `n = 0`, `p = 2`.
  These are the case `c = 1`; no witness with `c ≥ 2` is given for them.
No witness is degenerate.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Witness.CIA1
public import QHKernels.OmegaDuality.CIMain

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.CompleteIntersection
  AlgebraicGeometry CategoryTheory

namespace Dual

/-- The two quadrics. -/
noncomputable def quadrics : Fin 2 → MvPolynomial (Fin 4) ℚ :=
  ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2,
    MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 1 ^ 2 + 3 * MvPolynomial.X 2 ^ 2 +
      4 * MvPolynomial.X 3 ^ 2]

/-- The `A_1` cone as a complete intersection with `c = 1`: grading, `QHSetting` and the Jacobian
condition. -/
theorem a1Data :
    ∃ (𝒜 : ℕ → Submodule ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {a1Eq ℚ})) (_ : GradedAlgebra 𝒜),
      (∀ i, Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ∈
        𝒜 ((![1, 1, 1] : Fin 3 → ℕ) i)) ∧
      QHSetting ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {a1Eq ℚ}) 𝒜 ∧
      (∀ i : Fin 3, ∃ m : ℕ, Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range (ciMinor (show 1 ≤ 3 by norm_num) (Ideal.span {a1Eq ℚ})
          (![a1Eq ℚ] : Fin 1 → MvPolynomial (Fin 3) ℚ)))) := by
  obtain ⟨𝒜, _, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨𝒜, inferInstance, hx, hQ, fun i =>
    OmegaDuality.completeIntersectionJacobianOfSmooth ℚ 3 1 ![a1Eq ℚ] Rat.a1CI_hreg _ _
      Rat.a1CI_hI _ (RouteC.puncturedSmoothAway ℚ _ 𝒜 hQ _
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Rat.a1Weights_pos i) (hx i)))⟩

end Dual

/-- Witness for `Spec.CompleteIntersectionResidueMap`: two quadrics in `ℚ[x₀..x₃]`. -/
theorem completeIntersectionResidueMap :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (N c : ℕ) (_ : c ≤ N)
      (f : Fin c → MvPolynomial (Fin N) k) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)), True) :=
  ⟨⟨ℚ, inferInstance, 4, 2, by norm_num, Dual.quadrics, _, rfl, trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionTopTorsion`: the same, `φ = (0, 1)`, `y = 0`. -/
theorem completeIntersectionTopTorsion :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (N c : ℕ) (_ : c ≤ N)
      (f : Fin c → MvPolynomial (Fin N) k) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : Fin (N - c) → Fin N)
      (_ : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c + 1) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k]), True) :=
  ⟨⟨ℚ, inferInstance, 4, 2, by norm_num, Dual.quadrics, _, rfl, ![0, 1], 0, trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionTopFormGenerator`: the `A_1` cone, `c = 1`. -/
theorem completeIntersectionTopFormGenerator :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (h : c ≤ N)
      (I : Ideal (MvPolynomial (Fin N) k)) (_ : I = Ideal.span (Set.range f))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i : Fin N, ∃ m : ℕ, Ideal.Quotient.mk I (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range (ciMinor h I f))), True) := by
  obtain ⟨𝒜, i, hx, -, hjac⟩ := Dual.a1Data
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, by norm_num, _,
    Rat.a1CI_hI, 𝒜, i, hx, hjac, trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionOmegaCechIff`: the same, `n = 0`, `p = 2`. -/
theorem completeIntersectionOmegaCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (h : c ≤ N)
      (I : Ideal (MvPolynomial (Fin N) k)) (_ : I = Ideal.span (Set.range f))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i : Fin N, ∃ m : ℕ, Ideal.Quotient.mk I (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range (ciMinor h I f))) (_ : ℤ) (p : ℕ) (_ : 2 ≤ p), True) := by
  obtain ⟨𝒜, i, hx, -, hjac⟩ := Dual.a1Data
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, by norm_num, _,
    Rat.a1CI_hI, 𝒜, i, hx, hjac, 0, 2, le_rfl, trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionRationalBothOfJacobian`: the `A_1` cone, `c = 1`. -/
theorem completeIntersectionRationalBothOfJacobian :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (hN : c + 2 ≤ N) (_ : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ I))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜)
      (_ : ∀ i : Fin N, ∃ m : ℕ, Ideal.Quotient.mk I (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range (ciMinor (Nat.le_of_add_right_le hN) I f))), True) := by
  obtain ⟨𝒜, i, hx, hQ, hjac⟩ := Dual.a1Data
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, Rat.a1CI_hd,
    Rat.a1CI_hreg, le_rfl, Rat.a1Weights_pos, _, Rat.a1CI_hI, a1ConeIsDomain ℚ, 𝒜, i, hx, hQ,
    hjac, trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionJacobianOfSmooth`: the `A_1` cone, `g = x̄`. -/
theorem completeIntersectionJacobianOfSmooth :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (f : Fin c → MvPolynomial (Fin N) k)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c ≤ N) (I : Ideal (MvPolynomial (Fin N) k)) (_ : I = Ideal.span (Set.range f))
      (g : MvPolynomial (Fin N) k ⧸ I) (_ : Algebra.Smooth k (Localization.Away g)), True) := by
  obtain ⟨𝒜, _, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![a1Eq ℚ], Rat.a1CI_hreg, by norm_num, _, Rat.a1CI_hI, _,
    RouteC.puncturedSmoothAway ℚ _ 𝒜 hQ _
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Rat.a1Weights_pos 0) (hx 0)), trivial⟩⟩

/-- Witness for `Spec.CompleteIntersectionRationalBoth`: the `A_1` cone, `c = 1`. -/
theorem completeIntersectionRationalBoth :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c + 2 ≤ N) (_ : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ I))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜), True) :=
  completeIntersectionRationalO

/-- Witness for `Spec.CompleteIntersectionRationalOmega`: the `A_1` cone, `c = 1`. -/
theorem completeIntersectionRationalOmega :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c + 2 ≤ N) (_ : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ I))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜), True) :=
  completeIntersectionRationalO

/-- Witness for `Spec.OmegaCechDuality`: the `A_1` cone, the residue map, `x, y, z`, `n = 0`,
`p = 2`. -/
theorem omegaCechDuality :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (D : ℕ) (a : ℤ)
      (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R) (J : Type) (_ : LinearOrder J) (f : J → R) (deg : J → ℕ)
      (_ : ∀ j, f j ∈ 𝒜 (deg j))
      (_ : ∀ n : ℤ, ∀ y ∈ kaehlerTopPieceInt k 𝒜 D n, ρ y ∈ natPieceInt 𝒜 (n + a))
      (_ : ∀ (j : J) (y : ⋀[R]^D Ω[R⁄k]), ρ y = 0 → ∃ m : ℕ, f j ^ m • y = 0)
      (_ : ∀ (j : J) (r : R), ∃ m : ℕ, ∃ y : ⋀[R]^D Ω[R⁄k], ρ y = f j ^ m * r)
      (_ : ℤ) (p : ℕ) (_ : 2 ≤ p), True) := by
  obtain ⟨𝒜, _, hx, -, hjac⟩ := Dual.a1Data
  obtain ⟨ρ, -, h1, h2, h3⟩ := OmegaDuality.completeIntersectionTopFormGenerator ℚ 3 1
    ![1, 1, 1] ![2] ![a1Eq ℚ] Rat.a1CI_hf (by norm_num) _ Rat.a1CI_hI 𝒜 hx hjac
  exact ⟨⟨ℚ, inferInstance, _, inferInstance, inferInstance, 𝒜, inferInstance, _, _, ρ, Fin 3,
    inferInstance, fun i => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i),
    ![1, 1, 1], hx, h1, fun j y => h2 _ _ (Rat.a1Weights_pos j) (hx j) y,
    fun j r => h3 _ _ (Rat.a1Weights_pos j) (hx j) r, 0, 2, le_rfl, trivial⟩⟩

/-- Witness for `Spec.GorensteinTypeRationalBoth`: the `A_1` cone, `D = 2`, the residue map
(`a = -1`). -/
theorem gorensteinTypeRationalBoth :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜)
      (D : ℕ) (_ : PuncturedTopTorsion k 𝒜 D) (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R)
      (_ : TopFormGenerator k 𝒜 D a ρ), True) := by
  obtain ⟨𝒜, _, hx, hQ, hjac⟩ := Dual.a1Data
  obtain ⟨ρ, -, hρ⟩ := OmegaDuality.completeIntersectionTopFormGenerator ℚ 3 1
    ![1, 1, 1] ![2] ![a1Eq ℚ] Rat.a1CI_hf (by norm_num) _ Rat.a1CI_hI 𝒜 hx hjac
  exact ⟨⟨ℚ, inferInstance, _, inferInstance, a1ConeIsDomain ℚ, inferInstance, 𝒜, inferInstance,
    hQ, _, OmegaDuality.ci_puncturedTopTorsion ℚ 3 1 ![1, 1, 1] ![a1Eq ℚ] (by norm_num) _
      Rat.a1CI_hI 𝒜 hx hjac, _, ρ, hρ, trivial⟩⟩

/-- Witness for `Spec.CMGorensteinTypeRational`: the same, the family `x, y, z`, the four
properties from `completeIntersectionLocalCohomology`. -/
theorem cmGorensteinTypeRational :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜)
      (D : ℕ) (_ : PuncturedTopTorsion k 𝒜 D) (a : ℤ) (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R)
      (_ : TopFormGenerator k 𝒜 D a ρ)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (f : J → R) (deg : J → ℕ)
      (_ : ∀ j, f j ∈ 𝒜 (deg j)) (_ : ∀ j, 0 < deg j)
      (_ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical)
      (_ : 2 ≤ D)
      (_ : ∀ p : ℕ, 2 ≤ p → p < D → ∀ n : ℤ, LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) p)
      (_ : ∀ n : ℤ, a < n → LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) D)
      (_ : ¬ LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) a) D)
      (_ : ∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) p), True) := by
  obtain ⟨𝒜, _, hx, hQ, hjac⟩ := Dual.a1Data
  obtain ⟨ρ, -, hρ⟩ := OmegaDuality.completeIntersectionTopFormGenerator ℚ 3 1
    ![1, 1, 1] ![2] ![a1Eq ℚ] Rat.a1CI_hf (by norm_num) _ Rat.a1CI_hI 𝒜 hx hjac
  obtain ⟨h1, h2, h3, h4⟩ := QHKernels.CompleteIntersection.completeIntersectionLocalCohomology ℚ 3 1 ![1, 1, 1] ![2]
    ![a1Eq ℚ] Rat.a1CI_hf Rat.a1CI_hd Rat.a1CI_hreg (by norm_num) _ Rat.a1CI_hI 𝒜 hx
  exact ⟨⟨ℚ, inferInstance, _, inferInstance, a1ConeIsDomain ℚ, inferInstance, 𝒜, inferInstance,
    hQ, _, OmegaDuality.ci_puncturedTopTorsion ℚ 3 1 ![1, 1, 1] ![a1Eq ℚ] (by norm_num) _
      Rat.a1CI_hI 𝒜 hx hjac, _, ρ, hρ, Fin 3, inferInstance, inferInstance,
    fun i => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i), ![1, 1, 1], hx,
    Rat.a1Weights_pos,
    (irrelevant_le_span_classes_ci ℚ 3 ![1, 1, 1] _ 𝒜 hx).trans Ideal.le_radical, by norm_num,
    fun p _ hp n => h1 p hp n, h2, h3, h4, trivial⟩⟩

end QHKernels.Witness

end
