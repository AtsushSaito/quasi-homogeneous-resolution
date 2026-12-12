module

/-
Witness/CIA1.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the statements of
Spec/CompleteIntersection.lean: each theorem is one choice of all the binders of the proposition
that satisfies all its hypotheses.

Instance used: the `A_1` cone `ℚ[x, y, z] / (x y − z²)` with the standard grading `(1, 1, 1)`,
viewed as a complete intersection with `c = 1`, `f = (x y − z²)`, `d = (2)`.  These witnesses are
the case `c = 1` (a hypersurface); no witness with `c ≥ 2` is given.  For
`CechRegularElementStep`: `M = ℚ[x, y, z]` (as the quotient by the zero ideal), graded by degree,
`g = x y − z²`, `d = 2`, `D = 3`, `a = -3`.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.CompleteIntersection.Poly
public import QHKernels.Witness.RatA1

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.CompleteIntersection
open scoped Pointwise

theorem Rat.a1CI_hf : ∀ j, MvPolynomial.IsWeightedHomogeneous (![1, 1, 1] : Fin 3 → ℕ)
    ((![a1Eq ℚ] : Fin 1 → MvPolynomial (Fin 3) ℚ) j) ((![2] : Fin 1 → ℕ) j) := by
  intro j
  fin_cases j
  exact isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl

theorem Rat.a1CI_hd : ∀ j, 0 < (![2] : Fin 1 → ℕ) j := by
  intro j
  fin_cases j
  exact two_pos

theorem Rat.a1CI_hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℚ)
    (List.ofFn (![a1Eq ℚ] : Fin 1 → MvPolynomial (Fin 3) ℚ)) := by
  rw [show List.ofFn (![a1Eq ℚ] : Fin 1 → MvPolynomial (Fin 3) ℚ) = [a1Eq ℚ] from rfl,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  exact fun a b h => mul_left_cancel₀ (a1Eq_ne_zero ℚ) h

theorem Rat.a1CI_hI : Ideal.span {a1Eq ℚ} =
    Ideal.span (Set.range (![a1Eq ℚ] : Fin 1 → MvPolynomial (Fin 3) ℚ)) := by
  simp

theorem cechRegularElementStep :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (J : Type) (_ : LinearOrder J) (x : J → R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M) (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ)
      (g : R) (d : ℤ) (D : ℕ) (a : ℤ)
      (_ : ∀ (j : J) (i : ℤ), ∀ m ∈ 𝒢 i, x j • m ∈ 𝒢 (i + e j))
      (_ : ∀ i : ℤ, ∀ m ∈ 𝒢 i, g • m ∈ 𝒢 (i + d))
      (_ : ∀ (i : ℤ) (m : M), g • m ∈ 𝒢 i → m ∈ 𝒢 (i - d))
      (_ : IsSMulRegular M g) (_ : 0 < d) (_ : 1 ≤ D)
      (_ : ∀ p : ℕ, p < D → ∀ n : ℤ, LocCechExactAt x M (locCechPiece x M 𝒢 e n) p)
      (_ : ∀ n : ℤ, a < n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) D)
      (_ : ¬ LocCechExactAt x M (locCechPiece x M 𝒢 e a) D)
      (_ : ∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) p),
      True) := by
  let w : Fin 3 → ℕ := ![1, 1, 1]
  let f : Fin 1 → MvPolynomial (Fin 3) ℚ := ![a1Eq ℚ]
  have hfz : a1Eq ℚ ∈ wpiece (k := ℚ) w ((2 : ℕ) : ℤ) :=
    isWeightedHomogeneous_wz (isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl)
  have hreg : IsSMulRegular (MvPolynomial (Fin 3) ℚ ⧸ ciI f 0) (a1Eq ℚ) :=
    ciI_regular f Rat.a1CI_hreg (j := 0) one_pos
  obtain ⟨h1, h2, h3, h4⟩ := fourProps_base (k := ℚ) w f
  exact ⟨⟨MvPolynomial (Fin 3) ℚ, inferInstance, Fin 3, inferInstance,
    fun i => MvPolynomial.X i, MvPolynomial (Fin 3) ℚ ⧸ ciI f 0, inferInstance, inferInstance,
    qPiece w (ciI f 0), wz w, a1Eq ℚ, ((2 : ℕ) : ℤ), 3, _,
    fun l i m hm => qPiece_X w _ i l m hm, fun i m hm => qPiece_smul w _ hfz i m hm,
    ci_sat w _ (ciI_homogeneous w f ![2] Rat.a1CI_hf 0) hfz hreg, hreg, by norm_num,
    by norm_num, h1, h2, h3, h4, trivial⟩⟩

theorem completeIntersectionLocalCohomology :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c ≤ N) (I : Ideal (MvPolynomial (Fin N) k)) (_ : I = Ideal.span (Set.range f))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)), True) := by
  obtain ⟨𝒜, i, hx, -⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, Rat.a1CI_hd,
    Rat.a1CI_hreg, by norm_num, _, Rat.a1CI_hI, 𝒜, i, hx, trivial⟩⟩

theorem completeIntersectionLocCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c + 2 ≤ N) (I : Ideal (MvPolynomial (Fin N) k)) (_ : I = Ideal.span (Set.range f))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)), True) := by
  obtain ⟨𝒜, i, hx, -⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, Rat.a1CI_hd,
    Rat.a1CI_hreg, le_rfl, _, Rat.a1CI_hI, 𝒜, i, hx, trivial⟩⟩

theorem completeIntersectionRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
      (f : Fin c → MvPolynomial (Fin N) k)
      (_ : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (_ : ∀ j, 0 < d j)
      (_ : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
      (_ : c + 2 ≤ N) (_ : ∀ i, 0 < w i) (I : Ideal (MvPolynomial (Fin N) k))
      (_ : I = Ideal.span (Set.range f)) (_ : IsDomain (MvPolynomial (Fin N) k ⧸ I))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜), True) := by
  obtain ⟨𝒜, i, hx, hQ⟩ := Rat.a1Hypersurface
  exact ⟨⟨ℚ, inferInstance, 3, 1, ![1, 1, 1], ![2], ![a1Eq ℚ], Rat.a1CI_hf, Rat.a1CI_hd,
    Rat.a1CI_hreg, le_rfl, Rat.a1Weights_pos, _, Rat.a1CI_hI, a1ConeIsDomain ℚ, 𝒜, i, hx, hQ,
    trivial⟩⟩

end QHKernels.Witness

end
