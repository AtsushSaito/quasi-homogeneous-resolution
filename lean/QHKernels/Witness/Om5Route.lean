module

/-
Witness/Om5Route.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for
`RouteCStepOmegaCechIff` (Spec/RationalOmega2.lean), `RouteCStepOmegaTorsion`
(Spec/RationalOmega5Step.lean), `RouteCTheoremOmegaHypersurface`, `HypersurfaceRationalOmega`,
`HypersurfaceRationalBoth` (Spec/RationalOmega.lean).

Instances used.
* `RouteCStepOmegaCechIff`, `RouteCStepOmegaTorsion`: the `A_1` cone `ℚ[x, y, z] / (x y − z²)`
  with the weights `(1, 3, 2)`, the starting stage `Model.wtStart` (`A = R[s]`, not free on its
  good set), the step `Model.wtStep` from it, finite families of ray generators of the two
  stages, `d = 3 = dim R[s]`.  The hypothesis "`⋀⁴ Ω_{R[s]/ℚ}` is killed by powers of the ray
  generators" is shown (`Om5.start_torsion`): `⋀³ Ω_{R/ℚ}` is killed by powers of `x, y, z`
  (Jacobian condition), hence `⋀⁴ Ω_{R[s]/ℚ}` is, and the ray generators and `x, y, z` generate
  ideals with the same radical.
* `RouteCTheoremOmegaHypersurface`: the same cone and weights, `s = Model.wtStart`,
  `t = Model.wtFinal` (reached by at least one step, free), a ray model `(S, ℬ, φ, ψ)` of `t`,
  `i = 0`.
* `HypersurfaceRationalOmega`, `HypersurfaceRationalBoth`: the `A_1` cone with the standard
  grading `(1, 1, 1)` (the binders of `HypersurfaceRationalO`).

Auxiliary facts are in the namespace `QHKernels.Witness.Om5`.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Witness.RatRoute

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.Witness.Model
  AlgebraicGeometry

namespace Om5

/-- For a starting stage `R[s]` of the `A_1` cone with weights `(1, 3, 2)`: `⋀⁴ Ω_{R[s]/ℚ}` is
killed by powers of every family of ray generators. -/
theorem start_torsion (s : RouteCStage ℚ (A1Cone ℚ)) (hstart : s.IsStart a1Wt)
    {n : ℕ} (F : Fin n → s.A) (m : Fin n → ℕ) (hF : IsRayGenerators s.𝒜 s.χ F m) :
    KaehlerTopTorsion ℚ (3 + 1) F := by
  obtain ⟨-, -, -, -, hjac⟩ := Rat.a1Std
  have : IsDomain (MvPolynomial (Fin (2 + 1)) ℚ ⧸ Ideal.span {a1Eq ℚ}) := a1ConeIsDomain ℚ
  have hirr := @RationalO.irrelevant_le_span_classes ℚ _ (2 + 1) ![1, 3, 2] (a1Eq ℚ) a1Wt
    a1Wt.gradedAlgebra Rat.wt_mem
  obtain ⟨ℬ', _, n₀, g, dg, θ, hℬ, -, -, -, rfl⟩ := hstart
  have hsray := RationalO.start_isRayGenerators a1Wt ℬ' hℬ
    (fun j => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) ![1, 3, 2] Rat.wt_mem
    Rat.wt_pos (hirr.trans Ideal.le_radical)
  have htor1 := RationalOmega3.kaehlerTopTorsion_poly
    (fun j => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) 2
    (RationalOmega2.hypersurfaceKaehlerTopTorsion ℚ 2 (a1Eq ℚ) hjac)
  exact (RationalOmega3.rayOmegaRadicalIff ℚ _ ℤ ℬ' (1 : ℤ) (Fin (2 + 1)) _ ![1, 3, 2]
    (Fin n) F m hsray.1 hF.1 (hsray.2.trans hF.2.symm) 4).1 htor1

end Om5

/-- Witness for `Spec.RouteCStepOmegaCechIff`: see the header. -/
theorem routeCStepOmegaCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ) (_ : ∃ ρ ∈ Ρ, ρ ≠ 0) (D : RouteCStep s)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → s.A) (m : J → ℕ)
      (J' : Type) (_ : LinearOrder J') (_ : Finite J') (F' : J' → D.next.A) (m' : J' → ℕ)
      (_ : IsRayGenerators s.𝒜 s.χ F m) (_ : IsRayGenerators D.next.𝒜 D.next.χ F' m') (d : ℕ)
      (_ : KaehlerTopTorsion k (d + 1) F), True) := by
  obtain ⟨n, F, m, hF⟩ := Rat.exists_rayGenerators wtStart wtStart_valid
  obtain ⟨n', F', m', hF'⟩ := Rat.exists_rayGenerators wtStep.next wtStep_next_valid
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, Rat.wtΡ, wtStart,
    wtStart_valid, Rat.wtΡ_ne, wtStep, Fin n, inferInstance, inferInstance, F, m, Fin n',
    inferInstance, inferInstance, F', m', hF, hF', 3,
    Om5.start_torsion wtStart wtStart_isStart F m hF, trivial⟩⟩

/-- Witness for `Spec.RouteCStepOmegaTorsion`: the data of `routeCStepOmegaCechIff`. -/
theorem routeCStepOmegaTorsion :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ) (_ : ∃ ρ ∈ Ρ, ρ ≠ 0) (D : RouteCStep s)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → s.A) (m : J → ℕ)
      (J' : Type) (_ : LinearOrder J') (_ : Finite J') (F' : J' → D.next.A) (m' : J' → ℕ)
      (_ : IsRayGenerators s.𝒜 s.χ F m) (_ : IsRayGenerators D.next.𝒜 D.next.χ F' m') (d : ℕ)
      (_ : KaehlerTopTorsion k (d + 1) F), True) :=
  routeCStepOmegaCechIff

/-- Witness for `Spec.RouteCTheoremOmegaHypersurface`: see the header. -/
theorem routeCTheoremOmegaHypersurface :
    Nonempty (Σ' (k : Type) (_ : Field k) (M : ℕ) (w : Fin (M + 1) → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin (M + 1)) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d)
      (_ : f ≠ 0) (_ : 0 < d) (_ : 2 ≤ M) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) 𝒜)
      (s t : RouteCStage k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (_ : s.IsStart 𝒜)
      (_ : s.Valid {ρ : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} |
        ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n})
      (_ : RouteCReach s t) (_ : t.Free)
      (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
      (φ : S →ₐ[k] t.A) (ψ : (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) →+* ℬ 0)
      (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A)) (_ : ∀ ρ, φ (ψ ρ : S) = t.θ ρ) (_ : ℕ),
      True) := by
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists ℚ _ _ wtFinal wtFinal_valid
  exact ⟨⟨ℚ, inferInstance, 2, ![1, 3, 2], 4, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 3 2 rfl,
    a1Eq_ne_zero ℚ, by norm_num, le_rfl, Rat.wt_pos, a1ConeIsDomain ℚ, a1Wt, a1Wt.gradedAlgebra,
    Rat.wt_mem, ExamplesRational.a1Gen_ne_zero ℚ, a1Wt_qhSetting, wtStart, wtFinal,
    wtStart_isStart, wtStart_valid, wtFinal_reach, wtFinal_free, S, inferInstance, inferInstance,
    ℬ, inferInstance, φ, ψ, hray, hψ, 0, trivial⟩⟩

/-- Witness for `Spec.HypersurfaceRationalOmega`: the `A_1` cone over `ℚ` with the standard
grading (the binders are those of `Spec.HypersurfaceRationalO`). -/
theorem hypersurfaceRationalOmega :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 3 ≤ N) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜), True) :=
  hypersurfaceRationalO

/-- Witness for `Spec.HypersurfaceRationalBoth`: the `A_1` cone over `ℚ` with the standard
grading. -/
theorem hypersurfaceRationalBoth :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin N) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d) (_ : f ≠ 0)
      (_ : 0 < d) (_ : 3 ≤ N) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜), True) :=
  hypersurfaceRationalO

end QHKernels.Witness

end
