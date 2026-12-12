module

/-
Witness/GenOmega.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/GeneralOmega.lean and for `RouteCReachOmegaCechIff` (Spec/RationalOmega2.lean).

Instances used.
* `PuncturedTopTorsionOfSmooth`, `GeneralKaehlerTopTorsion`: the polynomial ring `ℚ[x, y]` with
  the standard grading, `D = 2`; the punctured plane `𝔸² ∖ 0 → Spec ℚ` is smooth of relative
  dimension `2` (open immersion followed by the standard smooth `Spec ℚ[x, y] → Spec ℚ`); the
  family `x, y` of degree `1`.
* `RouteCReachOmegaCechIff`: the `A_1` cone `ℚ[x, y, z] / (x y − z²)` with the weights `(1, 3, 2)`,
  `s = Model.wtStart`, `t = Model.wtFinal` (reached by `e ≥ 1` steps), finite families of ray
  generators, `d = 3`, torsion from `Om5.start_torsion`.
* `RouteCTheoremOmega`: the same cone and weights, `s = wtStart`, `t = wtFinal` (free), a ray
  model of `t`, the classes of `x, y, z`, `D = 2` with the torsion of `⋀³ Ω_{R/ℚ}` (Jacobian
  condition), `i = 0`.
* `GeneralRationalO`, `GeneralRationalOmega`, `GeneralRationalBoth`: the `A_1` cone with the
  weights `(1, 3, 2)` (`QHSetting`), `D = 2`, `PuncturedTopTorsion` from the Jacobian condition.
No witness is degenerate.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Witness.Om5Route
public import QHKernels.TopForms.General.Torsion

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.Witness.Model
  AlgebraicGeometry CategoryTheory

namespace GenOm

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The punctured plane over `ℚ` is smooth of relative dimension `2`. -/
theorem plane_smooth : SmoothOfRelativeDimension 2
    ((puncturedSpec (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))) := by
  have : SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)
  have h : SmoothOfRelativeDimension (0 + 2)
      ((puncturedSpec (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))) := inferInstance
  simpa using h

theorem X_mem (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℚ i)

/-- `⋀³ Ω` of the `A_1` cone is killed by powers of every element of `R_+`, weights `(1, 3, 2)`. -/
theorem a1Wt_torsion : PuncturedTopTorsion ℚ a1Wt 2 := by
  obtain ⟨-, -, -, -, hjac⟩ := Rat.a1Std
  exact GeneralOmega.puncturedTopTorsion_of_family _
    ((RationalO.irrelevant_le_span_classes ℚ 3 ![1, 3, 2] (a1Eq ℚ) a1Wt Rat.wt_mem).trans
      Ideal.le_radical)
    (RationalOmega2.hypersurfaceKaehlerTopTorsion ℚ 2 (a1Eq ℚ) hjac)

end GenOm

/-- Witness for `Spec.PuncturedTopTorsionOfSmooth`: `ℚ[x, y]`, standard grading, `D = 2`. -/
theorem puncturedTopTorsionOfSmooth :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (D : ℕ)
      (_ : SmoothOfRelativeDimension D
        ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance,
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ, MvPolynomial.gradedAlgebra, 2,
    GenOm.plane_smooth, trivial⟩⟩

/-- Witness for `Spec.GeneralKaehlerTopTorsion`: as above, with the family `x, y`. -/
theorem generalKaehlerTopTorsion :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (D : ℕ)
      (_ : SmoothOfRelativeDimension D
        ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))))
      (J : Type) (f : J → R) (deg : J → ℕ) (_ : ∀ j, f j ∈ 𝒜 (deg j)) (_ : ∀ j, 0 < deg j),
      True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance,
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ, MvPolynomial.gradedAlgebra, 2,
    GenOm.plane_smooth, Fin 2, MvPolynomial.X, fun _ => 1, GenOm.X_mem, fun _ => one_pos,
    trivial⟩⟩

/-- Witness for `Spec.RouteCReachOmegaCechIff`: see the header. -/
theorem routeCReachOmegaCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s t : RouteCStage k R) (e : ℕ) (_ : s.Valid Ρ) (_ : ∃ ρ ∈ Ρ, ρ ≠ 0)
      (_ : RouteCReachIn s t e)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → s.A) (m : J → ℕ)
      (J' : Type) (_ : LinearOrder J') (_ : Finite J') (F' : J' → t.A) (m' : J' → ℕ)
      (_ : IsRayGenerators s.𝒜 s.χ F m) (_ : IsRayGenerators t.𝒜 t.χ F' m') (d : ℕ)
      (_ : KaehlerTopTorsion k (d + 1) F), True) := by
  obtain ⟨e, he⟩ := (RationalOmega2.routeCReachIffIn ℚ _ wtStart wtFinal).mp wtFinal_reach
  obtain ⟨n, F, m, hF⟩ := Rat.exists_rayGenerators wtStart wtStart_valid
  obtain ⟨n', F', m', hF'⟩ := Rat.exists_rayGenerators wtFinal wtFinal_valid
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, Rat.wtΡ, wtStart, wtFinal, e,
    wtStart_valid, Rat.wtΡ_ne, he, Fin n, inferInstance, inferInstance, F, m, Fin n',
    inferInstance, inferInstance, F', m', hF, hF', 3,
    Om5.start_torsion wtStart wtStart_isStart F m hF, trivial⟩⟩

/-- Witness for `Spec.RouteCTheoremOmega`: see the header. -/
theorem routeCTheoremOmega :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (s t : RouteCStage k R) (_ : s.IsStart 𝒜)
      (_ : s.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}) (_ : RouteCReach s t)
      (_ : t.Free) (_ : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0)
      (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0) (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A))
      (_ : ∀ ρ, φ (ψ ρ : S) = t.θ ρ)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (f : J → R) (deg : J → ℕ)
      (_ : ∀ j, f j ∈ 𝒜 (deg j)) (_ : ∀ j, 0 < deg j)
      (_ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical)
      (D : ℕ) (_ : KaehlerTopTorsion k (D + 1) f) (_ : ℕ), True) := by
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists ℚ _ _ wtFinal wtFinal_valid
  obtain ⟨-, -, -, -, hjac⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, a1Wt, inferInstance, wtStart,
    wtFinal, wtStart_isStart, wtStart_valid, wtFinal_reach, wtFinal_free,
    ⟨3, by norm_num, _, Rat.wt_mem 1, a1Gen_ne_zero 1⟩, S, inferInstance, inferInstance, ℬ,
    inferInstance, φ, ψ, hray, hψ, Fin 3, inferInstance, inferInstance,
    fun i => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i), ![1, 3, 2], Rat.wt_mem,
    Rat.wt_pos,
    (RationalO.irrelevant_le_span_classes ℚ 3 ![1, 3, 2] (a1Eq ℚ) a1Wt Rat.wt_mem).trans
      Ideal.le_radical, 2, RationalOmega2.hypersurfaceKaehlerTopTorsion ℚ 2 (a1Eq ℚ) hjac, 0,
    trivial⟩⟩

/-- Witness for `Spec.GeneralRationalO`: the `A_1` cone, weights `(1, 3, 2)`. -/
theorem generalRationalO :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜),
      True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, a1ConeIsDomain ℚ, inferInstance, a1Wt,
    inferInstance, a1Wt_qhSetting, trivial⟩⟩

/-- Witness for `Spec.GeneralRationalOmega`: the `A_1` cone, weights `(1, 3, 2)`, `D = 2`. -/
theorem generalRationalOmega :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜)
      (D : ℕ) (_ : PuncturedTopTorsion k 𝒜 D), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, a1ConeIsDomain ℚ, inferInstance, a1Wt,
    inferInstance, a1Wt_qhSetting, 2, GenOm.a1Wt_torsion, trivial⟩⟩

/-- Witness for `Spec.GeneralRationalBoth`: as for `GeneralRationalOmega`. -/
theorem generalRationalBoth :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (_ : QHSetting k R 𝒜)
      (D : ℕ) (_ : PuncturedTopTorsion k 𝒜 D), True) :=
  generalRationalOmega

end QHKernels.Witness

end
