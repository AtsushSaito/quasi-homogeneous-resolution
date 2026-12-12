module

/-
Witness/RatRoute.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the route C
statements of Spec/RationalO.lean (`RouteCStageRayGenerators`, `RouteCStepCechIff`,
`RouteCReachCechIff`, `RouteCTheoremO`), for the hypersurface statements of
Spec/RationalOmega.lean and Spec/RationalOmega2.lean, and for `RouteCReachInRank`,
`ReesStartOmegaCech`, `RayProjOmegaCechIff`, `RayProjOmegaPieceIso`.

Instances used, all over `ℚ` and for the `A_1` cone `ℚ[x, y, z] / (x y − z²)`:
* weights `(1, 3, 2)` (Witness/ModelLib.lean): the starting stage `wtStart` is not free, `wtStep`
  is a step from it, `wtFinal` a free valid stage reachable from it — for the route C statements;
* weights `(1, 1, 1)`: the hypersurface statements, and the starting stage `R[s]`, which is free
  on its good set — for the two `RayProjOmega…` statements (final stage reached in `0` steps).

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Witness.ModelLib
public import QHKernels.Witness.RatA1
public import QHKernels.StructureSheaf.Reach
public import QHKernels.StructureSheaf.TheoremO
public import QHKernels.StructureSheaf.HypTop
public import QHKernels.TopForms.Hypersurface.HypOmega
public import QHKernels.TopForms.Chain.Assemble
public import QHKernels.TopForms.ProjStart.Start
public import QHKernels.TopForms.ProjStart.RadicalIff
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.Foundations.ProjCoh.RayProj
public import QHKernels.Resolution.M2Rees
public import QHKernels.Resolution.Ray
public import QHKernels.Resolution.ModelStart
public import QHKernels.TopForms.ProjStart.StartKaehler

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.Witness.Model
  AlgebraicGeometry

/-! ### Weights `(1, 3, 2)`: the route C statements -/

/-- The non-zero homogeneous elements of positive degree, weights `(1, 3, 2)`. -/
abbrev Rat.wtΡ : Set (A1Cone ℚ) := {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ a1Wt n}

theorem Rat.wtΡ_ne : ∃ ρ ∈ Rat.wtΡ, ρ ≠ 0 := ⟨_, a1Wt_gen_one_mem, a1Gen_ne_zero 1⟩

/-- A valid stage has a finite family of ray generators. -/
theorem Rat.exists_rayGenerators {Ρ : Set (A1Cone ℚ)} (s : RouteCStage ℚ (A1Cone ℚ))
    (hs : s.Valid Ρ) : ∃ (n : ℕ) (F : Fin n → s.A) (m : Fin n → ℕ),
      IsRayGenerators s.𝒜 s.χ F m := by
  obtain ⟨n, F, m, -, hF, hspan⟩ := RationalO.routeCStageRayGenerators ℚ _ Ρ s hs
  exact ⟨n, F, m, hF, congrArg Ideal.radical hspan⟩

theorem routeCStageRayGenerators :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ), True) :=
  ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, Rat.wtΡ, wtStart, wtStart_valid,
    trivial⟩⟩

theorem routeCStepCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s : RouteCStage k R) (_ : s.Valid Ρ) (_ : ∃ ρ ∈ Ρ, ρ ≠ 0) (D : RouteCStep s)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → s.A) (m : J → ℕ)
      (J' : Type) (_ : LinearOrder J') (_ : Finite J') (F' : J' → D.next.A) (m' : J' → ℕ)
      (_ : IsRayGenerators s.𝒜 s.χ F m) (_ : IsRayGenerators D.next.𝒜 D.next.χ F' m') (_ : ℕ),
      True) := by
  obtain ⟨n, F, m, hF⟩ := Rat.exists_rayGenerators wtStart wtStart_valid
  obtain ⟨n', F', m', hF'⟩ := Rat.exists_rayGenerators wtStep.next wtStep_next_valid
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, Rat.wtΡ, wtStart,
    wtStart_valid, Rat.wtΡ_ne, wtStep, Fin n, inferInstance, inferInstance, F, m, Fin n',
    inferInstance, inferInstance, F', m', hF, hF', 2, trivial⟩⟩

theorem routeCReachCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (s t : RouteCStage k R) (_ : s.Valid Ρ) (_ : ∃ ρ ∈ Ρ, ρ ≠ 0)
      (_ : RouteCReach s t)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → s.A) (m : J → ℕ)
      (J' : Type) (_ : LinearOrder J') (_ : Finite J') (F' : J' → t.A) (m' : J' → ℕ)
      (_ : IsRayGenerators s.𝒜 s.χ F m) (_ : IsRayGenerators t.𝒜 t.χ F' m') (_ : ℕ),
      True) := by
  obtain ⟨n, F, m, hF⟩ := Rat.exists_rayGenerators wtStart wtStart_valid
  obtain ⟨n', F', m', hF'⟩ := Rat.exists_rayGenerators wtFinal wtFinal_valid
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, Rat.wtΡ, wtStart, wtFinal,
    wtStart_valid, Rat.wtΡ_ne, wtFinal_reach, Fin n, inferInstance, inferInstance, F, m, Fin n',
    inferInstance, inferInstance, F', m', hF, hF', 2, trivial⟩⟩

theorem Rat.wt_mem : ∀ i : Fin 3, Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ∈
    a1Wt ((![1, 3, 2] : Fin 3 → ℕ) i) := by
  obtain ⟨-, -, -, h0, h1, h2⟩ := a1Wt_isA1Grading
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem Rat.wt_pos : ∀ i : Fin 3, 0 < (![1, 3, 2] : Fin 3 → ℕ) i := by
  intro i
  fin_cases i <;> norm_num

/-- Theorem O for the `A_1` cone with weights `(1, 3, 2)`: the starting stage, the final stage of
the loop (reached by at least one step, since the starting stage is not free), a ray model of the
final stage, and the classes of `x, y, z`. -/
theorem routeCTheoremO :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (s t : RouteCStage k R) (_ : s.IsStart 𝒜)
      (_ : s.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}) (_ : RouteCReach s t)
      (_ : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0)
      (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
      (φ : S →ₐ[k] t.A) (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A))
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (f : J → R) (deg : J → ℕ)
      (_ : ∀ j, f j ∈ 𝒜 (deg j)) (_ : ∀ j, 0 < deg j)
      (_ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical)
      (_ : ℕ), True) := by
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, -⟩ := ProjCoh.rayModelExists ℚ _ _ wtFinal wtFinal_valid
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, a1Wt, inferInstance, wtStart,
    wtFinal, wtStart_isStart, wtStart_valid, wtFinal_reach,
    ⟨3, by norm_num, _, Rat.wt_mem 1, a1Gen_ne_zero 1⟩, S, inferInstance, inferInstance, ℬ,
    inferInstance, φ, hray, Fin 3, inferInstance, inferInstance,
    fun i => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i), ![1, 3, 2], Rat.wt_mem,
    Rat.wt_pos,
    (RationalO.irrelevant_le_span_classes ℚ 3 ![1, 3, 2] (a1Eq ℚ) a1Wt Rat.wt_mem).trans
      Ideal.le_radical, 0, trivial⟩⟩

theorem routeCReachInRank :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (s t : RouteCStage k R) (e : ℕ) (_ : s.IsStart 𝒜)
      (_ : RouteCReachIn s t e), True) := by
  obtain ⟨e, he⟩ := (RationalOmega2.routeCReachIffIn ℚ _ wtStart wtFinal).mp wtFinal_reach
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, a1Wt, wtStart, wtFinal, e,
    wtStart_isStart, he, trivial⟩⟩

/-! ### Weights `(1, 1, 1)`: the hypersurface statements -/

/-- The `A_1` cone over `ℚ` with the standard grading: the classes of the variables have degree
`1`, `QHSetting`, and the Jacobian condition. -/
theorem Rat.a1Std :
    ∃ (𝒜 : ℕ → Submodule ℚ (MvPolynomial (Fin (2 + 1)) ℚ ⧸ Ideal.span {a1Eq ℚ}))
      (_ : GradedAlgebra 𝒜),
      (∀ i, Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ∈
        𝒜 ((![1, 1, 1] : Fin (2 + 1) → ℕ) i)) ∧
      QHSetting ℚ (MvPolynomial (Fin (2 + 1)) ℚ ⧸ Ideal.span {a1Eq ℚ}) 𝒜 ∧
      ∀ i : Fin (2 + 1), ∃ m : ℕ,
        Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i) ^ m ∈
          Ideal.span (Set.range fun l : Fin (2 + 1) =>
            Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.pderiv l (a1Eq ℚ))) := by
  obtain ⟨𝒜, i, hx, hQ⟩ := Rat.a1Hypersurface
  refine ⟨𝒜, i, hx, hQ, fun j => ?_⟩
  exact RationalOmega.hypersurfaceJacobianOfSmooth ℚ (2 + 1) (a1Eq ℚ) (a1Eq_ne_zero ℚ) _
    (RouteC.puncturedSmoothAway ℚ _ 𝒜 hQ _
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Rat.a1Weights_pos j) (hx j)))

/-- `g = x` on the `A_1` cone: `R[1/x]` is smooth over `ℚ`. -/
theorem hypersurfaceJacobianOfSmooth :
    Nonempty (Σ' (k : Type) (_ : Field k) (N : ℕ) (f : MvPolynomial (Fin N) k) (_ : f ≠ 0)
      (g : MvPolynomial (Fin N) k ⧸ Ideal.span {f}) (_ : Algebra.Smooth k (Localization.Away g)),
      True) := by
  obtain ⟨𝒜, _, hx, hQ, -⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, 3, a1Eq ℚ, a1Eq_ne_zero ℚ, _,
    RouteC.puncturedSmoothAway ℚ _ 𝒜 hQ _
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Rat.a1Weights_pos 0) (hx 0)), trivial⟩⟩

theorem hypersurfaceOmegaCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (M : ℕ) (w : Fin (M + 1) → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin (M + 1)) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d)
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i : Fin (M + 1), ∃ m : ℕ, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range fun l : Fin (M + 1) =>
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f)))
      (_ : ℤ) (p : ℕ) (_ : 2 ≤ p), True) := by
  obtain ⟨𝒜, i, hx, -, hjac⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, 2, ![1, 1, 1], 2, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl, 𝒜,
    i, hx, hjac, 0, 2, le_rfl, trivial⟩⟩

theorem hypersurfacePuncturedOmegaCech :
    Nonempty (Σ' (k : Type) (_ : Field k) (M : ℕ) (w : Fin (M + 1) → ℕ) (d : ℕ)
      (f : MvPolynomial (Fin (M + 1)) k) (_ : MvPolynomial.IsWeightedHomogeneous w f d)
      (_ : f ≠ 0) (_ : 0 < d) (_ : 2 ≤ M) (_ : ∀ i, 0 < w i)
      (_ : IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
      (_ : QHSetting k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) 𝒜)
      (n : ℤ) (_ : 0 < n) (p : ℕ) (_ : 2 ≤ p), True) := by
  obtain ⟨𝒜, i, hx, hQ, -⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, 2, ![1, 1, 1], 2, a1Eq ℚ, isWeightedHomogeneous_a1Eq ℚ 1 1 1 rfl,
    a1Eq_ne_zero ℚ, two_pos, le_rfl, Rat.a1Weights_pos, a1ConeIsDomain ℚ, 𝒜, i, hx,
    ExamplesRational.a1Gen_ne_zero ℚ, hQ, 1, one_pos, 2, le_rfl, trivial⟩⟩

theorem hypOmegaPieceEqKaehlerTopPiece :
    Nonempty (Σ' (k : Type) (_ : Field k) (M : ℕ) (w : Fin (M + 1) → ℕ)
      (f : MvPolynomial (Fin (M + 1)) k)
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
      (_ : GradedAlgebra 𝒜)
      (_ : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) (_ : ℤ),
      True) := by
  obtain ⟨𝒜, i, hx, -, -⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, 2, ![1, 1, 1], a1Eq ℚ, 𝒜, i, hx, 1, trivial⟩⟩

theorem hypersurfaceKaehlerTopTorsion :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (M : ℕ) (f : MvPolynomial (Fin (M + 1)) k)
      (_ : ∀ i : Fin (M + 1), ∃ m : ℕ, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range fun l : Fin (M + 1) =>
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f))), True) := by
  obtain ⟨𝒜, i, -, -, hjac⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, 2, a1Eq ℚ, hjac, trivial⟩⟩

/-- The start `B = R[s]` for the `A_1` cone with the standard grading, `D = 2`, the classes of
`x, y, z`. -/
theorem reesStartOmegaCech :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜)
      (ℬ : ℤ → Submodule k (Polynomial R)) (_ : GradedAlgebra ℬ)
      (_ : ∀ m : ℤ, (ℬ m : Set (Polynomial R)) = reesPiece 𝒜 m)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (f : J → R) (deg : J → ℕ)
      (_ : ∀ j, f j ∈ 𝒜 (deg j)) (D : ℕ) (_ : KaehlerTopTorsion k (D + 1) f), True) := by
  obtain ⟨𝒜, i, hx, -, hjac⟩ := Rat.a1Std
  exact ⟨⟨ℚ, inferInstance, _, inferInstance, inferInstance, 𝒜, i, RouteC.reesSub 𝒜,
    inferInstance, fun _ => rfl, Fin (2 + 1), inferInstance, inferInstance,
    fun i => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X i), ![1, 1, 1], hx, 2,
    RationalOmega2.hypersurfaceKaehlerTopTorsion ℚ 2 (a1Eq ℚ) hjac, trivial⟩⟩

/-! ### Weights `(1, 1, 1)`: the starting stage is free, and is its own final stage -/

/-- Witness for `Spec.RayProjOmegaCechIff`: the `A_1` cone over `ℚ` with the standard grading,
`t` = the starting stage `R[s]` (valid, free on its good set, grading group `ℤ`), a ray model
`(S, ℬ, φ, ψ)` of it, `F` a finite family of homogeneous generators of the irrelevant ideal of
`S`, `D = 2`, `d = 3`; `⋀⁴ Ω_{R[s]/ℚ}` is killed by powers of the `φ (F j)` because it is killed
by powers of `x, y, z` (`hypersurfaceKaehlerTopTorsion`, `kaehlerTopTorsion_poly`) and the two
families generate ideals with the same radical (`rayOmegaRadicalIff`). -/
theorem rayProjOmegaCechIff :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (t : RouteCStage k R) (_ : t.Valid Ρ) (_ : t.Free) (_ : Module.Free ℤ t.ι)
      (_ : Module.Finite ℤ t.ι)
      (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0) (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A))
      (_ : ∀ ρ, φ (ψ ρ : S) = t.θ ρ)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → S) (m : J → ℕ)
      (_ : ∀ j, F j ∈ ℬ (m j)) (_ : ∀ j, 0 < m j)
      (_ : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span (Set.range F)).radical)
      (D d : ℕ) (_ : d = D + Module.finrank ℤ t.ι)
      (_ : KaehlerTopTorsion k (d + 1) (fun j => φ (F j))) (_ : ℕ), True) := by
  obtain ⟨𝒜, i, hx, hQ, hjac⟩ := Rat.a1Std
  have : IsDomain (MvPolynomial (Fin (2 + 1)) ℚ ⧸ Ideal.span {a1Eq ℚ}) := a1ConeIsDomain ℚ
  have hx1 : ∀ j : Fin (2 + 1),
      Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j) ∈ 𝒜 1 := by
    intro j
    have h := hx j
    fin_cases j <;> exact h
  have hirr := RationalO.irrelevant_le_span_classes ℚ (2 + 1) ![1, 1, 1] (a1Eq ℚ) 𝒜 hx
  obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart ℚ _ 𝒜 hQ
  have hfree : s.Free := by
    obtain ⟨ℬ', _, n₀, g, dg, θ, hℬ, -, -, -, rfl⟩ := hstart
    rintro P ⟨hP, -, m, a, hm, ha, haP⟩
    have ha' := hirr (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hm ha)
    have hex : ∃ j : Fin (2 + 1), Polynomial.C
        (Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) ∉ P := by
      by_contra! hne
      apply haP
      have h1 := Ideal.mem_map_of_mem (Polynomial.C : _ →+* Polynomial _) ha'
      rw [Ideal.map_span] at h1
      refine (Ideal.span_le.mpr ?_) h1
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact hne j
    obtain ⟨j, hj⟩ := hex
    have hC : Polynomial.C (Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) ∈
        ℬ' 1 := by
      rw [← SetLike.mem_coe, hℬ]
      exact RouteC.C_mem_reesSub 𝒜 (hx1 j)
    have h1 : (1 : ℤ) ∈ stabLattice ℬ' P := AddSubgroup.subset_closure ⟨_, hC, hj⟩
    rw [eq_top_iff]
    intro z _
    have h := AddSubgroup.zsmul_mem _ h1 z
    rwa [smul_eq_mul, mul_one] at h
  obtain ⟨hfreeι, hrk⟩ :=
    RationalOmega2.routeCReachInRank ℚ _ 𝒜 s s 0 hstart RouteCReachIn.refl
  have hfin : Module.Finite ℤ s.ι := Module.finite_of_finrank_pos (by rw [hrk]; omega)
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hφ, hψ⟩ := ProjCoh.rayModelExists ℚ _ _ s hs
  have hft : Algebra.FiniteType ℚ S :=
    RouteC.raySubringFiniteTypeOver ℚ s.A s.ι s.𝒜 s.χ S ℬ φ hs.1.finiteType hφ
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℚ S
  obtain ⟨n, G, m, hm, hG, hspan⟩ := RationalO.exists_homogeneous_generators_irrelevant ℬ
  have hirrG : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span (Set.range G)).radical :=
    hspan ▸ Ideal.le_radical
  have hFG : ∀ j, φ (G j) ∈ s.𝒜 (m j • s.χ) := fun j => (hφ.2 (m j) _).mp ⟨G j, hG j, rfl⟩
  have hGrad : (Ideal.span (Set.range fun j => φ (G j))).radical =
      (rayIrrelevant s.𝒜 s.χ).radical := by
    refine congrArg Ideal.radical (le_antisymm ?_ ?_)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨m j, hm j, hFG j⟩
    · rw [rayIrrelevant, Ideal.span_le]
      rintro a ⟨j, hj, ha⟩
      obtain ⟨b, hb, rfl⟩ := (hφ.2 j a).mpr ha
      have hb' : b ∈ Ideal.span (Set.range G) := by
        rw [hspan]; exact HomogeneousIdeal.mem_irrelevant_of_mem ℬ hj hb
      have := Ideal.mem_map_of_mem (φ : S →+* s.A) hb'
      rwa [Ideal.map_span, ← Set.range_comp] at this
  obtain ⟨ℬ', _, n₀, g, dg, θ, hℬ, -, -, -, rfl⟩ := hstart
  have hsray := RationalO.start_isRayGenerators 𝒜 ℬ' hℬ
    (fun j => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) ![1, 1, 1] hx
    Rat.a1Weights_pos (hirr.trans Ideal.le_radical)
  have htor1 := RationalOmega3.kaehlerTopTorsion_poly
    (fun j => Ideal.Quotient.mk (Ideal.span {a1Eq ℚ}) (MvPolynomial.X j)) 2
    (RationalOmega2.hypersurfaceKaehlerTopTorsion ℚ 2 (a1Eq ℚ) hjac)
  have htor2 := (RationalOmega3.rayOmegaRadicalIff ℚ _ ℤ ℬ' (1 : ℤ) (Fin (2 + 1)) _ ![1, 1, 1]
    (Fin n) (fun j => φ (G j)) m hsray.1 hFG (hsray.2.trans hGrad.symm) 4).1 htor1
  exact ⟨⟨ℚ, inferInstance, _, inferInstance, inferInstance, _, _, hs, hfree, hfreeι, hfin, S,
    inferInstance, inferInstance, ℬ, inferInstance, φ, ψ, hφ, hψ, Fin n, inferInstance,
    inferInstance, G, m, hG, hm, hirrG, 2, 3, by rw [hrk], htor2, 0, trivial⟩⟩

/-- Witness for `Spec.RayProjOmegaPieceIso`: the data of `rayProjOmegaCechIff`. -/
theorem rayProjOmegaPieceIso :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (t : RouteCStage k R) (_ : t.Valid Ρ) (_ : t.Free) (_ : Module.Free ℤ t.ι)
      (_ : Module.Finite ℤ t.ι)
      (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
      (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0) (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A))
      (_ : ∀ ρ, φ (ψ ρ : S) = t.θ ρ)
      (J : Type) (_ : LinearOrder J) (_ : Finite J) (F : J → S) (m : J → ℕ)
      (_ : ∀ j, F j ∈ ℬ (m j)) (_ : ∀ j, 0 < m j)
      (D d : ℕ) (_ : d = D + Module.finrank ℤ t.ι)
      (_ : KaehlerTopTorsion k (d + 1) (fun j => φ (F j))), True) := by
  obtain ⟨⟨k, i1, R, i2, i3, Ρ, t, ht, hfree, hfreeι, hfin, S, i4, i5, ℬ, i6, φ, ψ, hφ, hψ, J, i7,
    i8, F, m, hF, hm, -, D, d, hd, htor, -, -⟩⟩ := rayProjOmegaCechIff
  exact ⟨⟨k, i1, R, i2, i3, Ρ, t, ht, hfree, hfreeι, hfin, S, i4, i5, ℬ, i6, φ, ψ, hφ, hψ, J, i7,
    i8, F, m, hF, hm, D, d, hd, htor, trivial⟩⟩

end QHKernels.Witness

end
