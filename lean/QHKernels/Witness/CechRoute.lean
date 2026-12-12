module

/-
Witness/CechRoute.lean — non-vacuity witnesses for the statements (P0) of Spec/ProjCoh.lean:
`RayModelExists`, `RouteCFinalNamedModel`, `RouteCFinalNamedIsoOffVertex`.

Instance: `k = ℚ`, `R` = the `A_1` cone `ℚ[x, y, z] / (x y − z²)` with the grading of weights
`(1, 1, 1)` (from `a1ConeGradingExists`), `Ρ` = the non-zero homogeneous elements of positive
degree.  The stage is the valid free stage `t` at the end of the route-C loop
(`RouteC.routeCNamedLoop`) started at the start stage `R[s]` of this graded ring (for
`RayModelExists`: the start stage itself); the ray model `(S, ℬ, φ, ψ)` is the one of
`ProjCoh.rayModelExists` applied to `t`.  The non-zero homogeneous element is the class of `x`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.ProjCoh.RayProj
public import QHKernels.Examples.Rational.Main

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples

/-- The grading of the `A_1` cone over `ℚ` with weights `(1, 1, 1)`, a valid start stage, and a
valid free stage reachable from it, with the class of `x` in degree `1`. -/
theorem cechRouteA1Stages :
    ∃ (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) (_ : GradedAlgebra 𝒜) (s t : RouteCStage ℚ (A1Cone ℚ)),
      a1Gen ℚ 0 ∈ 𝒜 1 ∧ s.IsStart 𝒜 ∧ RouteCReach s t ∧
      s.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧
      t.Valid {ρ : A1Cone ℚ | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ∧ t.Free := by
  obtain ⟨𝒜, i, h0, h1, h2⟩ := a1ConeGradingExists ℚ 1 1 1 rfl
  have hQ : QHSetting ℚ (A1Cone ℚ) 𝒜 :=
    a1ConeQHSetting ℚ 𝒜 1 1 1 ⟨one_pos, one_pos, one_pos, h0, h1, h2⟩
  obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart ℚ (A1Cone ℚ) 𝒜 hQ
  obtain ⟨t, hreach, ht, hfree⟩ := RouteC.routeCReachFinal ℚ (A1Cone ℚ) _ s hs
  exact ⟨𝒜, i, s, t, h0, hstart, hreach, hs, ht, hfree⟩

/-- Witness for `Spec.RayModelExists`: the start stage `R[s]` of the `A_1` cone over `ℚ` with
weights `(1, 1, 1)`. -/
theorem rayModelExists :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (Ρ : Set R) (t : RouteCStage k R) (_ : t.Valid Ρ), True) := by
  obtain ⟨𝒜, _, s, -, -, -, -, hs, -, -⟩ := cechRouteA1Stages
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, _, s, hs, trivial⟩⟩

/-- Witness for `Spec.RouteCFinalNamedModel`: the final stage of the loop for the `A_1` cone
over `ℚ` with weights `(1, 1, 1)`, with the ray model of `ProjCoh.rayModelExists`. -/
theorem routeCFinalNamedModel :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (Ρ : Set R) (t : RouteCStage k R) (_ : t.Valid Ρ) (_ : t.Free)
      (_ : Ρ.Nonempty) (_ : ∀ ρ ∈ Ρ, ρ ≠ 0) (S : Type) (_ : CommRing S) (_ : Algebra k S)
      (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0)
      (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A)) (_ : ∀ ρ : R, φ (ψ ρ : S) = t.θ ρ),
      True) := by
  obtain ⟨𝒜, _, -, t, hx, -, -, -, ht, hfree⟩ := cechRouteA1Stages
  obtain ⟨S, iS, aS, ℬ, gℬ, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists.{0} ℚ (A1Cone ℚ) _ t ht
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, _, t, ht,
    hfree, ⟨a1Gen ℚ 0, ExamplesRational.a1Gen_ne_zero ℚ 0, 1, one_pos, hx⟩, fun _ h => h.1,
    S, iS, aS, ℬ, gℬ, φ, ψ, hray, hψ, trivial⟩⟩

/-- Witness for `Spec.RouteCFinalNamedIsoOffVertex`: the same instance, with the grading of
weights `(1, 1, 1)` and the class of `x` in degree `1`. -/
theorem routeCFinalNamedIsoOffVertex :
    Nonempty (Σ' (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (𝒜 : ℕ → Submodule k R) (_ : GradedAlgebra 𝒜) (t : RouteCStage k R)
      (_ : t.Valid {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}) (_ : t.Free)
      (_ : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0) (S : Type) (_ : CommRing S) (_ : Algebra k S)
      (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A) (ψ : R →+* ℬ 0)
      (_ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A)) (_ : ∀ ρ : R, φ (ψ ρ : S) = t.θ ρ),
      True) := by
  obtain ⟨𝒜, i, -, t, hx, -, -, -, ht, hfree⟩ := cechRouteA1Stages
  obtain ⟨S, iS, aS, ℬ, gℬ, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists.{0} ℚ (A1Cone ℚ) _ t ht
  exact ⟨⟨ℚ, inferInstance, A1Cone ℚ, inferInstance, inferInstance, inferInstance, 𝒜, i, t, ht,
    hfree, ⟨1, one_pos, a1Gen ℚ 0, hx, ExamplesRational.a1Gen_ne_zero ℚ 0⟩,
    S, iS, aS, ℬ, gℬ, φ, ψ, hray, hψ, trivial⟩⟩

end QHKernels.Witness

end
