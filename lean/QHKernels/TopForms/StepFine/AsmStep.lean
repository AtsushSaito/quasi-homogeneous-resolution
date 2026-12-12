module

/-
TopForms/StepFine/AsmStep.lean — Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md (`Spec.RouteCStepOmegaCechIff`), CONDITIONAL on
the two statements `StepKOver`, `StepHIff` of TopForms/StepFine/CoreDefs.lean (hypotheses `hK`,
`hH`).  The proof follows `routeCStepCechIff` of StructureSheaf/Step.lean line by line.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.AsmCore
public import QHKernels.TopForms.StepFine.GBridge
public import QHKernels.TopForms.StepFine.Torsion
public import QHKernels.StructureSheaf.Step

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalO
open QHKernels.RationalOmega3

universe u

/-- The complex along a ray in the format `locCechPieceG`. -/
theorem rayOmegaCechExactAt_iff_G {k : Type u} [CommRing k] {A : Type u} [CommRing A]
    [Algebra k A] {ι : Type} [AddCommGroup ι] (𝒜 : ι → Submodule k A) (χ : ι) (d : ℕ)
    {J : Type} [LinearOrder J] (F : J → A) (m : J → ℕ) (p : ℕ) :
    RayOmegaCechExactAt k 𝒜 χ d F m p ↔
      LocCechExactAt F (⋀[A]^d Ω[A⁄k])
        (locCechPieceG F (⋀[A]^d Ω[A⁄k]) (kaehlerTopPiece k 𝒜 d) (fun j => m j • χ) 0) p := by
  have e : locCechPiece F (⋀[A]^d Ω[A⁄k]) (fun n : ℤ => kaehlerTopPiece k 𝒜 d (n • χ))
      (fun j => (m j : ℤ)) 0 =
      locCechPieceG F (⋀[A]^d Ω[A⁄k]) (kaehlerTopPiece k 𝒜 d) (fun j => m j • χ) 0 :=
    funext fun σ => locCechPiece_ray_zero_eq_locCechPieceG F (⋀[A]^d Ω[A⁄k])
      (kaehlerTopPiece k 𝒜 d) χ m σ
  unfold RayOmegaCechExactAt
  rw [e]

/-- Proposition 5.5, from `StepKOver` and `StepHIff`. -/
theorem routeCStepOmegaCechIff_of (hK : StepKOver.{u}) (hH : StepHIff.{u}) :
    Spec.RouteCStepOmegaCechIff.{u} := by
  classical
  intro k _ R _ _ Ρ s hv hΡ D J _ _ F m J' _ _ F' m' hF hF' d htor
  refine ⟨routeCStepOmegaTorsion k R Ρ s hv hΡ D J F m J' F' m' hF hF' d htor, fun p hp => ?_⟩
  have := Fintype.ofFinite J
  have := Fintype.ofFinite J'
  have hNZ := RouteCStep_neZero D
  have hvn : D.next.Valid Ρ := (routeCStepValid k R Ρ s hv D).1
  have hdomA : IsDomain s.A := hv.1.isDomain
  have hdomB : IsDomain D.B := hvn.1.isDomain
  have hfinJ : Finite s.J := hv.1.finite_gen
  have := Fintype.ofFinite s.J
  obtain ⟨G', rfl⟩ : ∃ G' : J' → D.B, G' = F' := ⟨F', rfl⟩
  have hF'' : IsRayGenerators D.ℬ D.χ' G' m' := hF'
  change RayOmegaCechExactAt k s.𝒜 s.χ d F m p ↔
    RayOmegaCechExactAt k D.ℬ D.χ' (d + 1) G' m' p
  have hC : Function.Injective (C : s.A →+* s.A[T;T⁻¹]) := by
    intro z z' e
    have := congrArg (fun f : s.A[T;T⁻¹] => f.coeff 0) e
    simpa using this
  -- the family `h`
  obtain ⟨a, h, mh0, hh, h0, hsm, hradh⟩ :=
    exists_smooth_ray_family Ρ s hv D.r (lt_trans Nat.zero_lt_one D.one_lt)
  have hω : ∀ α, D.ω (D.r • mh0 α) = 0 := fun α => by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  choose hB hBφ using fun α => D.isStep.exists_C (hω α) (hh α)
  -- the family `y`
  let e := Fintype.equivFin {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}
  have hgen : ∀ (m : s.ι) (z : s.A), z ∈ s.𝒜 m → D.ω m ≠ 0 →
      z ∈ Ideal.span (Set.range fun β => s.x (e.symm β).1) := by
    refine mem_of_gen_weight_ne_zero s.𝒜 D.ω s.x s.d hv.1.gen_mem hv.1.gen_top _ fun i hi => ?_
    by_cases hx : s.x i = 0
    · rw [hx]
      exact zero_mem _
    · exact Ideal.subset_span ⟨e ⟨i, hi, hx⟩, by simp⟩
  have hc : 0 < Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0} := by
    by_contra hc0
    obtain ⟨ρ, hρ, hρ0⟩ := hΡ
    obtain ⟨m1, hm1⟩ := D.surjective 1
    have : Fact (1 < D.r) := ⟨D.one_lt⟩
    obtain ⟨u, hu, v, -, N, huv⟩ := hv.1.units ρ hρ m1
    have hu0 : u ≠ 0 := fun h => by
      rw [h, zero_mul] at huv
      have h2 : s.θ ρ = 0 := eq_zero_of_pow_eq_zero huv.symm
      exact hρ0 (hv.1.base_injective (h2.trans (map_zero s.θ).symm))
    have hmem := hgen m1 u hu (by rw [hm1]; exact one_ne_zero)
    have hemp : IsEmpty (Fin (Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0})) := by
      rw [Nat.pos_iff_ne_zero, not_not] at hc0
      rw [hc0]
      infer_instance
    rw [Set.range_eq_empty, Ideal.span_empty] at hmem
    exact hu0 hmem
  -- `⋀^{d+1} Ω_{A/k}` is `h_α`-power torsion
  have htorh : ∀ α (η : ⋀[s.A]^(d + 1) Ω[s.A⁄k]), ∃ N : ℕ, h α ^ N • η = 0 := fun α η =>
    exists_pow_smul_eq_zero_of_mem_radical F η (fun j => htor j η) (by
      rw [hF.2, ← hradh]
      exact Ideal.le_radical (Ideal.subset_span ⟨α, rfl⟩))
  have core := step_core_omega hK hH s.𝒜 D.ω D.ℬ D.φ
    D.isStep D.one_lt h (fun α => D.r • mh0 α) hh hω h0 hsm
    (fun β => s.x (e.symm β).1) (fun β => s.d (e.symm β).1) (fun β => hv.1.gen_mem _)
    (fun β => (e.symm β).2.1) (fun β => (e.symm β).2.2) hgen hc
    hB (fun α => ⟨(D.r • mh0 α, 0), zero_mem_stepLattice D (hω α)⟩)
    (fun α => mem_piece_of_map_eq_C D (hω α) (hh α) (hBφ α)) (fun α => rfl) hBφ
    (fun β => D.y (e.symm β).1) (fun β => D.dy (e.symm β).1)
    (fun β => y_mem_piece Ρ hv D _) (fun β => D.dy_eq _) (fun β => D.map_y _) d htorh p hp
  have sideA := gRadical_of_radical_eq s.𝒜 d F (fun j => m j • s.χ) h
    (fun α => D.r • mh0 α) hF.1 hh (by rw [hF.2, hradh]) 0 p
  have hspan : Ideal.span {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i} =
      Ideal.span (Set.range fun q : Fin (a * Fintype.card
        {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}) =>
        hB (finProdFinEquiv.symm q).1 * D.y (e.symm (finProdFinEquiv.symm q).2).1) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro g ⟨α, i, hi, rfl⟩
      by_cases hx : s.x i = 0
      · have h2 := D.map_y i
        rw [hx, map_zero, zero_mul] at h2
        have h3 : D.y i = 0 := D.isStep.1 (h2.trans (map_zero D.φ).symm)
        rw [h3, mul_zero]
        exact zero_mem _
      · refine Ideal.subset_span ⟨finProdFinEquiv (α, e ⟨i, hi, hx⟩), ?_⟩
        simp
    · rintro g ⟨q, rfl⟩
      exact Ideal.subset_span ⟨_, _, (e.symm (finProdFinEquiv.symm q).2).2.1, rfl⟩
  have sideB := gRadical_of_radical_eq D.ℬ (d + 1) G' (fun j => m' j • D.χ')
    (fun q : Fin (a * Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}) =>
      hB (finProdFinEquiv.symm q).1 * D.y (e.symm (finProdFinEquiv.symm q).2).1)
    (fun q => (⟨(D.r • mh0 (finProdFinEquiv.symm q).1, 0),
      zero_mem_stepLattice D (hω _)⟩ : stepLattice D.ω) +
      D.dy (e.symm (finProdFinEquiv.symm q).2).1)
    hF''.1
    (fun q => SetLike.mul_mem_graded (mem_piece_of_map_eq_C D (hω _) (hh _) (hBφ _))
      (y_mem_piece Ρ hv D _))
    (by
      rw [hF''.2, ← hspan]
      exact (step_radical Ρ s hv D h (fun α => D.r • mh0 α) hh hω hradh hB hBφ).symm) 0 p
  rw [rayOmegaCechExactAt_iff_G, rayOmegaCechExactAt_iff_G]
  exact sideA.trans (core.symm.trans sideB.symm)

end QHKernels.RationalOmega5

end
