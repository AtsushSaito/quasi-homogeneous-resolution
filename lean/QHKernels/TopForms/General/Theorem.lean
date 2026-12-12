module

/-
TopForms/General/Theorem.lean — the ω side of route C for a general graded ring:
* `routeCReachOmegaCechIff` — `Spec.RouteCReachOmegaCechIff` (Spec/RationalOmega2.lean), from the
  step `RationalOmega5.routeCStepOmegaCechIff` and `RationalOmega3.rayOmegaRadicalIff` via
  `RationalOmega2.routeCReachOmegaCechIff_assuming_step_radical`;
* `routeCTheoremOmega` — `Spec.RouteCTheoremOmega` (Spec/GeneralOmega.lean): the assembly of
  TopForms/Chain/Assemble.lean with the hypersurface-specific inputs (variables, Jacobian
  torsion, `hypOmegaPiece`) replaced by a general family and the torsion hypothesis.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.GeneralOmega
public import QHKernels.TopForms.StepFine.FinalMain

@[expose] public section

namespace QHKernels.GeneralOmega

open QHKernels.Spec AlgebraicGeometry CategoryTheory Polynomial

universe u

/-- `Spec.RouteCReachOmegaCechIff`. -/
theorem routeCReachOmegaCechIff : RouteCReachOmegaCechIff.{u} :=
  RationalOmega2.routeCReachOmegaCechIff_assuming_step_radical
    RationalOmega5.routeCStepOmegaCechIff.{u} RationalOmega3.rayOmegaRadicalIff.{u}

/-- `Spec.RouteCTheoremOmega`: Theorem ω-a for a general graded ring, named `X′`. -/
theorem routeCTheoremOmega : RouteCTheoremOmega.{u} := by
  intro k _ R _ _ 𝒜 _ s t hst hvalid hreach hfree hne S _ _ ℬ _ φ ψ hφ hψ J _ _ f deg hf hpos
    hirr D htor0 i
  obtain ⟨e, hin⟩ := (RationalOmega2.routeCReachIffIn k R s t).mp hreach
  obtain ⟨hfreeι, hrk⟩ := RationalOmega2.routeCReachInRank k R 𝒜 s t e hst hin
  have hΡ : ∃ ρ ∈ {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}, ρ ≠ 0 := by
    obtain ⟨d, hd, a, ha, ha0⟩ := hne
    exact ⟨a, ⟨ha0, d, hd, ha⟩, ha0⟩
  have ht := RouteC.routeCReachValid k R _ s t hvalid hreach
  have hfin : Module.Finite ℤ t.ι := Module.finite_of_finrank_pos (by rw [hrk]; omega)
  have hft : Algebra.FiniteType k S :=
    RouteC.raySubringFiniteTypeOver k t.A t.ι t.𝒜 t.χ S ℬ φ ht.1.finiteType hφ
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨n, G, m, hm, hG, hspan⟩ := RationalO.exists_homogeneous_generators_irrelevant ℬ
  have hirrG : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span (Set.range G)).radical :=
    hspan ▸ Ideal.le_radical
  have hFG : ∀ j, φ (G j) ∈ t.𝒜 (m j • t.χ) := fun j => (hφ.2 (m j) _).mp ⟨G j, hG j, rfl⟩
  have hGray : IsRayGenerators t.𝒜 t.χ (fun j => φ (G j)) m := by
    refine ⟨hFG, congrArg Ideal.radical (le_antisymm ?_ ?_)⟩
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨m j, hm j, hFG j⟩
    · rw [rayIrrelevant, Ideal.span_le]
      rintro a ⟨j, hj, ha⟩
      obtain ⟨b, hb, rfl⟩ := (hφ.2 j a).mpr ha
      have hb' : b ∈ Ideal.span (Set.range G) := by
        rw [hspan]; exact HomogeneousIdeal.mem_irrelevant_of_mem ℬ hj hb
      have := Ideal.mem_map_of_mem (φ : S →+* t.A) hb'
      rwa [Ideal.map_span, ← Set.range_comp] at this
  obtain ⟨ℬ', _, n₀, g, dg, θ, hℬ, -, -, -, rfl⟩ := hst
  have hsray := RationalO.start_isRayGenerators 𝒜 ℬ' hℬ f deg hf hpos hirr
  obtain ⟨htor1, hS⟩ := RationalOmega3.reesStartOmegaCech k R 𝒜 ℬ' hℬ J f deg hf D htor0
  obtain ⟨htor2, hR⟩ := routeCReachOmegaCechIff k R _ _ t e hvalid hΡ hin J
    (fun j => C (f j)) deg (Fin n) (fun j => φ (G j)) m hsray hGray (D + 1) htor1
  have hF := RationalOmega3.rayProjOmegaCechIff k R _ t ht hfree hfreeι hfin S ℬ φ ψ hφ hψ
    (Fin n) G m hG hm hirrG D (D + 1 + e) (by rw [hrk]; omega) htor2 i
  have hP := RationalOmega.projOmegaCechVanishingIff S (Submodule k S) ℬ (Fin n) G m hG hm hirrG
    (CommRingCat.of k) (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) D i
  exact hP.trans (hF.trans ((hR (i + 2) (by omega)).symm.trans (hS (i + 2) (by omega))))

end QHKernels.GeneralOmega

end
