module

/-
TopForms/Chain/Assemble.lean — REDUCTION of `Spec.RouteCTheoremOmegaHypersurface` (Theorem ω-a,
hypersurface, named `X′`) to four statements of Spec/RationalOmega2.lean, taken as
hypotheses: `Spec.RayProjOmegaCechIff` (Proposition 5.1), `Spec.RouteCStepOmegaCechIff`
(Proposition 5.5), `Spec.RayOmegaRadicalIff` ((T1-b) for top differentials),
`Spec.ReesStartOmegaCech` (Proposition 5.2).  This is NOT a proof of
`Spec.RouteCTheoremOmegaHypersurface`; it checks that the four statements, as written, give it.
No line of `lean/targets.txt` names a theorem of this file.  The four hypotheses are supplied in
TopForms/StepFine/Final.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.Chain.Chain
public import QHKernels.TopForms.Chain.Rank

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec AlgebraicGeometry CategoryTheory Polynomial

universe u

/-- `Spec.RouteCTheoremOmegaHypersurface`, assuming the four statements of the file header. -/
theorem routeCTheoremOmegaHypersurface_assuming (hfinal : RayProjOmegaCechIff.{u})
    (hstep : RouteCStepOmegaCechIff.{u}) (hrad : RayOmegaRadicalIff.{u})
    (hstart : ReesStartOmegaCech.{u}) :
    RouteCTheoremOmegaHypersurface.{u} := by
  intro k _ M w d f hf hf0 hd hM hw _ 𝒜 _ hx hx0 hQ s t hst hvalid hreach hfree S _ _ ℬ _ φ ψ
    hφ hψ i
  obtain ⟨e, hin⟩ := (routeCReachIffIn k _ s t).mp hreach
  obtain ⟨hfreeι, hrk⟩ := routeCReachInRank k _ 𝒜 s t e hst hin
  have hΡ : ∃ ρ ∈ {ρ : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} |
      ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}, ρ ≠ 0 :=
    ⟨_, ⟨hx0 0, w 0, hw 0, hx 0⟩, hx0 0⟩
  have ht := RouteC.routeCReachValid k _ _ s t hvalid hreach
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
  have hirr := (RationalO.irrelevant_le_span_classes k (M + 1) w f 𝒜 hx).trans Ideal.le_radical
  have hsray := RationalO.start_isRayGenerators 𝒜 ℬ' hℬ
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hw hirr
  have hjac : ∀ i : Fin (M + 1), ∃ m : ℕ,
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range fun l : Fin (M + 1) =>
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f)) := fun i =>
    RationalOmega.hypersurfaceJacobianOfSmooth k (M + 1) f hf0 _
      (RouteC.puncturedSmoothAway k _ 𝒜 hQ _
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (hw i) (hx i)))
  have htor0 := hypersurfaceKaehlerTopTorsion k M f hjac
  obtain ⟨htor1, hS⟩ := hstart k _ 𝒜 ℬ' hℬ (Fin (M + 1))
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx M htor0
  obtain ⟨htor2, hR⟩ := routeCReachOmegaCechIff_assuming_step_radical hstep hrad k _ _ _ t e
    hvalid hΡ hin (Fin (M + 1))
    (fun i => C (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))) w (Fin n)
    (fun j => φ (G j)) m hsray hGray (M + 1) htor1
  have hF := hfinal k _ _ t ht hfree hfreeι hfin S ℬ φ ψ hφ hψ (Fin n) G m hG hm hirrG M
    (M + 1 + e) (by rw [hrk]; omega) htor2 i
  have hP := RationalOmega.projOmegaCechVanishingIff S (Submodule k S) ℬ (Fin n) G m hG hm hirrG
    (CommRingCat.of k) (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})))) M i
  have hpiece : hypOmegaPiece 𝒜 w = kaehlerTopPieceInt k 𝒜 M :=
    funext (hypOmegaPieceEqKaehlerTopPiece k M w f 𝒜 hx)
  refine hP.trans (hF.trans ((hR (i + 2) (by omega)).symm.trans
    ((hS (i + 2) (by omega)).trans ?_)))
  rw [hpiece]

end QHKernels.RationalOmega2

end
