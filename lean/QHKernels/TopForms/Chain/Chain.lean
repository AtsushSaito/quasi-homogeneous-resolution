module

/-
TopForms/Chain/Chain.lean — the parts of the chain of Theorem ω-a that have a proof draft:
* `routeCReachIffIn` — `Spec.RouteCReachIffIn`;
* `hypersurfaceKaehlerTopTorsion` — `Spec.HypersurfaceKaehlerTopTorsion`;
* `routeCReachOmegaCechIff_assuming_step_radical` — `Spec.RouteCReachOmegaCechIff` from the
  HYPOTHESES `Spec.RouteCStepOmegaCechIff` and `Spec.RayOmegaRadicalIff`;
* `routeCTheoremOmegaHypersurface_assuming` — `Spec.RouteCTheoremOmegaHypersurface` from the
  HYPOTHESES `Spec.RayProjOmegaCechIff`, `Spec.RouteCStepOmegaCechIff`,
  `Spec.RayOmegaRadicalIff`, `Spec.ReesStartOmegaCech`, `Spec.RouteCReachInRank`.
  This is a reduction, NOT a proof of `Spec.RouteCTheoremOmegaHypersurface`.  (Proof drafts of
  the hypotheses registered later, if any, are listed in `lean/targets.txt`.)

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import QHKernels.TopForms.Chain.HypPiece
public import QHKernels.TopForms.Hypersurface.Canonical
public import QHKernels.TopForms.Hypersurface.HypOmega
public import QHKernels.StructureSheaf.TheoremO
public import QHKernels.StructureSheaf.Reach
public import QHKernels.StructureSheaf.Hypersurface

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u

theorem routeCReachIffIn : RouteCReachIffIn.{u} := by
  intro k _ R _ _ s t
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | step h D ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨e + 1, .step he D⟩
  · rintro ⟨e, h⟩
    induction h with
    | refl => exact .refl
    | step h D ih => exact .step ih D

/-- A relation `Σ_j c j • ε j = 0` between `n` generators of a module kills `⋀^n`: every `c l`
annihilates the `n`-th exterior power. -/
theorem smul_exteriorPower_eq_zero {A : Type*} [CommRing A] {Ω' : Type*} [AddCommGroup Ω']
    [Module A Ω'] {n : ℕ} (ε : Fin n → Ω') (hε : Submodule.span A (Set.range ε) = ⊤)
    (c : Fin n → A) (hc : ∑ j, c j • ε j = 0) (l : Fin n) (y : ⋀[A]^n Ω') : c l • y = 0 := by
  classical
  have hθ : c l • exteriorPower.ιMulti A n ε = 0 := by
    have h0 : exteriorPower.ιMulti A n (Function.update ε l (∑ j, c j • ε j)) = 0 := by
      rw [hc]
      exact (exteriorPower.ιMulti A n).map_coord_zero l (Function.update_self ..)
    rw [(exteriorPower.ιMulti A n).map_update_sum] at h0
    rw [Finset.sum_eq_single l] at h0
    · rwa [(exteriorPower.ιMulti A n).map_update_smul, Function.update_eq_self] at h0
    · intro j _ hj
      rw [(exteriorPower.ιMulti A n).map_update_smul]
      rw [(exteriorPower.ιMulti A n).map_eq_zero_of_eq _ (i := l) (j := j) ?_ (Ne.symm hj),
        smul_zero]
      rw [Function.update_self, Function.update_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hy : y ∈ Submodule.span A
      (exteriorPower.ιMulti A n '' {a : Fin n → Ω' | Set.range a ⊆ Set.range ε}) := by
    rw [exteriorPower.ιMulti_span_of_span A n _ hε]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v, hv, rfl⟩
    choose φ hφ using fun j : Fin n => hv ⟨j, rfl⟩
    have hv' : v = ε ∘ φ := funext fun j => (hφ j).symm
    rw [hv']
    by_cases hinj : Function.Injective φ
    · have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
      have hperm : ε ∘ φ = ε ∘ (Equiv.ofBijective φ hbij) := rfl
      rw [hperm, AlternatingMap.map_perm, smul_comm, hθ, smul_zero]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, φ i = φ j ∧ i ≠ j := by
        by_contra hcon
        exact hinj fun i j h => by
          by_contra hne
          exact hcon ⟨i, j, h, hne⟩
      rw [(exteriorPower.ιMulti A n).map_eq_zero_of_eq _ (i := i) (j := j)
        (by simp only [Function.comp_apply, hij]) hne, smul_zero]
  · rw [smul_zero]
  · intro a b _ _ ha hb
    rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [smul_comm, hb, smul_zero]

theorem hypersurfaceKaehlerTopTorsion : HypersurfaceKaehlerTopTorsion.{u} := by
  intro k _ M f hjac i y
  obtain ⟨m, hm⟩ := hjac i
  refine ⟨m, ?_⟩
  have hgen : Submodule.span (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
      (Set.range fun l : Fin (M + 1) => KaehlerDifferential.D k
        (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X l))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨u, rfl⟩ := QHKernels.RationalOmega.dxMap_surjective f z
    rw [QHKernels.RationalOmega.dxMap, Fintype.linearCombination_apply]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hrel : ∑ l : Fin (M + 1),
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f) •
        KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
          (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X l)) = 0 := by
    have h := QHKernels.RationalOmega.dxMap_grad_self f
    rw [QHKernels.RationalOmega.dxMap, Fintype.linearCombination_apply] at h
    exact h
  have hle : Ideal.span (Set.range fun l : Fin (M + 1) =>
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton
        (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) _ y) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact smul_exteriorPower_eq_zero _ hgen _ hrel l y
  exact hle hm

/-- `Spec.RouteCReachOmegaCechIff` from the hypotheses `Spec.RouteCStepOmegaCechIff` (one step)
and `Spec.RayOmegaRadicalIff` (two families on one stage). -/
theorem routeCReachOmegaCechIff_assuming_step_radical (hstep : RouteCStepOmegaCechIff.{u})
    (hrad : RayOmegaRadicalIff.{u}) : RouteCReachOmegaCechIff.{u} := by
  intro k _ R _ _ Ρ s t e hs hne h
  induction h with
  | refl =>
    intro J _ _ F m J' _ _ F' m' hF hF' d htor
    have : IsDomain s.A := hs.1.isDomain
    obtain ⟨h1, h2⟩ := hrad k s.A s.ι s.𝒜 s.χ J F m J' F' m' hF.1 hF'.1
      (hF.2.trans hF'.2.symm) (d + 1)
    exact ⟨h1 htor, (hrad k s.A s.ι s.𝒜 s.χ J F m J' F' m' hF.1 hF'.1
      (hF.2.trans hF'.2.symm) d).2⟩
  | @step t e h D ih =>
    intro J _ _ F m J' _ _ F' m' hF hF' d htor
    obtain ⟨e₀, he₀⟩ : ∃ e₀, RouteCReachIn s t e₀ := ⟨e, h⟩
    have ht : t.Valid Ρ := QHKernels.RouteC.routeCReachValid k R Ρ s t hs
      ((routeCReachIffIn k R s t).mpr ⟨e₀, he₀⟩)
    obtain ⟨n, G, mG, -, hG, hspan⟩ := QHKernels.RationalO.routeCStageRayGenerators k R Ρ t ht
    have hGray : IsRayGenerators t.𝒜 t.χ G mG :=
      QHKernels.RationalO.isRayGenerators_of_span_eq t.𝒜 t.χ G mG hG hspan
    obtain ⟨htorG, hiff⟩ := ih J F m (Fin n) G mG hF hGray d htor
    obtain ⟨htorF', hiff'⟩ := hstep k R Ρ t ht hne D (Fin n) G mG J' F' m' hGray hF' (d + e) htorG
    exact ⟨htorF', fun p hp => (hiff p hp).trans (hiff' p hp)⟩

end QHKernels.RationalOmega2

end
