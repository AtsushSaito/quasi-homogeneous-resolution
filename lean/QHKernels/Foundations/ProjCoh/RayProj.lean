module

/-
Foundations/ProjCoh/RayProj.lean — proofs for package P0 of lean/PLAN-rationality.md §7: the named final model
`X′ = Proj ℬ` of route C, for any ray subring `(S, ℬ, φ)` of a final stage
(`Spec.RayModelExists`, `Spec.RouteCFinalNamedModel`, `Spec.RouteCFinalNamedIsoOffVertex`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

The proof of `routeCFinalNamedModel` is the proof of `routeCEnd` (Resolution/M5End.lean) with the
concrete subalgebra `rayAlgebra 𝒜 χ` replaced by an arbitrary `(S, ℬ, φ)` with
`IsRaySubring 𝒜 χ ℬ φ`: elements of `S` are produced from elements of `A_{jχ}` by the
surjectivity half of `IsRaySubring`, and equalities in `S` are checked after `φ` (injective).
-/
public import QHKernels.Spec.ProjCoh
public import QHKernels.Resolution.M5End
public import QHKernels.Resolution.ModelMain

@[expose] public section

namespace QHKernels.ProjCoh

open AlgebraicGeometry CategoryTheory HomogeneousLocalization DirectSum QHKernels.Spec
  QHKernels.RouteC

universe u

/-- Target for `Spec.RayModelExists`. -/
theorem rayModelExists : Spec.RayModelExists.{u} := by
  intro k _ R _ _ Ρ t ht
  have hinv := ht.1
  have hfree : Module.Free ℤ t.ι := hinv.free
  have hχinj : Function.Injective fun j : ℕ => j • t.χ := by
    intro i j hij
    have h : (i : ℤ) • t.χ = (j : ℤ) • t.χ := by
      rw [natCast_zsmul, natCast_zsmul]; exact hij
    exact_mod_cast smul_left_injective ℤ hinv.char_ne_zero h
  let hgr : GradedAlgebra (rayGrading t.𝒜 t.χ) := rayGrading.gradedAlgebra t.𝒜 t.χ hχinj
  have hθ0 : ∀ ρ : R, t.θ ρ ∈ t.𝒜 ((0 : ℕ) • t.χ) := fun ρ => by
    rw [zero_smul]; exact (hinv.base_range _).mpr ⟨ρ, rfl⟩
  let ψ : R →+* rayGrading t.𝒜 t.χ 0 :=
    { toFun := fun ρ => ⟨⟨t.θ ρ, mem_rayAlgebra_of_mem t.𝒜 t.χ (hθ0 ρ)⟩,
        (mem_rayGrading t.𝒜 t.χ).mpr (hθ0 ρ)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one t.θ))
      map_mul' := fun a a' => Subtype.ext (Subtype.ext (map_mul t.θ a a'))
      map_zero' := Subtype.ext (Subtype.ext (map_zero t.θ))
      map_add' := fun a a' => Subtype.ext (Subtype.ext (map_add t.θ a a')) }
  refine ⟨rayAlgebra t.𝒜 t.χ, inferInstance, inferInstance, rayGrading t.𝒜 t.χ, hgr,
    (rayAlgebra t.𝒜 t.χ).val, ψ, ⟨Subtype.val_injective, fun j a =>
      ⟨?_, fun ha => ⟨⟨a, mem_rayAlgebra_of_mem _ _ ha⟩, ha, rfl⟩⟩⟩, fun _ => rfl⟩
  rintro ⟨s, hs, rfl⟩
  exact hs

/-- Target for `Spec.RouteCFinalNamedModel`. -/
theorem routeCFinalNamedModel : Spec.RouteCFinalNamedModel.{u} := by
  intro k _ R _ _ _ Ρ t ht hfreeG hΡne hΡ0 S _ _ ℬ _ φ ψ hray hψθ
  have hinv := ht.1
  have hdom : IsDomain t.A := hinv.isDomain
  have hfree : Module.Free ℤ t.ι := hinv.free
  have hfin : Module.Finite ℤ t.ι := hinv.finite
  let b := Module.Free.chooseBasis ℤ t.ι
  have hφinj : Function.Injective φ := hray.1
  have hSdom : IsDomain S := hφinj.isDomain (φ : S →+* t.A)
  have hmem : ∀ (j : ℕ) (s : S), s ∈ ℬ j → φ s ∈ t.𝒜 (j • t.χ) := fun j s hs =>
    (hray.2 j (φ s)).mp ⟨s, hs, rfl⟩
  have hlift : ∀ (j : ℕ) (a : t.A), a ∈ t.𝒜 (j • t.χ) → ∃ s ∈ ℬ j, φ s = a := fun j a ha =>
    (hray.2 j a).mpr ha
  -- Lemma 1
  have hlem1 : ∀ P : Ideal t.A, P.IsPrime → P.IsHomogeneous t.𝒜 → ∀ (j : ℕ) (f : t.A), 0 < j →
      f ∈ t.𝒜 (j • t.χ) → f ∉ P → P ∈ t.G :=
    semistableSubsetGood k t.A t.ι t.𝒜 t.J t.x t.d hinv.gen_mem hinv.gen_top t.G t.Λ t.χ
      hinv.cert_pos hinv.cert
  -- the base
  have hψbij : Function.Bijective ψ := by
    refine ⟨fun a a' h => hinv.base_injective ?_, fun s => ?_⟩
    · rw [← hψθ, ← hψθ, h]
    · have hs : φ (s : S) ∈ t.𝒜 0 := by
        have := hmem 0 s s.2
        rwa [zero_smul] at this
      obtain ⟨ρ, hρ⟩ := (hinv.base_range _).mp hs
      exact ⟨ρ, Subtype.ext (hφinj ((hψθ ρ).trans hρ))⟩
  have hψalg : ψ.comp (algebraMap k R) = algebraMap k (ℬ 0) := by
    ext c : 1
    refine Subtype.ext (hφinj ?_)
    change φ (ψ (algebraMap k R c) : S) = φ (algebraMap k S c)
    rw [hψθ, AlgHom.commutes, AlgHom.commutes]
  have hiso : IsIso (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) :=
    (ConcreteCategory.isIso_iff_bijective
      (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ)).mpr hψbij
  have hft : Algebra.FiniteType (ℬ 0) S :=
    raySubringFiniteType k t.A t.ι t.𝒜 t.χ S (Submodule k S) ℬ _ hinv.finiteType hray
  -- the charts are smooth
  have hchart : ∀ (j : ℕ) (F : S), 0 < j → F ∈ ℬ j →
      ((fromZeroRingHom ℬ (Submonoid.powers F)).comp (algebraMap k (ℬ 0))).Smooth := by
    intro j F hj hF
    have hFA : φ F ∈ t.𝒜 (j • t.χ) := hmem j F hF
    refine rayChartSmoothOfFree k t.A t.ι t.𝒜 _ b t.χ S ℬ φ hray j F hF ?_ ?_
    · refine smooth_away_of_forall_prime (φ F) fun q hq hFq => ?_
      obtain ⟨P, hP, hPh, hPq, hmemP⟩ := exists_homogeneous_prime_of_basis t.𝒜 b q hq
      have hPG : P ∈ t.G := hlem1 P hP hPh j (φ F) hj hFA fun hFP => hFq (hPq hFP)
      obtain ⟨m, h, hm, hhP, hsm⟩ := hinv.smooth P hPG
      exact ⟨h, fun hhq => hhP (hmemP m h hm hhq), hsm⟩
    · exact fun P hP hPh hFP => hfreeG P (hlem1 P hP hPh j (φ F) hj hFA hFP)
  -- the unit loci
  have hloc : ∀ ρ ∈ Ρ, ∃ (g : S) (ρ' : ℬ 0) (F : S) (N : ℕ), F ∈ ℬ 1 ∧ g ∈ ℬ 1 ∧
      F = g * ρ' ∧ F ≠ 0 ∧ ρ' = ψ ρ ^ (N + 1) ∧
      ∀ (n : ℕ), ∀ a ∈ ℬ (n * 1), ∃ b ∈ ℬ 0, b * g ^ n = a * ((ρ' : ℬ 0) : S) ^ n := by
    intro ρ hρ
    obtain ⟨a, ha, c, hc, N, hac⟩ := hinv.units ρ hρ t.χ
    have hθρ : t.θ ρ ≠ 0 := fun h => hΡ0 ρ hρ (hinv.base_injective (h.trans (map_zero t.θ).symm))
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hac
      exact pow_ne_zero N hθρ hac.symm
    have ha1 : a ∈ t.𝒜 ((1 : ℕ) • t.χ) := by rwa [one_smul]
    obtain ⟨g, hg, hga⟩ := hlift 1 a ha1
    have hF : g * ((ψ ρ ^ (N + 1) : ℬ 0) : S) ∈ ℬ 1 := by
      have h := SetLike.mul_mem_graded hg (ψ ρ ^ (N + 1) : ℬ 0).2
      rwa [add_zero] at h
    have hcoe : φ ((ψ ρ ^ (N + 1) : ℬ 0) : S) = t.θ ρ ^ (N + 1) := by
      change φ (((ψ ρ : ℬ 0) : S) ^ (N + 1)) = _
      rw [map_pow, hψθ]
    refine ⟨g, ψ ρ ^ (N + 1), _, N, hF, hg, rfl, ?_, rfl, ?_⟩
    · intro h
      have h' : a * t.θ ρ ^ (N + 1) = 0 := by
        rw [← hga, ← hcoe, ← map_mul, h, map_zero]
      exact mul_ne_zero ha0 (pow_ne_zero _ hθρ) h'
    · intro n s hs
      have hs' : φ s ∈ t.𝒜 ((n * 1) • t.χ) := hmem _ s hs
      have hcθ : c * t.θ ρ ∈ t.𝒜 (-t.χ) := by
        have h := SetLike.mul_mem_graded hc ((hinv.base_range _).mpr ⟨ρ, rfl⟩)
        rwa [add_zero] at h
      have hb : φ s * (c * t.θ ρ) ^ n ∈ t.𝒜 ((0 : ℕ) • t.χ) := by
        have h := SetLike.mul_mem_graded hs' (SetLike.pow_mem_graded n hcθ)
        rwa [show (n * 1) • t.χ + n • (-t.χ) = (0 : ℕ) • t.χ by simp] at h
      obtain ⟨b', hb', hb'φ⟩ := hlift 0 _ hb
      refine ⟨b', hb', hφinj ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, hb'φ, hga, hcoe, mul_assoc, ← mul_pow,
        show c * t.θ ρ * a = a * c * t.θ ρ by ring, hac, ← pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- smooth
    change Smooth ((Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ)) ≫ _)
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψalg]
    exact routeCProjSmoothOfAway k S ℬ fun j F hj hF => hchart j F hj hF
  · -- proper
    change IsProper (Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ))
    infer_instance
  · -- birational
    obtain ⟨ρ, hρ⟩ := hΡne
    obtain ⟨g, ρ', F, N, hF, hg, hFg, hF0, -, H⟩ := hloc ρ hρ
    obtain ⟨hOI, -⟩ := projIsoOverUnitLocus S (Submodule k S) ℬ 1 one_pos g ρ' F hF hg hFg hF0 H
    let j := Proj.awayι ℬ F hF one_pos
    have hjπ : IsOpenImmersion (j ≫ rayProjMap ℬ ψ) := by
      have : j ≫ rayProjMap ℬ ψ = (j ≫ Proj.toSpecZero ℬ) ≫
          Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) :=
        (Category.assoc _ _ _).symm
      rw [this]
      infer_instance
    have hnt : Nontrivial (Away ℬ F) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have h' := congrArg HomogeneousLocalization.val h
      rw [val_zero, val_one, ← Localization.mk_zero 1, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
      obtain ⟨⟨_, M, rfl⟩, hc⟩ := h'
      simp only [OneMemClass.coe_one, mul_zero, mul_one] at hc
      exact pow_ne_zero M hF0 hc.symm
    refine ⟨⟨j.opensRange, ?_, (j ≫ rayProjMap ℬ ψ).opensRange, ?_,
      j.isoOpensRange.symm ≪≫ (j ≫ rayProjMap ℬ ψ).isoOpensRange⟩, ?_⟩
    · rw [Proj.opensRange_awayι]
      exact projDomainIrreducible S (Submodule k S) ℬ F hF0
    · refine (j ≫ rayProjMap ℬ ψ).opensRange.isOpen.dense ?_
      obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of (Away ℬ F))) :=
        inferInstanceAs (Nonempty (PrimeSpectrum _))
      exact ⟨(j ≫ rayProjMap ℬ ψ) y, y, rfl⟩
    · change (j.isoOpensRange.symm ≪≫ (j ≫ rayProjMap ℬ ψ).isoOpensRange).hom ≫
        (j ≫ rayProjMap ℬ ψ).opensRange.ι ≫ 𝟙 _ = j.opensRange.ι ≫ rayProjMap ℬ ψ
      rw [Category.comp_id, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Scheme.Hom.isoOpensRange_hom_ι, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  · -- isomorphism over `D(ρ)`
    intro ρ hρ
    obtain ⟨g, ρ', F, N, hF, hg, hFg, hF0, hρ', H⟩ := hloc ρ hρ
    have hres := projIsoOverUnitLocusRestrict S (Submodule k S) ℬ 1 one_pos g ρ' F hF hg hFg
      hF0 H
    have hU : Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens) =
        (PrimeSpectrum.basicOpen ρ' : (Spec (CommRingCat.of (ℬ 0))).Opens) := by
      rw [hρ', PrimeSpectrum.basicOpen_pow _ _ (Nat.succ_pos N)]
      rfl
    have hres' : IsIso (Proj.toSpecZero ℬ ∣_
        (Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens))) := hU ▸ hres
    have key := morphismRestrict_comp (Proj.toSpecZero ℬ)
      (Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ))
      (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)
    have hS : IsIso (Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ)) :=
      inferInstance
    have hS' : ∀ U : (Spec (CommRingCat.of R)).Opens,
        IsIso (Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) ∣_ U) :=
      fun U => inferInstance
    have hcomp : IsIso (Proj.toSpecZero ℬ ∣_
        (Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)) ≫
        Spec.map (CommRingCat.ofHom (R := R) (S := ℬ 0) ψ) ∣_
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hres' (hS' _)
    exact key ▸ hcomp

/-- Target for `Spec.RouteCFinalNamedIsoOffVertex`. -/
theorem routeCFinalNamedIsoOffVertex : Spec.RouteCFinalNamedIsoOffVertex.{u} := by
  intro k _ R _ _ _ 𝒜 _ t ht hfree ⟨d₀, hd₀, f₀, hf₀, hf₀0⟩ S _ _ ℬ _ φ ψ hray hψθ
  obtain ⟨hsm, hpr, hbir, hiso⟩ :=
    routeCFinalNamedModel k R {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} t ht hfree
      ⟨f₀, hf₀0, d₀, hd₀, hf₀⟩ (fun ρ hρ => hρ.1) S ℬ φ ψ hray hψθ
  refine ⟨hsm, hpr, hbir, ?_⟩
  have hglue := isIso_morphismRestrict_iSup (rayProjMap ℬ ψ)
    (fun ρ : {ρ : R // ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} =>
      (PrimeSpectrum.basicOpen (ρ : R) : (Spec (CommRingCat.of R)).Opens))
    (fun ρ => hiso ρ.1 ρ.2)
  exact (puncturedSpec_eq_iSup 𝒜) ▸ hglue

end QHKernels.ProjCoh

end
