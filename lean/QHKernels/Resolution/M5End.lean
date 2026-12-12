module

/-
Resolution/M5End.lean — proofs for task T057 (milestones M5 and M6 of lean/PLAN-scheme-M.md), part 6:
the end of docs/notes-ja/route-c-proof-2026-12-10.md §6, `Spec.RouteCEnd`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

For a datum satisfying `RouteCInv` with a free action on the good set:
`S = rayAlgebra 𝒜 χ = ⊕_{j ≥ 0} A_{jχ}` with the grading `rayGrading 𝒜 χ`; `X' = Proj S`;
`π : X' → Spec S_0 ≅ Spec R` (the isomorphism `ψ : R → S_0` induced by `θ`).
* smooth: every chart `D_+(F)` (`rayChartSmoothOfFree`); `A_F` is smooth because every prime `q`
  with `F ∉ q` has a homogeneous prime `P ⊆ q` with the same homogeneous elements, `P` is
  semistable, hence in `G` (`semistableSubsetGood`), and (I1) gives `h ∉ q` with `A_h` smooth;
* proper: `raySubringFiniteType` and Mathlib's instance;
* over `D(ρ)`, `ρ ∈ Ρ`: (I4) gives `a ∈ A_χ`, `c ∈ A_{−χ}` with `a c = ρ^N`; L10 with `g = a`,
  `ρ' = ρ^{N+1}` (`projIsoOverUnitLocusRestrict`);
* birational: `projIsoOverUnitLocus` and `projDomainIrreducible`, as in Resolution/M2Main.lean.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.M5Lattice
public import QHKernels.Resolution.M5Proj
public import QHKernels.Resolution.M2Graded
public import QHKernels.Resolution.Ray
public import QHKernels.Foundations.ProjProper

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory HomogeneousLocalization DirectSum QHKernels.Spec

universe u

/-- Target for `Spec.RouteCEnd`. -/
theorem routeCEnd : Spec.RouteCEnd.{u} := by
  intro k _ R _ _ _ Ρ A _ _ ι _ _ 𝒜 _ J x d G Λ χ θ hinv hfreeG hΡne hΡ0
  have hdom : IsDomain A := hinv.isDomain
  have hfree : Module.Free ℤ ι := hinv.free
  have hfin : Module.Finite ℤ ι := hinv.finite
  let b := Module.Free.chooseBasis ℤ ι
  have hχinj : Function.Injective fun j : ℕ => j • χ := by
    intro i j hij
    have h : (i : ℤ) • χ = (j : ℤ) • χ := by
      rw [natCast_zsmul, natCast_zsmul]; exact hij
    exact_mod_cast smul_left_injective ℤ hinv.char_ne_zero h
  let hgr : GradedAlgebra (rayGrading 𝒜 χ) := rayGrading.gradedAlgebra 𝒜 χ hχinj
  have hray : Spec.IsRaySubring 𝒜 χ (rayGrading 𝒜 χ)
      ((rayAlgebra 𝒜 χ).val : rayAlgebra 𝒜 χ →+* A) := by
    refine ⟨Subtype.val_injective, fun j a =>
      ⟨?_, fun ha => ⟨⟨a, mem_rayAlgebra_of_mem _ _ ha⟩, ha, rfl⟩⟩⟩
    rintro ⟨s, hs, rfl⟩
    exact hs
  -- Lemma 1
  have hlem1 : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → ∀ (j : ℕ) (f : A), 0 < j →
      f ∈ 𝒜 (j • χ) → f ∉ P → P ∈ G :=
    semistableSubsetGood k A ι 𝒜 J x d hinv.gen_mem hinv.gen_top G Λ χ hinv.cert_pos hinv.cert
  -- the base
  have hθ0 : ∀ ρ : R, θ ρ ∈ 𝒜 ((0 : ℕ) • χ) := fun ρ => by
    rw [zero_smul]; exact (hinv.base_range _).mpr ⟨ρ, rfl⟩
  let ψ : R →+* rayGrading 𝒜 χ 0 :=
    { toFun := fun ρ => ⟨⟨θ ρ, mem_rayAlgebra_of_mem 𝒜 χ (hθ0 ρ)⟩,
        (mem_rayGrading 𝒜 χ).mpr (hθ0 ρ)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one θ))
      map_mul' := fun a a' => Subtype.ext (Subtype.ext (map_mul θ a a'))
      map_zero' := Subtype.ext (Subtype.ext (map_zero θ))
      map_add' := fun a a' => Subtype.ext (Subtype.ext (map_add θ a a')) }
  have hψcoe : ∀ ρ : R, (((ψ ρ : rayGrading 𝒜 χ 0) : rayAlgebra 𝒜 χ) : A) = θ ρ := fun _ => rfl
  have hψbij : Function.Bijective ψ := by
    refine ⟨fun a a' h => hinv.base_injective ?_, fun s => ?_⟩
    · rw [← hψcoe, ← hψcoe, h]
    · have hs : ((s : rayAlgebra 𝒜 χ) : A) ∈ 𝒜 0 := by
        have := (mem_rayGrading 𝒜 χ).mp s.2
        rwa [zero_smul] at this
      obtain ⟨ρ, hρ⟩ := (hinv.base_range _).mp hs
      exact ⟨ρ, Subtype.ext (Subtype.ext hρ)⟩
  have hψalg : ψ.comp (algebraMap k R) = algebraMap k (rayGrading 𝒜 χ 0) := by
    ext c : 1
    exact Subtype.ext (Subtype.ext (θ.commutes c))
  have hiso : IsIso (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) :=
    (ConcreteCategory.isIso_iff_bijective
      (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ)).mpr hψbij
  have hft : Algebra.FiniteType (rayGrading 𝒜 χ 0) (rayAlgebra 𝒜 χ) :=
    raySubringFiniteType k A ι 𝒜 χ (rayAlgebra 𝒜 χ) (Submodule k (rayAlgebra 𝒜 χ))
      (rayGrading 𝒜 χ) _ hinv.finiteType hray
  -- the charts are smooth
  have hchart : ∀ (j : ℕ) (F : rayAlgebra 𝒜 χ), 0 < j → F ∈ rayGrading 𝒜 χ j →
      ((fromZeroRingHom (rayGrading 𝒜 χ) (Submonoid.powers F)).comp
        (algebraMap k (rayGrading 𝒜 χ 0))).Smooth := by
    intro j F hj hF
    have hFA : (F : A) ∈ 𝒜 (j • χ) := (mem_rayGrading 𝒜 χ).mp hF
    refine rayChartSmoothOfFree k A ι 𝒜 _ b χ (rayAlgebra 𝒜 χ) (rayGrading 𝒜 χ)
      (rayAlgebra 𝒜 χ).val hray j F hF ?_ ?_
    · refine smooth_away_of_forall_prime (F : A) fun q hq hFq => ?_
      obtain ⟨P, hP, hPh, hPq, hmem⟩ := exists_homogeneous_prime_of_basis 𝒜 b q hq
      have hPG : P ∈ G := hlem1 P hP hPh j F hj hFA fun hFP => hFq (hPq hFP)
      obtain ⟨m, h, hm, hhP, hsm⟩ := hinv.smooth P hPG
      exact ⟨h, fun hhq => hhP (hmem m h hm hhq), hsm⟩
    · exact fun P hP hPh hFP => hfreeG P (hlem1 P hP hPh j F hj hFA hFP)
  -- the unit loci
  have hloc : ∀ ρ ∈ Ρ, ∃ (g : rayAlgebra 𝒜 χ) (ρ' : rayGrading 𝒜 χ 0) (F : rayAlgebra 𝒜 χ)
      (N : ℕ), F ∈ rayGrading 𝒜 χ 1 ∧ g ∈ rayGrading 𝒜 χ 1 ∧ F = g * ρ' ∧ F ≠ 0 ∧
      ρ' = ψ ρ ^ (N + 1) ∧
      ∀ (n : ℕ), ∀ a ∈ rayGrading 𝒜 χ (n * 1), ∃ b ∈ rayGrading 𝒜 χ 0,
        b * g ^ n = a * ((ρ' : rayGrading 𝒜 χ 0) : rayAlgebra 𝒜 χ) ^ n := by
    intro ρ hρ
    obtain ⟨a, ha, c, hc, N, hac⟩ := hinv.units ρ hρ χ
    have hθρ : θ ρ ≠ 0 := fun h => hΡ0 ρ hρ (hinv.base_injective (h.trans (map_zero θ).symm))
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hac
      exact pow_ne_zero N hθρ hac.symm
    have ha1 : a ∈ 𝒜 ((1 : ℕ) • χ) := by rwa [one_smul]
    let g : rayAlgebra 𝒜 χ := ⟨a, mem_rayAlgebra_of_mem 𝒜 χ ha1⟩
    have hg : g ∈ rayGrading 𝒜 χ 1 := (mem_rayGrading 𝒜 χ).mpr ha1
    have hF : g * ((ψ ρ ^ (N + 1) : rayGrading 𝒜 χ 0) : rayAlgebra 𝒜 χ) ∈
        rayGrading 𝒜 χ 1 := by
      have h := SetLike.mul_mem_graded hg (ψ ρ ^ (N + 1) : rayGrading 𝒜 χ 0).2
      rwa [add_zero] at h
    have hcoe : (((ψ ρ ^ (N + 1) : rayGrading 𝒜 χ 0) : rayAlgebra 𝒜 χ) : A) =
        θ ρ ^ (N + 1) := rfl
    refine ⟨g, ψ ρ ^ (N + 1), _, N, hF, hg, rfl, ?_, rfl, ?_⟩
    · intro h
      have h' : a * θ ρ ^ (N + 1) = 0 := congrArg Subtype.val h
      exact mul_ne_zero ha0 (pow_ne_zero _ hθρ) h'
    · intro n s hs
      have hs' : (s : A) ∈ 𝒜 ((n * 1) • χ) := (mem_rayGrading 𝒜 χ).mp hs
      have hcθ : c * θ ρ ∈ 𝒜 (-χ) := by
        have h := SetLike.mul_mem_graded hc ((hinv.base_range _).mpr ⟨ρ, rfl⟩)
        rwa [add_zero] at h
      have hb : (s : A) * (c * θ ρ) ^ n ∈ 𝒜 ((0 : ℕ) • χ) := by
        have h := SetLike.mul_mem_graded hs' (SetLike.pow_mem_graded n hcθ)
        rwa [show (n * 1) • χ + n • (-χ) = (0 : ℕ) • χ by simp] at h
      refine ⟨⟨(s : A) * (c * θ ρ) ^ n, mem_rayAlgebra_of_mem 𝒜 χ hb⟩,
        (mem_rayGrading 𝒜 χ).mpr hb, Subtype.ext ?_⟩
      change (s : A) * (c * θ ρ) ^ n * a ^ n = (s : A) * (θ ρ ^ (N + 1)) ^ n
      rw [mul_assoc, ← mul_pow, show c * θ ρ * a = a * c * θ ρ by ring, hac, ← pow_succ]
  let π : Proj (rayGrading 𝒜 χ) ⟶ Spec (CommRingCat.of R) :=
    Proj.toSpecZero (rayGrading 𝒜 χ) ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ)
  refine ⟨Proj (rayGrading 𝒜 χ), π, ?_, ?_, ?_, ?_⟩
  · -- smooth
    change Smooth ((Proj.toSpecZero (rayGrading 𝒜 χ) ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ)) ≫ _)
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψalg]
    exact routeCProjSmoothOfAway k (rayAlgebra 𝒜 χ) (rayGrading 𝒜 χ)
      fun j F hj hF => hchart j F hj hF
  · -- proper
    change IsProper (Proj.toSpecZero (rayGrading 𝒜 χ) ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ))
    infer_instance
  · -- birational
    obtain ⟨ρ, hρ⟩ := hΡne
    obtain ⟨g, ρ', F, N, hF, hg, hFg, hF0, -, H⟩ := hloc ρ hρ
    obtain ⟨hOI, -⟩ := projIsoOverUnitLocus (rayAlgebra 𝒜 χ)
      (Submodule k (rayAlgebra 𝒜 χ)) (rayGrading 𝒜 χ) 1 one_pos g ρ' F hF hg hFg hF0 H
    let j := Proj.awayι (rayGrading 𝒜 χ) F hF one_pos
    have hjπ : IsOpenImmersion (j ≫ π) := by
      have : j ≫ π = (j ≫ Proj.toSpecZero (rayGrading 𝒜 χ)) ≫
          Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) :=
        (Category.assoc _ _ _).symm
      rw [this]
      infer_instance
    have hnt : Nontrivial (Away (rayGrading 𝒜 χ) F) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have h' := congrArg HomogeneousLocalization.val h
      rw [val_zero, val_one, ← Localization.mk_zero 1, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
      obtain ⟨⟨_, M, rfl⟩, hc⟩ := h'
      simp only [OneMemClass.coe_one, mul_zero, mul_one] at hc
      exact pow_ne_zero M hF0 hc.symm
    refine ⟨⟨j.opensRange, ?_, (j ≫ π).opensRange, ?_,
      j.isoOpensRange.symm ≪≫ (j ≫ π).isoOpensRange⟩, ?_⟩
    · rw [Proj.opensRange_awayι]
      exact projDomainIrreducible (rayAlgebra 𝒜 χ) (Submodule k (rayAlgebra 𝒜 χ))
        (rayGrading 𝒜 χ) F hF0
    · refine (j ≫ π).opensRange.isOpen.dense ?_
      obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of (Away (rayGrading 𝒜 χ) F))) :=
        inferInstanceAs (Nonempty (PrimeSpectrum _))
      exact ⟨(j ≫ π) y, y, rfl⟩
    · change (j.isoOpensRange.symm ≪≫ (j ≫ π).isoOpensRange).hom ≫ (j ≫ π).opensRange.ι ≫ 𝟙 _ =
        j.opensRange.ι ≫ π
      rw [Category.comp_id, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Scheme.Hom.isoOpensRange_hom_ι, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  · -- isomorphism over `D(ρ)`
    intro ρ hρ
    obtain ⟨g, ρ', F, N, hF, hg, hFg, hF0, hρ', H⟩ := hloc ρ hρ
    have hres := projIsoOverUnitLocusRestrict (rayAlgebra 𝒜 χ)
      (Submodule k (rayAlgebra 𝒜 χ)) (rayGrading 𝒜 χ) 1 one_pos g ρ' F hF hg hFg hF0 H
    have hU : Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens) =
        (PrimeSpectrum.basicOpen ρ' : (Spec (CommRingCat.of (rayGrading 𝒜 χ 0))).Opens) := by
      rw [hρ', PrimeSpectrum.basicOpen_pow _ _ (Nat.succ_pos N)]
      rfl
    have hres' : IsIso (Proj.toSpecZero (rayGrading 𝒜 χ) ∣_
        (Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens))) := hU ▸ hres
    have key := morphismRestrict_comp (Proj.toSpecZero (rayGrading 𝒜 χ))
      (Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ))
      (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)
    have hS : IsIso (Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ)) :=
      inferInstance
    have hS' : ∀ U : (Spec (CommRingCat.of R)).Opens,
        IsIso (Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) ∣_ U) :=
      fun U => inferInstance
    have hcomp : IsIso (Proj.toSpecZero (rayGrading 𝒜 χ) ∣_
        (Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)) ≫
        Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading 𝒜 χ 0) ψ) ∣_
          (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hres' (hS' _)
    exact key ▸ hcomp

end QHKernels.RouteC

end
