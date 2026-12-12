module

/-
Resolution/M2Main.lean — proofs for task T053 (milestone M2 of lean/PLAN-scheme-M.md): the first
end-to-end statement, `Spec.StatementMSchemeFree` (T1), and its corollary for standard-graded
rings.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

The construction.  `B = R[s]` with the ℤ-grading `reesSub 𝒜` (Resolution/M2Rees.lean);
`B≥0 = rayAlgebra (reesSub 𝒜) 1` with the ℕ-grading `rayGrading (reesSub 𝒜) 1` (Resolution/Ray.lean);
`X' = Proj B≥0`, `π : X' → Spec (B≥0)_0 ≅ Spec R`.
* `reesEvalZero`, `reesZeroHom`: `(B≥0)_0 ≅ R` (evaluation at `s = 1`, bijective by `rees1`).
* `rees_chart_smooth`: the charts `D_+(f)`, `f ∈ R_d`, `d > 0`, are smooth (`rayChartSmoothOfFree`,
  `reesAwaySmooth`, `puncturedSmoothAway`, and freeness of `B` on `D(f)` from `FreeOffVertex`).
* `rees_irrelevant_le_radical`: these `f` generate the irrelevant ideal of `B≥0` up to radical
  (`(r s^a)^(a+1) = r · (r^a s^(a(a+1)))`).
* `statementMSchemeFree_of_pos`: smoothness (`routeCProjSmoothOfAwayRadicalCover`), properness
  (`raySubringFiniteType` and Mathlib's instance), birationality (`projIsoOverUnitLocus` with
  `g = f`, `ρ = f s^d`, and `projDomainIrreducible`).
* `statementMSchemeFree_of_trivial`: the case `R = k`.
* `statementMSchemeFree`, `standardGradedFreeOffVertex`, `statementMSchemeStandardGraded`.
-/
public import QHKernels.Spec.RouteCM2
public import QHKernels.Resolution.M2Graded
public import QHKernels.Resolution.M2Rees
public import QHKernels.Resolution.M2Proj
public import QHKernels.Resolution.Ray
public import QHKernels.Foundations.ProjProper

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory HomogeneousLocalization DirectSum Polynomial

universe u

section Nonneg

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

theorem ray_one_injective : Function.Injective fun j : ℕ => j • (1 : ℤ) := fun a b h => by
  simpa using h

/-- The grading of `B≥0 = ⊕_{n ≥ 0} B_n`, `B = R[s]`: the ray subring of `B` for `χ = 1`. -/
noncomputable instance reesNonneg.gradedAlgebra :
    GradedAlgebra (rayGrading (reesSub 𝒜) (1 : ℤ)) :=
  rayGrading.gradedAlgebra (reesSub 𝒜) (1 : ℤ) ray_one_injective

theorem mem_reesNonneg {p : R[X]} {j : ℕ} (hp : p ∈ reesSub 𝒜 (j : ℤ)) :
    p ∈ rayAlgebra (reesSub 𝒜) (1 : ℤ) :=
  mem_rayAlgebra_of_mem (reesSub 𝒜) (1 : ℤ) (j := j) (by rwa [nsmul_one])

theorem mem_reesNonnegGrading {s : rayAlgebra (reesSub 𝒜) (1 : ℤ)} {j : ℕ} :
    s ∈ rayGrading (reesSub 𝒜) (1 : ℤ) j ↔ (s : R[X]) ∈ reesSub 𝒜 (j : ℤ) := by
  rw [mem_rayGrading, nsmul_one]

theorem reesNonneg_isRaySubring :
    Spec.IsRaySubring (reesSub 𝒜) (1 : ℤ) (rayGrading (reesSub 𝒜) (1 : ℤ))
      ((rayAlgebra (reesSub 𝒜) (1 : ℤ)).val : rayAlgebra (reesSub 𝒜) (1 : ℤ) →+* R[X]) := by
  refine ⟨Subtype.val_injective, fun j a =>
    ⟨?_, fun ha => ⟨⟨a, mem_rayAlgebra_of_mem _ _ ha⟩, ha, rfl⟩⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact hb

/-- Evaluation at `s = 1`, from the degree-0 part of `B≥0` to `R`. -/
noncomputable def reesEvalZero : rayGrading (reesSub 𝒜) (1 : ℤ) 0 →+* R :=
  (Polynomial.evalRingHom (1 : R)).comp
    ((rayAlgebra (reesSub 𝒜) (1 : ℤ)).val.toRingHom.comp
      (algebraMap (rayGrading (reesSub 𝒜) (1 : ℤ) 0) (rayAlgebra (reesSub 𝒜) (1 : ℤ))))

theorem reesEvalZero_apply (x : rayGrading (reesSub 𝒜) (1 : ℤ) 0) :
    reesEvalZero 𝒜 x = (((x : rayAlgebra (reesSub 𝒜) (1 : ℤ)) : R[X])).eval 1 := rfl

theorem reesEvalZero_bijective : Function.Bijective (reesEvalZero 𝒜) := by
  have hb := rees1 R (Submodule k R) 𝒜 0
  refine ⟨fun x y hxy => ?_, fun r => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact hb.injOn ((mem_reesNonnegGrading 𝒜).mp x.2) ((mem_reesNonnegGrading 𝒜).mp y.2) hxy
  · obtain ⟨p, hp, rfl⟩ := hb.surjOn (show r ∈ Spec.truncGE 𝒜 0 from fun m hm => by omega)
    exact ⟨⟨⟨p, mem_reesNonneg 𝒜 (j := 0) hp⟩, (mem_reesNonnegGrading 𝒜).mpr hp⟩, rfl⟩

theorem reesEvalZero_algebraMap (c : k) :
    reesEvalZero 𝒜 (algebraMap k (rayGrading (reesSub 𝒜) (1 : ℤ) 0) c) = algebraMap k R c := by
  rw [reesEvalZero_apply]
  change (algebraMap k R[X] c).eval 1 = _
  rw [Polynomial.algebraMap_apply, eval_C]

/-- The inverse of `reesEvalZero`: the isomorphism `R ≅ (B≥0)_0`, `r ↦ Σ_a r_a s^a`. -/
noncomputable def reesZeroHom : R →+* rayGrading (reesSub 𝒜) (1 : ℤ) 0 :=
  (RingEquiv.ofBijective (reesEvalZero 𝒜) (reesEvalZero_bijective 𝒜)).symm.toRingHom

theorem reesEvalZero_reesZeroHom (r : R) : reesEvalZero 𝒜 (reesZeroHom 𝒜 r) = r :=
  (RingEquiv.ofBijective (reesEvalZero 𝒜) (reesEvalZero_bijective 𝒜)).apply_symm_apply r

theorem reesZeroHom_bijective : Function.Bijective (reesZeroHom 𝒜) :=
  (RingEquiv.ofBijective (reesEvalZero 𝒜) (reesEvalZero_bijective 𝒜)).symm.bijective

theorem reesZeroHom_comp_algebraMap :
    (reesZeroHom 𝒜).comp (algebraMap k R) =
      algebraMap k (rayGrading (reesSub 𝒜) (1 : ℤ) 0) := by
  ext c : 1
  apply (reesEvalZero_bijective 𝒜).1
  rw [reesEvalZero_algebraMap]
  exact reesEvalZero_reesZeroHom 𝒜 _

end Nonneg

section Charts

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

theorem mem_irrelevant_of_mem_pos {d : ℕ} (hd : 0 < d) {f : R} (hf : f ∈ 𝒜 d) :
    f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  change GradedRing.proj 𝒜 0 f = 0
  rw [GradedRing.proj_apply]
  exact decompose_of_mem_ne 𝒜 hf hd.ne'

/-- Freeness of `R` off the vertex gives freeness of `B = R[s]` on `D(f)`, `f ∈ R_d`, `d > 0`. -/
theorem rees_stabLattice_eq_top (hfree : Spec.FreeOffVertex 𝒜) {d : ℕ} (hd : 0 < d) {f : R}
    (hf : f ∈ 𝒜 d) (P : Ideal R[X]) (hP : P.IsPrime) (hPh : P.IsHomogeneous (reesSub 𝒜))
    (hfP : C f ∉ P) : Spec.stabLattice (reesSub 𝒜) P = ⊤ := by
  have hQh : (P.comap (C : R →+* R[X])).IsHomogeneous 𝒜 :=
    comap_isHomogeneous 𝒜 (reesSub 𝒜) (C : R →+* R[X]) (fun n : ℕ => (n : ℤ))
      Nat.cast_injective (fun i a ha => C_mem_reesSub 𝒜 ha) hPh
  have hirr : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ P.comap (C : R →+* R[X]) :=
    fun h => hfP (h (mem_irrelevant_of_mem_pos 𝒜 hd hf))
  obtain ⟨n, ⟨a, ha, haP⟩, b, hb, hbP⟩ := hfree _ (hP.comap _) hQh hirr
  have h1 : (n : ℤ) ∈ Spec.stabLattice (reesSub 𝒜) P :=
    AddSubgroup.subset_closure ⟨C a, C_mem_reesSub 𝒜 ha, haP⟩
  have h2 : ((n + 1 : ℕ) : ℤ) ∈ Spec.stabLattice (reesSub 𝒜) P :=
    AddSubgroup.subset_closure ⟨C b, C_mem_reesSub 𝒜 hb, hbP⟩
  have h3 : (1 : ℤ) ∈ Spec.stabLattice (reesSub 𝒜) P := by
    have h := sub_mem h2 h1
    rwa [show ((n + 1 : ℕ) : ℤ) - n = 1 by push_cast; ring] at h
  rw [eq_top_iff]
  intro z _
  have h := AddSubgroup.zsmul_mem _ h3 z
  rwa [smul_eq_mul, mul_one] at h

/-- The charts `D_+(f)`, `f ∈ R_d`, `d > 0`, of `Proj B≥0` are smooth over `k`. -/
theorem rees_chart_smooth (hQ : Spec.QHSetting k R 𝒜) (hfree : Spec.FreeOffVertex 𝒜) {d : ℕ}
    (hd : 0 < d) {f : R} (hf : f ∈ 𝒜 d) (hC : C f ∈ rayAlgebra (reesSub 𝒜) (1 : ℤ)) :
    ((fromZeroRingHom (rayGrading (reesSub 𝒜) (1 : ℤ))
      (Submonoid.powers (⟨C f, hC⟩ : rayAlgebra (reesSub 𝒜) (1 : ℤ)))).comp
      (algebraMap k (rayGrading (reesSub 𝒜) (1 : ℤ) 0))).Smooth := by
  refine rayChartSmoothOfFree k R[X] ℤ (reesSub 𝒜) PUnit.{1} (Module.Basis.singleton PUnit ℤ)
    (1 : ℤ) (rayAlgebra (reesSub 𝒜) (1 : ℤ)) (rayGrading (reesSub 𝒜) (1 : ℤ))
    (rayAlgebra (reesSub 𝒜) (1 : ℤ)).val (reesNonneg_isRaySubring 𝒜) d ⟨C f, hC⟩
    ((mem_reesNonnegGrading 𝒜).mpr (C_mem_reesSub 𝒜 hf)) ?_ ?_
  · exact reesAwaySmooth k R f
      (puncturedSmoothAway k R 𝒜 hQ f (mem_irrelevant_of_mem_pos 𝒜 hd hf))
  · exact fun P hP hPh hfP => rees_stabLattice_eq_top 𝒜 hfree hd hf P hP hPh hfP

/-- The elements `f ∈ R_d`, `d > 0`, generate the irrelevant ideal of `B≥0` up to radical. -/
theorem rees_irrelevant_le_radical :
    (HomogeneousIdeal.irrelevant (rayGrading (reesSub 𝒜) (1 : ℤ))).toIdeal ≤
      (Ideal.span (Set.range fun x : {x : ℕ × R // 0 < x.1 ∧ x.2 ∈ 𝒜 x.1} =>
        (⟨C x.1.2, mem_reesNonneg 𝒜 (C_mem_reesSub 𝒜 x.2.2)⟩ :
          rayAlgebra (reesSub 𝒜) (1 : ℤ)))).radical := by
  classical
  have key : ∀ n : ℕ, 0 < n → ∀ z : rayAlgebra (reesSub 𝒜) (1 : ℤ),
      z ∈ rayGrading (reesSub 𝒜) (1 : ℤ) n →
      z ∈ (Ideal.span (Set.range fun x : {x : ℕ × R // 0 < x.1 ∧ x.2 ∈ 𝒜 x.1} =>
        (⟨C x.1.2, mem_reesNonneg 𝒜 (C_mem_reesSub 𝒜 x.2.2)⟩ :
          rayAlgebra (reesSub 𝒜) (1 : ℤ)))).radical := by
    intro n hn z hz
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hz' : (z : R[X]) ∈ Spec.reesPiece 𝒜 ((n + 1 : ℕ) : ℤ) := (mem_reesNonnegGrading 𝒜).mp hz
    have hcoeff : ∀ a : ℕ, (z : R[X]).coeff a ∈ 𝒜 (n + 1 + a) := by
      intro a
      have h := (hz' a).1 (by positivity)
      rwa [show (((n + 1 : ℕ) : ℤ) + a).toNat = n + 1 + a by omega] at h
    have hmon : ∀ a : ℕ, monomial a ((z : R[X]).coeff a) ∈ reesSub 𝒜 ((n + 1 : ℕ) : ℤ) := by
      intro a
      have h := monomial_mem_reesPiece 𝒜 (a := a) (hcoeff a)
      rwa [show ((n + 1 + a : ℕ) : ℤ) - a = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h
    have hu : ∀ a : ℕ, monomial (a * (a + 1)) ((z : R[X]).coeff a ^ a) ∈
        reesSub 𝒜 ((a * n : ℕ) : ℤ) := by
      intro a
      have hpow : (z : R[X]).coeff a ^ a ∈ 𝒜 (a • (n + 1 + a)) :=
        SetLike.pow_mem_graded a (hcoeff a)
      have h := monomial_mem_reesPiece 𝒜 (a := a * (a + 1)) hpow
      rwa [show ((a • (n + 1 + a) : ℕ) : ℤ) - (a * (a + 1) : ℕ) = ((a * n : ℕ) : ℤ) by
        rw [smul_eq_mul]; push_cast; ring] at h
    have hsum : z = ∑ a ∈ (z : R[X]).support,
        (⟨monomial a ((z : R[X]).coeff a), mem_reesNonneg 𝒜 (hmon a)⟩ :
          rayAlgebra (reesSub 𝒜) (1 : ℤ)) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact as_sum_support (z : R[X])
    rw [hsum]
    refine Ideal.sum_mem _ fun a _ => ?_
    refine ⟨a + 1, ?_⟩
    have e : (⟨monomial a ((z : R[X]).coeff a), mem_reesNonneg 𝒜 (hmon a)⟩ :
        rayAlgebra (reesSub 𝒜) (1 : ℤ)) ^ (a + 1) =
        (⟨C ((z : R[X]).coeff a), mem_reesNonneg 𝒜 (C_mem_reesSub 𝒜 (hcoeff a))⟩ :
          rayAlgebra (reesSub 𝒜) (1 : ℤ)) *
        ⟨monomial (a * (a + 1)) ((z : R[X]).coeff a ^ a), mem_reesNonneg 𝒜 (hu a)⟩ := by
      apply Subtype.ext
      change monomial a ((z : R[X]).coeff a) ^ (a + 1) =
        C ((z : R[X]).coeff a) * monomial (a * (a + 1)) ((z : R[X]).coeff a ^ a)
      rw [monomial_pow, C_mul_monomial, pow_succ']
    rw [e]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span ⟨⟨(n + 1 + a, (z : R[X]).coeff a), by omega, hcoeff a⟩, rfl⟩)
  intro z hz
  rw [← DirectSum.sum_support_decompose (rayGrading (reesSub 𝒜) (1 : ℤ)) z]
  refine Ideal.sum_mem _ fun c _ => ?_
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : ((decompose (rayGrading (reesSub 𝒜) (1 : ℤ)) z 0 :
        rayGrading (reesSub 𝒜) (1 : ℤ) 0) : rayAlgebra (reesSub 𝒜) (1 : ℤ)) = 0 := hz
    rw [h0]
    exact zero_mem _
  · exact key c (Nat.pos_of_ne_zero hc0) _ (SetLike.coe_mem _)

/-- `Proj B≥0` is smooth over `k` when the action is free off the vertex. -/
theorem rees_proj_smooth (hQ : Spec.QHSetting k R 𝒜) (hfree : Spec.FreeOffVertex 𝒜) :
    Smooth (Proj.toSpecZero (rayGrading (reesSub 𝒜) (1 : ℤ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (rayGrading (reesSub 𝒜) (1 : ℤ) 0)))) :=
  routeCProjSmoothOfAwayRadicalCover k (rayAlgebra (reesSub 𝒜) (1 : ℤ))
    (rayGrading (reesSub 𝒜) (1 : ℤ)) {x : ℕ × R // 0 < x.1 ∧ x.2 ∈ 𝒜 x.1}
    (fun x => ⟨C x.1.2, mem_reesNonneg 𝒜 (C_mem_reesSub 𝒜 x.2.2)⟩) (fun x => x.1.1)
    (fun x => (mem_reesNonnegGrading 𝒜).mpr (C_mem_reesSub 𝒜 x.2.2)) (fun x => x.2.1)
    (rees_irrelevant_le_radical 𝒜)
    (fun x => rees_chart_smooth 𝒜 hQ hfree x.2.1 x.2.2 _)

end Charts

section Main

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- The case with a non-zero element of positive degree: `X' = Proj B≥0`. -/
theorem statementMSchemeFree_of_pos (hQ : Spec.QHSetting k R 𝒜) (hfree : Spec.FreeOffVertex 𝒜)
    {d : ℕ} (hd : 0 < d) {f : R} (hf : f ∈ 𝒜 d) (hf0 : f ≠ 0) :
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) := by
  have hψ := reesZeroHom_comp_algebraMap 𝒜
  have hiso : IsIso (CommRingCat.ofHom (R := R) (S := rayGrading (reesSub 𝒜) (1 : ℤ) 0) (reesZeroHom 𝒜)) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (R := R) (S := rayGrading (reesSub 𝒜) (1 : ℤ) 0) (reesZeroHom 𝒜))).mpr
      (reesZeroHom_bijective 𝒜)
  -- finite type, properness
  have hftR : Algebra.FiniteType k R := hQ.1
  have hft : Algebra.FiniteType (rayGrading (reesSub 𝒜) (1 : ℤ) 0)
      (rayAlgebra (reesSub 𝒜) (1 : ℤ)) :=
    raySubringFiniteType k R[X] ℤ (reesSub 𝒜) (1 : ℤ) (rayAlgebra (reesSub 𝒜) (1 : ℤ))
      (Submodule k (rayAlgebra (reesSub 𝒜) (1 : ℤ))) (rayGrading (reesSub 𝒜) (1 : ℤ)) _
      inferInstance (reesNonneg_isRaySubring 𝒜)
  refine ⟨Proj (rayGrading (reesSub 𝒜) (1 : ℤ)),
    Proj.toSpecZero (rayGrading (reesSub 𝒜) (1 : ℤ)) ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading (reesSub 𝒜) (1 : ℤ) 0) (reesZeroHom 𝒜)), ?_, ?_, ?_⟩
  · -- smooth
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
    exact rees_proj_smooth 𝒜 hQ hfree
  · infer_instance
  · -- birational
    have hCf : C f ∈ reesSub 𝒜 (d : ℤ) := C_mem_reesSub 𝒜 hf
    have hρ' : C f * X ^ d ∈ reesSub 𝒜 ((0 : ℕ) : ℤ) := by
      have h := SetLike.mul_mem_graded hCf (SetLike.pow_mem_graded d (X_mem_reesSub 𝒜))
      rwa [show (d : ℤ) + d • (-1 : ℤ) = ((0 : ℕ) : ℤ) by simp] at h
    let g : rayAlgebra (reesSub 𝒜) (1 : ℤ) := ⟨C f, mem_reesNonneg 𝒜 hCf⟩
    let ρ₀ : rayAlgebra (reesSub 𝒜) (1 : ℤ) := ⟨C f * X ^ d, mem_reesNonneg 𝒜 hρ'⟩
    have hg : g ∈ rayGrading (reesSub 𝒜) (1 : ℤ) d := (mem_reesNonnegGrading 𝒜).mpr hCf
    have hρ₀ : ρ₀ ∈ rayGrading (reesSub 𝒜) (1 : ℤ) 0 := (mem_reesNonnegGrading 𝒜).mpr hρ'
    have hF : g * ρ₀ ∈ rayGrading (reesSub 𝒜) (1 : ℤ) d := by
      have h := SetLike.mul_mem_graded hg hρ₀
      rwa [add_zero] at h
    have hF0 : g * ρ₀ ≠ 0 := by
      intro h
      have h' : (C f * (C f * X ^ d) : R[X]) = 0 := congrArg Subtype.val h
      have hC : (C f : R[X]) ≠ 0 := C_ne_zero.mpr hf0
      exact mul_ne_zero hC (mul_ne_zero hC (pow_ne_zero d X_ne_zero)) h'
    have H : ∀ (n : ℕ), ∀ a ∈ rayGrading (reesSub 𝒜) (1 : ℤ) (n * d),
        ∃ b ∈ rayGrading (reesSub 𝒜) (1 : ℤ) 0,
          b * g ^ n = a * ((⟨ρ₀, hρ₀⟩ : rayGrading (reesSub 𝒜) (1 : ℤ) 0) :
            rayAlgebra (reesSub 𝒜) (1 : ℤ)) ^ n := by
      intro n a ha
      have ha' : (a : R[X]) ∈ reesSub 𝒜 ((n * d : ℕ) : ℤ) := (mem_reesNonnegGrading 𝒜).mp ha
      have hb : (a : R[X]) * X ^ (n * d) ∈ reesSub 𝒜 ((0 : ℕ) : ℤ) := by
        have h := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded (n * d) (X_mem_reesSub 𝒜))
        rwa [show ((n * d : ℕ) : ℤ) + (n * d) • (-1 : ℤ) = ((0 : ℕ) : ℤ) by simp] at h
      refine ⟨⟨(a : R[X]) * X ^ (n * d), mem_reesNonneg 𝒜 hb⟩,
        (mem_reesNonnegGrading 𝒜).mpr hb, ?_⟩
      apply Subtype.ext
      change (a : R[X]) * X ^ (n * d) * C f ^ n = (a : R[X]) * (C f * X ^ d) ^ n
      rw [mul_pow, pow_mul]
      ring
    obtain ⟨hOI, hrange⟩ := projIsoOverUnitLocus (rayAlgebra (reesSub 𝒜) (1 : ℤ))
      (Submodule k (rayAlgebra (reesSub 𝒜) (1 : ℤ))) (rayGrading (reesSub 𝒜) (1 : ℤ)) d hd g
      ⟨ρ₀, hρ₀⟩ (g * ρ₀) hF hg rfl hF0 H
    let j := Proj.awayι (rayGrading (reesSub 𝒜) (1 : ℤ)) (g * ρ₀) hF hd
    let π := Proj.toSpecZero (rayGrading (reesSub 𝒜) (1 : ℤ)) ≫
      Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading (reesSub 𝒜) (1 : ℤ) 0) (reesZeroHom 𝒜))
    have hjπ : IsOpenImmersion (j ≫ π) := by
      have : j ≫ π = (j ≫ Proj.toSpecZero (rayGrading (reesSub 𝒜) (1 : ℤ))) ≫
          Spec.map (CommRingCat.ofHom (R := R) (S := rayGrading (reesSub 𝒜) (1 : ℤ) 0) (reesZeroHom 𝒜)) :=
        (Category.assoc _ _ _).symm
      rw [this]
      infer_instance
    -- the chart ring is non-trivial
    have hnt : Nontrivial (Away (rayGrading (reesSub 𝒜) (1 : ℤ)) (g * ρ₀)) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have h' := congrArg HomogeneousLocalization.val h
      rw [val_zero, val_one, ← Localization.mk_zero 1, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
      obtain ⟨⟨_, N, rfl⟩, hc⟩ := h'
      simp only [OneMemClass.coe_one, mul_zero, mul_one] at hc
      exact pow_ne_zero N hF0 hc.symm
    refine ⟨⟨j.opensRange, ?_, (j ≫ π).opensRange, ?_,
      j.isoOpensRange.symm ≪≫ (j ≫ π).isoOpensRange⟩, ?_⟩
    · rw [Proj.opensRange_awayι]
      exact projDomainIrreducible (rayAlgebra (reesSub 𝒜) (1 : ℤ))
        (Submodule k (rayAlgebra (reesSub 𝒜) (1 : ℤ))) (rayGrading (reesSub 𝒜) (1 : ℤ)) (g * ρ₀)
        hF0
    · refine (j ≫ π).opensRange.isOpen.dense ?_
      obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of
          (Away (rayGrading (reesSub 𝒜) (1 : ℤ)) (g * ρ₀)))) :=
        inferInstanceAs (Nonempty (PrimeSpectrum _))
      exact ⟨(j ≫ π) y, y, rfl⟩
    · change (j.isoOpensRange.symm ≪≫ (j ≫ π).isoOpensRange).hom ≫ (j ≫ π).opensRange.ι ≫ 𝟙 _ =
        j.opensRange.ι ≫ π
      rw [Category.comp_id, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Scheme.Hom.isoOpensRange_hom_ι, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]

/-- The case `R = k`: no non-zero element of positive degree; `X' = Spec R`. -/
theorem statementMSchemeFree_of_trivial (hQ : Spec.QHSetting k R 𝒜)
    (h0 : ∀ d : ℕ, 0 < d → ∀ f ∈ 𝒜 d, f = 0) :
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) := by
  classical
  have hbij : Function.Bijective (algebraMap k R) := by
    refine ⟨(algebraMap k R).injective, fun r => ?_⟩
    have hr : r ∈ 𝒜 0 := by
      rw [← DirectSum.sum_support_decompose 𝒜 r]
      refine sum_mem fun c _ => ?_
      by_cases hc : c = 0
      · subst hc
        exact SetLike.coe_mem _
      · rw [h0 c (Nat.pos_of_ne_zero hc) _ (SetLike.coe_mem _)]
        exact zero_mem _
    exact hQ.2.1 r hr
  refine ⟨Spec (CommRingCat.of R), 𝟙 _, ?_, inferInstance, Scheme.BirationalOver.refl _⟩
  rw [Category.id_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.Smooth.of_bijective hbij

end Main

/-- Target for `Spec.StatementMSchemeFree`. -/
theorem statementMSchemeFree : Spec.StatementMSchemeFree.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ hfree
  by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0
  · obtain ⟨d, hd, f, hf, hf0⟩ := h
    exact statementMSchemeFree_of_pos 𝒜 hQ hfree hd hf hf0
  · refine statementMSchemeFree_of_trivial 𝒜 hQ fun d hd f hf => ?_
    by_contra hf0
    exact h ⟨d, hd, f, hf, hf0⟩

/-- Target for `Spec.StandardGradedFreeOffVertex`. -/
theorem standardGradedFreeOffVertex : Spec.StandardGradedFreeOffVertex.{u} := by
  intro k _ R _ _ 𝒜 _ hgen P hP hPh hirr
  refine ⟨0, ⟨1, SetLike.GradedOne.one_mem, fun h => hP.ne_top ((P.eq_top_iff_one).2 h)⟩, ?_⟩
  by_contra hall
  push Not at hall
  rw [zero_add] at hall
  refine hirr fun x hx => ?_
  have hx0 : GradedRing.projZeroRingHom 𝒜 x = 0 := hx
  have key : ∀ y : R, y - GradedRing.projZeroRingHom 𝒜 y ∈ P := by
    intro y
    have hy : y ∈ Algebra.adjoin k (𝒜 1 : Set R) := by rw [hgen]; exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne 𝒜 hy one_ne_zero,
        sub_zero]
      exact hall y hy
    | algebraMap r =>
      have hr : algebraMap k R r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
      rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_same 𝒜 hr, sub_self]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add, add_sub_add_comm]
      exact add_mem hy hz
    | mul y z _ _ hy hz =>
      have e : y * z - GradedRing.projZeroRingHom 𝒜 (y * z) =
          y * (z - GradedRing.projZeroRingHom 𝒜 z) +
          (y - GradedRing.projZeroRingHom 𝒜 y) * GradedRing.projZeroRingHom 𝒜 z := by
        rw [map_mul]
        ring
      rw [e]
      exact add_mem (P.mul_mem_left _ hz) (P.mul_mem_right _ hy)
  have h := key x
  rwa [hx0, sub_zero] at h

/-- Target for `Spec.StatementMSchemeStandardGraded`. -/
theorem statementMSchemeStandardGraded : Spec.StatementMSchemeStandardGraded.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ hgen
  exact statementMSchemeFree k R 𝒜 hQ (standardGradedFreeOffVertex k R 𝒜 hgen)

end QHKernels.RouteC

end
