module

/-
Resolution/M2Proj.lean — proofs for task T053 (= C08, C09 of lean/PLAN-scheme-M.md, milestone M2):
the scheme-level lemmas L7, L9, L10 and L5 with a covering up to radical.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `projDomainIrreducible` (L7): the zero ideal is a point of `Proj` lying in every non-empty open.
* `affineOpenCoverOfIrrelevantLERadical`, `routeCProjSmoothOfAwayRadicalCover` (L5, radical form).
* `isLocalization_away_of_unitLocus`, `projIsoOverUnitLocus` (L10): `(S_F)_0 = (S_0)_ρ`.
* `puncturedSmoothAway` (L9): `Spec R_f → Spec R` factors through the punctured cone.
-/
public import QHKernels.Spec.RouteCM2
public import QHKernels.Resolution.ProjSmooth

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u v w

/-- Target for `Spec.ProjDomainIrreducible`. -/
theorem projDomainIrreducible : Spec.ProjDomainIrreducible.{u, v} := by
  intro A _ _ σ _ _ 𝒜 _ f hf
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  let η : ProjectiveSpectrum 𝒜 :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot,
      fun h => x.not_irrelevant_le (h.trans bot_le)⟩
  have hη : η ≤ x := (ProjectiveSpectrum.as_ideal_le_as_ideal 𝒜 η x).mp bot_le
  have hxη : x ∈ closure ({η} : Set (ProjectiveSpectrum 𝒜)) :=
    (ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).mp hη
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hxη U hU hx
  have e : y = η := hy
  rw [e] at hyU
  refine ⟨η, hyU, ?_⟩
  change f ∉ (⊥ : HomogeneousIdeal 𝒜)
  intro h
  have h' : f ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h
  rw [HomogeneousIdeal.toIdeal_bot] at h'
  exact hf (Ideal.mem_bot.mp h')

section RadicalCover

variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- If the `f i` generate the irrelevant ideal up to radical, the `D_+(f i)` cover `Proj`. -/
theorem iSup_basicOpen_eq_top_of_le_radical {κ : Type*} (f : κ → A)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical) :
    ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤ := by
  classical
  refine top_le_iff.mp fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  by_contra! H
  simp only [Proj.mem_basicOpen, Decidable.not_not] at H
  refine x.not_irrelevant_le (hf.trans ?_)
  rw [x.isPrime.radical_le_iff, Ideal.span_le, Set.range_subset_iff]
  exact H

open TopologicalSpace.Opens in
/-- The affine open cover of `Proj` by the charts `Spec (A_{f i})_0`, for a family generating the
irrelevant ideal up to radical. -/
noncomputable def affineOpenCoverOfIrrelevantLERadical {κ : Type*} (f : κ → A) {m : κ → ℕ}
    (f_deg : ∀ i, f i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical) :
    (Proj 𝒜).AffineOpenCover where
  I₀ := κ
  X i := .of (Away 𝒜 (f i))
  f i := Proj.awayι 𝒜 (f i) (f_deg i) (hm i)
  idx x := (mem_iSup.mp ((iSup_basicOpen_eq_top_of_le_radical 𝒜 f hf).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι 𝒜 _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (mem_iSup.mp
      ((iSup_basicOpen_eq_top_of_le_radical 𝒜 f hf).ge (Set.mem_univ x))).choose_spec

end RadicalCover

/-- Target for `Spec.RouteCProjSmoothOfAwayRadicalCover`. -/
theorem routeCProjSmoothOfAwayRadicalCover : Spec.RouteCProjSmoothOfAwayRadicalCover.{u, w} := by
  intro k A _ _ _ 𝒜 _ κ f m f_deg hm hf h
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (affineOpenCoverOfIrrelevantLERadical 𝒜 f f_deg hm hf).openCover]
  intro j
  exact smooth_awayι_comp 𝒜 (m j) (f j) (hm j) (f_deg j) (h j)

/-- The ring-level content of L10: `(S_F)_0` is the localisation of `S_0` at `ρ`. -/
theorem isLocalization_away_of_unitLocus {S : Type u} [CommRing S] [IsDomain S] {τ : Type v}
    [SetLike τ S] [AddSubgroupClass τ S] (ℬ : ℕ → τ) [GradedRing ℬ] {d : ℕ} {g : S} (ρ : ℬ 0)
    {F : S} (hF : F ∈ ℬ d) (hg : g ∈ ℬ d) (hFg : F = g * ρ) (hF0 : F ≠ 0)
    (H : ∀ (n : ℕ), ∀ a ∈ ℬ (n * d), ∃ b ∈ ℬ 0, b * g ^ n = a * (ρ : S) ^ n) :
    IsLocalization.Away ρ (Away ℬ F) := by
  have hpow : ∀ n : ℕ, F ^ n ≠ 0 := fun n => pow_ne_zero n hF0
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    have hg1 : g ∈ ℬ (1 • d) := by rwa [one_smul]
    refine IsUnit.of_mul_eq_one (Away.mk ℬ hF 1 g hg1) ?_
    apply HomogeneousLocalization.val_injective
    rw [val_mul, val_one, Away.val_mk]
    change Localization.mk (ρ : S) 1 * _ = 1
    rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one]
    rw [hFg, mul_comm]
  · intro z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective ℬ hF z
    obtain ⟨b, hb, hba⟩ := H n a (by rwa [smul_eq_mul] at ha)
    refine ⟨(⟨b, hb⟩, ⟨ρ ^ (2 * n), 2 * n, rfl⟩), ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [val_mul, Away.val_mk]
    change _ * Localization.mk (((ρ ^ (2 * n) : ℬ 0) : S)) 1 = Localization.mk b 1
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one]
    rw [hFg]
    change a * (ρ : S) ^ (2 * n) = (g * (ρ : S)) ^ n * b
    rw [mul_pow, mul_comm (g ^ n * (ρ : S) ^ n) b, ← mul_assoc, hba]
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    have h := congrArg HomogeneousLocalization.val hxy
    change Localization.mk (x : S) 1 = Localization.mk (y : S) 1 at h
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
    obtain ⟨⟨_, N, rfl⟩, hc⟩ := h
    simp only [OneMemClass.coe_one, one_mul] at hc
    exact Subtype.ext (mul_left_cancel₀ (hpow N) hc)

/-- Target for `Spec.ProjIsoOverUnitLocus`. -/
theorem projIsoOverUnitLocus : Spec.ProjIsoOverUnitLocus.{u, v} := by
  intro S _ _ τ _ _ ℬ _ d hd g ρ F hF hg hFg hF0 H
  have hloc : IsLocalization.Away ρ (Away ℬ F) :=
    isLocalization_away_of_unitLocus ℬ ρ hF hg hFg hF0 H
  have e : Proj.awayι ℬ F hF hd ≫ Proj.toSpecZero ℬ =
      Spec.map (CommRingCat.ofHom (algebraMap (ℬ 0) (Away ℬ F))) :=
    Proj.awayι_toSpecZero ℬ F hF hd
  rw [e]
  refine ⟨IsOpenImmersion.of_isLocalization ρ, ?_⟩
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (Away ℬ F) ρ

/-- Target for `Spec.PuncturedSmoothAway`. -/
theorem puncturedSmoothAway : Spec.PuncturedSmoothAway.{u} := by
  intro k _ R _ _ 𝒜 _ hQ f hf
  obtain ⟨-, -, hsm⟩ := hQ
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ⊆
      Set.range (Spec.puncturedSpec 𝒜).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have hy : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) y ∈
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))).opensRange := ⟨y, rfl⟩
    rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) f] at hy
    intro hz
    exact hy (hz hf)
  have hfac := IsOpenImmersion.lift_fac (Spec.puncturedSpec 𝒜).ι _ hrange
  have : IsOpenImmersion (IsOpenImmersion.lift (Spec.puncturedSpec 𝒜).ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) hrange) := by
    exact IsOpenImmersion.of_comp _ (Spec.puncturedSpec 𝒜).ι
  have hs : Smooth (IsOpenImmersion.lift (Spec.puncturedSpec 𝒜).ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) hrange ≫
      (Spec.puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    inferInstance
  rw [reassoc_of% hfac, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  rw [← RingHom.smooth_algebraMap]
  convert hs using 1

end QHKernels.RouteC

end
