module

/-
Resolution/M5Proj.lean — proofs for task T057 (milestones M5 and M6 of lean/PLAN-scheme-M.md), part 5:
`Spec.ProjIsoOverUnitLocusRestrict` (the structure morphism of `Proj` is an isomorphism over a
unit locus), and two lemmas on smoothness of localisations used at the end.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `isIso_morphismRestrict_of_isOpenImmersion`: if `j : Z → X` is an open immersion onto `f⁻¹(U)`
  and `j ≫ f` is an open immersion onto `U`, then `f ∣_ U` is an isomorphism.
* `toSpecZero_preimage_basicOpen_le`: under the hypotheses of L10, the preimage of `D(ρ)` in
  `Proj` is contained in `D_+(F)` (checked on the charts `D_+(a)`:
  `(b/1) · (F^e/a^d) = ρ^{2e}/1` in `(S_a)_0`, where `b g^e = a^d ρ^e`).
* `smooth_away_of_forall_prime`: `A_f` is smooth if every prime not containing `f` has a basic
  open neighbourhood `D(h)` with `A_h` smooth.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.M2Proj
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u v

section Restrict

/-- If `j` is an open immersion onto `f⁻¹(U)` and `j ≫ f` an open immersion onto `U`, then `f`
restricts to an isomorphism over `U`. -/
theorem isIso_morphismRestrict_of_isOpenImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (j : Z ⟶ X) [IsOpenImmersion j] (hjf : IsOpenImmersion (j ≫ f))
    (h1 : j.opensRange = f ⁻¹ᵁ U) (h2 : (j ≫ f).opensRange = U) : IsIso (f ∣_ U) := by
  have e : (f ⁻¹ᵁ U).ι = (X.isoOfEq h1.symm).hom ≫ j.isoOpensRange.inv ≫ j := by
    rw [Scheme.Hom.isoOpensRange_inv_comp, Scheme.isoOfEq_hom_ι]
  have hoi : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [e, Category.assoc, Category.assoc]
    infer_instance
  have hoi' : IsOpenImmersion (f ∣_ U ≫ U.ι) := by
    rw [morphismRestrict_ι]
    exact hoi
  have hoi'' : IsOpenImmersion (f ∣_ U) := IsOpenImmersion.of_comp _ U.ι
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hy' : y ∈ (j ≫ f).opensRange := h2 ▸ hy
  obtain ⟨z, hz⟩ := hy'
  have hjz : j z ∈ f ⁻¹ᵁ U := by
    change f (j z) ∈ U
    have : f (j z) = y := by rw [← hz]; rfl
    rw [this]
    exact hy
  exact ⟨⟨j z, hjz⟩, Subtype.ext ((morphismRestrict_base_coe f U ⟨j z, hjz⟩).trans hz)⟩

end Restrict

section Proj

variable {S : Type u} [CommRing S] {τ : Type v} [SetLike τ S] [AddSubgroupClass τ S]
  (ℬ : ℕ → τ) [GradedRing ℬ]

/-- Under the hypotheses of L10 the preimage of `D(ρ)` in `Proj ℬ` lies in `D_+(F)`. -/
theorem toSpecZero_preimage_basicOpen_le {d : ℕ} (hd : 0 < d) {g : S} (ρ : ℬ 0) {F : S}
    (hF : F ∈ ℬ d) (hFg : F = g * ρ)
    (H : ∀ (n : ℕ), ∀ a ∈ ℬ (n * d), ∃ b ∈ ℬ 0, b * g ^ n = a * (ρ : S) ^ n) :
    Proj.toSpecZero ℬ ⁻¹ᵁ (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of (ℬ 0))).Opens) ≤
      Proj.basicOpen ℬ F := by
  intro x hx
  obtain ⟨i, y, rfl⟩ := (Proj.affineOpenCover ℬ).openCover.exists_eq x
  -- the chart `D_+(a)`, `a ∈ ℬ e`, `e > 0`
  have he : 0 < (i.1 : ℕ) := i.1.2
  have ha : (i.2 : S) ∈ ℬ (i.1 : ℕ) := i.2.2
  change y ∈ Proj.awayι ℬ (i.2 : S) ha he ⁻¹ᵁ Proj.basicOpen ℬ F
  rw [Proj.awayι_preimage_basicOpen ℬ ha he hF hd]
  have hy : y ∈ (Proj.awayι ℬ (i.2 : S) ha he ≫ Proj.toSpecZero ℬ) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of (ℬ 0))).Opens) := hx
  rw [Proj.awayι_toSpecZero] at hy
  have hy' : fromZeroRingHom ℬ (Submonoid.powers (i.2 : S)) ρ ∉ y.asIdeal := hy
  obtain ⟨b, hb, hbg⟩ := H (i.1 : ℕ) ((i.2 : S) ^ d) (by
    have := SetLike.pow_mem_graded d ha
    rwa [smul_eq_mul, mul_comm] at this)
  have key : fromZeroRingHom ℬ (Submonoid.powers (i.2 : S)) ⟨b, hb⟩ *
      Away.isLocalizationElem ha hF =
      fromZeroRingHom ℬ (Submonoid.powers (i.2 : S)) ρ ^ (2 * (i.1 : ℕ)) := by
    apply HomogeneousLocalization.val_injective
    rw [val_mul, val_pow, Away.val_mk]
    change Localization.mk b 1 * _ = (Localization.mk (ρ : S) 1) ^ (2 * (i.1 : ℕ))
    rw [Localization.mk_mul, Localization.mk_pow, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, one_pow]
    rw [hFg, mul_pow, ← mul_assoc, hbg]
    ring
  intro hmem
  have h2 : fromZeroRingHom ℬ (Submonoid.powers (i.2 : S)) ρ ^ (2 * (i.1 : ℕ)) ∈ y.asIdeal := by
    rw [← key]
    exact Ideal.mul_mem_left _ _ hmem
  exact hy' (y.isPrime.mem_of_pow_mem _ h2)

/-- Target for `Spec.ProjIsoOverUnitLocusRestrict`. -/
theorem projIsoOverUnitLocusRestrict : Spec.ProjIsoOverUnitLocusRestrict.{u, v} := by
  intro S _ _ τ _ _ ℬ _ d hd g ρ F hF hg hFg hF0 H
  obtain ⟨hOI, hrange⟩ := projIsoOverUnitLocus S τ ℬ d hd g ρ F hF hg hFg hF0 H
  refine isIso_morphismRestrict_of_isOpenImmersion (Proj.toSpecZero ℬ) _
    (Proj.awayι ℬ F hF hd) hOI ?_ hrange
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : (Proj.awayι ℬ F hF hd ≫ Proj.toSpecZero ℬ) z ∈
        (Proj.awayι ℬ F hF hd ≫ Proj.toSpecZero ℬ).opensRange := ⟨z, rfl⟩
    rw [hrange] at hz
    exact hz
  · rw [Proj.opensRange_awayι]
    exact toSpecZero_preimage_basicOpen_le ℬ hd ρ hF hFg H

end Proj

section Smooth

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- `(A_f)_h` is smooth if `A_h` is. -/
theorem smooth_away_algebraMap (f h : A) (hsm : Algebra.Smooth k (Localization.Away h)) :
    Algebra.Smooth k (Localization.Away (algebraMap A (Localization.Away f) h)) := by
  have h1 : Algebra.Smooth (Localization.Away h)
      (Localization.Away (algebraMap A (Localization.Away h) f)) :=
    Algebra.Smooth.of_isLocalization_Away (algebraMap A (Localization.Away h) f)
  have h2 : Algebra.Smooth k (Localization.Away (algebraMap A (Localization.Away h) f)) :=
    Algebra.Smooth.comp k (Localization.Away h) _
  have i1 : IsLocalization.Away (h * f)
      (Localization.Away (algebraMap A (Localization.Away f) h)) := inferInstance
  have i2 : IsLocalization.Away (h * f)
      (Localization.Away (algebraMap A (Localization.Away h) f)) := inferInstance
  exact Algebra.Smooth.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (h * f))
    (Localization.Away (algebraMap A (Localization.Away h) f))
    (Localization.Away (algebraMap A (Localization.Away f) h))).restrictScalars k)

/-- A `k`-algebra is smooth if every prime has a basic open neighbourhood `D(h)` with `A_h`
smooth. -/
theorem smooth_of_forall_prime
    (H : ∀ q : Ideal A, q.IsPrime → ∃ h : A, h ∉ q ∧ Algebra.Smooth k (Localization.Away h)) :
    Algebra.Smooth k A := by
  let s : Set A := {g | Algebra.Smooth k (Localization.Away g)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨h, hhm, hh⟩ := H m hm.isPrime
    exact hhm (hsm (Ideal.subset_span hh))
  have H' := RingHom.Smooth.ofLocalizationSpanTarget (algebraMap k A) s hs
    (fun g => by
      rw [← IsScalarTower.algebraMap_eq k A (Localization.Away g.1)]
      exact RingHom.smooth_algebraMap.mpr g.2)
  exact RingHom.smooth_algebraMap.mp H'

/-- `A_f` is smooth if every prime not containing `f` has a basic open neighbourhood `D(h)` with
`A_h` smooth. -/
theorem smooth_away_of_forall_prime (f : A)
    (H : ∀ q : Ideal A, q.IsPrime → f ∉ q →
      ∃ h : A, h ∉ q ∧ Algebra.Smooth k (Localization.Away h)) :
    Algebra.Smooth k (Localization.Away f) := by
  refine smooth_of_forall_prime fun q' hq' => ?_
  have hf : f ∉ q'.comap (algebraMap A (Localization.Away f)) := by
    intro hf
    exact hq'.ne_top (Ideal.eq_top_of_isUnit_mem _ hf
      (IsLocalization.map_units (Localization.Away f) ⟨f, Submonoid.mem_powers f⟩))
  obtain ⟨h, hh, hsm⟩ := H _ (hq'.comap _) hf
  exact ⟨algebraMap A (Localization.Away f) h, hh, smooth_away_algebraMap f h hsm⟩

end Smooth

end QHKernels.RouteC

end
