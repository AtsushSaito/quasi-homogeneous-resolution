module

/-
TopForms/General/Torsion.lean — item (1): the dimension hypothesis.
* `puncturedTopTorsionOfSmooth` — `Spec.PuncturedTopTorsionOfSmooth`: if `X ∖ {v} → Spec k` is
  smooth of relative dimension `D`, every element of `⋀^{D+1} Ω_{R/k}` is killed by a power of
  every `x ∈ R_+`;
* `generalKaehlerTopTorsion` — `Spec.GeneralKaehlerTopTorsion` (the same for a family of
  homogeneous elements of positive degrees).

Argument.  For `x ∈ R_+`, `Spec R[1/x] → X ∖ {v} → Spec k` is smooth of relative dimension `D`,
so `R[1/x]` is covered by `D(t)`, `t ∈ s`, `span s = ⊤`, with `R[1/x][1/t]` standard smooth of
relative dimension `D` over `k`; there `Ω` is free of rank `D` and `⋀^{D+1} Ω = 0`.  With
`kaehlerTopAwayEquiv` (`(⋀^d Ω_{A/k})[1/t] ≅ ⋀^d Ω_{A[1/t]/k}`) twice: the image of `y` in
`⋀^{D+1} Ω_{R[1/x]/k}` is killed by a power of every `t ∈ s`, hence is `0`, hence a power of `x`
kills `y`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.GeneralOmega
public import QHKernels.TopForms.ProjStart.StepAway
public import QHKernels.TopForms.General.Headline

@[expose] public section

namespace QHKernels.GeneralOmega

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u v

/-- `⋀^{D+1} Ω_{S/k} = 0` for `S` standard smooth of relative dimension `D` over `k`. -/
theorem subsingleton_top_of_standardSmooth (k : Type u) (S : Type v) [CommRing k] [CommRing S]
    [Algebra k S] (D : ℕ) [h : Algebra.IsStandardSmoothOfRelativeDimension D k S] :
    Subsingleton (⋀[S]^(D + 1) Ω[S⁄k]) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Module.subsingleton S _
  · have : Algebra.IsStandardSmooth k S := h.isStandardSmooth
    have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := k) (S := S) D
    rw [Module.Free.rank_eq_card_chooseBasisIndex] at hr
    have hfin : Finite (Module.Free.ChooseBasisIndex S Ω[S⁄k]) :=
      Cardinal.lt_aleph0_iff_finite.mp (hr ▸ Cardinal.natCast_lt_aleph0 (n := D))
    have hcard : Nat.card (Module.Free.ChooseBasisIndex S Ω[S⁄k]) = D := by
      rw [Nat.card, hr, Cardinal.toNat_natCast]
    let b := Module.Free.chooseBasis S Ω[S⁄k]
    exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq (D + 1) (by omega)

/-- `m / 1 = 0` in `M[1/x]` gives a power of `x` killing `m`. -/
theorem exists_pow_smul_eq_zero {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] (x : R) (m : M)
    (h : LocalizedModule.mk m (1 : Submonoid.powers x) = 0) : ∃ n : ℕ, x ^ n • m = 0 := by
  rw [← LocalizedModule.zero_mk (1 : Submonoid.powers x), LocalizedModule.mk_eq] at h
  obtain ⟨⟨_, n, rfl⟩, hu⟩ := h
  exact ⟨n, by simpa [Submonoid.smul_def] using hu⟩

/-- An element killed by powers of every member of a set generating the unit ideal is `0`. -/
theorem eq_zero_of_span_eq_top {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M]
    [Module A M] (s : Set A) (hs : Ideal.span s = ⊤) (z : M)
    (h : ∀ t ∈ s, ∃ n : ℕ, t ^ n • z = 0) : z = 0 := by
  let I : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A _ z)
  have hle : Ideal.span s ≤ I.radical := by
    rw [Ideal.span_le]
    intro t ht
    obtain ⟨n, hn⟩ := h t ht
    exact ⟨n, by simpa [I] using hn⟩
  rw [hs, top_le_iff, Ideal.radical_eq_top] at hle
  have h1 : (1 : A) ∈ I := hle ▸ Submodule.mem_top
  simpa [I] using h1

/-- For `x ∈ R_+`: `R[1/x]` is locally standard smooth of relative dimension `D` over `k`. -/
theorem locally_away {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ)
    (hsm : SmoothOfRelativeDimension D
      ((puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))))
    (x : R) (hx : x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension D)
      (algebraMap k (Localization.Away x)) := by
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x)))) ⊆
      Set.range (Spec.puncturedSpec 𝒜).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have hy : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x)))) y ∈
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x)))).opensRange :=
      ⟨y, rfl⟩
    rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) x] at hy
    intro hz
    exact hy (hz hx)
  have hfac := IsOpenImmersion.lift_fac (Spec.puncturedSpec 𝒜).ι _ hrange
  have : IsOpenImmersion (IsOpenImmersion.lift (Spec.puncturedSpec 𝒜).ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x)))) hrange) :=
    IsOpenImmersion.of_comp _ (Spec.puncturedSpec 𝒜).ι
  have hs : SmoothOfRelativeDimension (0 + D) (IsOpenImmersion.lift (Spec.puncturedSpec 𝒜).ι
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x)))) hrange ≫
      (Spec.puncturedSpec 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    inferInstance
  rw [Nat.zero_add, reassoc_of% hfac, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension D)] at hs
  convert hs using 1

/-- `Spec.PuncturedTopTorsionOfSmooth`. -/
theorem puncturedTopTorsionOfSmooth : PuncturedTopTorsionOfSmooth.{u} := by
  intro k _ R _ _ 𝒜 _ D hsm x hx y
  obtain ⟨s, hspan, hst⟩ := locally_away 𝒜 D hsm x hx
  obtain ⟨e₁, -⟩ := RationalOmega3.kaehlerTopAwayEquiv k R x (D + 1)
  have hz : e₁ (LocalizedModule.mk y 1) = 0 := by
    refine eq_zero_of_span_eq_top s hspan _ fun t ht => ?_
    have hP := hst t ht
    rw [← IsScalarTower.algebraMap_eq,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hP
    have := subsingleton_top_of_standardSmooth k (Localization.Away t) D
    obtain ⟨e₂, -⟩ := RationalOmega3.kaehlerTopAwayEquiv k (Localization.Away x) t (D + 1)
    refine exists_pow_smul_eq_zero t _ (e₂.injective ?_)
    rw [e₂.map_zero]
    exact Subsingleton.elim _ _
  have h0 : LocalizedModule.mk y (1 : Submonoid.powers x) = 0 :=
    e₁.injective (by rw [hz, e₁.map_zero])
  exact exists_pow_smul_eq_zero x y h0

/-- `Spec.GeneralKaehlerTopTorsion`. -/
theorem generalKaehlerTopTorsion : GeneralKaehlerTopTorsion.{u} := by
  intro k _ R _ _ 𝒜 _ D hsm J f deg hf hpos
  exact kaehlerTopTorsion_of_punctured (puncturedTopTorsionOfSmooth k R 𝒜 D hsm) f deg hf hpos

end QHKernels.GeneralOmega

end
