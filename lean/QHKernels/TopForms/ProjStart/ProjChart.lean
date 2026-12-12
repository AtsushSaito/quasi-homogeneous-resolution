module

/-
TopForms/ProjStart/ProjChart.lean — ring level of the charts of `Proj` of a ray subring.
For a graded `k`-algebra `(A, 𝒜)`, a ray subring `(S, ℬ)` (`Spec.IsRaySubring 𝒜 χ ℬ φ`) and
homogeneous `F j ∈ ℬ (m j)`, `m j > 0`: for every non-empty `σ`, the ring of sections of the
structure sheaf of `Proj ℬ` over `D₊(∏_{i ∈ σ} F i)` is isomorphic to the degree-`0` part of
`A[1/∏_{i ∈ σ} φ (F i)]` (grading `RouteC.awayPiece`), compatibly with the maps from `k`
(`Omega.structureMap`) and with the restriction maps (`rayChartSections`).

* `rayAwayEquiv`: the algebra side, `(S_F)_0 ≃+* (A_x)_0` for `φ F = x`;
* `toSpecZero_appTop_basicOpen`: `Proj.toSpecZero` on sections over `D₊(f)` is
  `fromZeroRingHom` followed by `Proj.awayToSection`;
* `rayChartSections`: the statement above (`Proj.basicOpenIsoAway`, `Proj.awayMap_awayToSection`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/

public import QHKernels.TopForms.ProjStart.ProjAwayFamily
public import QHKernels.Foundations.Differentials.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public section

namespace QHKernels.RationalOmega3

open AlgebraicGeometry CategoryTheory HomogeneousLocalization QHKernels.Spec QHKernels.RouteC

universe u v

/-- Algebra side of the chart. -/
theorem rayAwayEquiv (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (χ : ι)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A) (hφ : Spec.IsRaySubring 𝒜 χ ℬ (φ : S →+* A))
    {d : ℕ} {F : S} (hF : F ∈ ℬ d) {δ : ι} {x : A} (hx : x ∈ 𝒜 δ) (hFx : φ F = x)
    (hδ : δ = d • χ) :
    ∃ e : Away ℬ F ≃+* SetLike.GradeZero.subalgebra (awayPiece 𝒜 hx),
      ∀ (n : ℕ) (s : S) (hs : s ∈ ℬ (n • d)),
        ((e (Away.mk ℬ hF n s hs) : SetLike.GradeZero.subalgebra (awayPiece 𝒜 hx)) :
            Localization.Away x) * algebraMap A (Localization.Away x) x ^ n =
          algebraMap A (Localization.Away x) (φ s) := by
  subst hFx
  subst hδ
  have hinj : Function.Injective (Localization.awayMap (φ : S →+* A) F) :=
    IsLocalization.map_injective_of_injective _ _ _ hφ.1
  let θ : Away ℬ F →+* Localization.Away (φ F) :=
    (Localization.awayMap (φ : S →+* A) F).comp (algebraMap (Away ℬ F) (Localization.Away F))
  have hθ : ∀ (n : ℕ) (s : S) (hs : s ∈ ℬ (n • d)),
      θ (Away.mk ℬ hF n s hs) * algebraMap A (Localization.Away (φ F)) (φ F) ^ n =
        algebraMap A (Localization.Away (φ F)) (φ s) := by
    intro n s hs
    change Localization.awayMap (φ : S →+* A) F (Away.mk ℬ hF n s hs).val * _ = _
    have h : (Away.mk ℬ hF n s hs).val * algebraMap S (Localization.Away F) F ^ n =
        algebraMap S (Localization.Away F) s := by
      rw [Away.val_mk, ← map_pow, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec _ _ _
    have h2 := congrArg (Localization.awayMap (φ : S →+* A) F) h
    rw [map_mul, map_pow, awayMap_algebraMap, awayMap_algebraMap] at h2
    exact h2
  have hu : IsUnit (algebraMap A (Localization.Away (φ F)) (φ F)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hmem : ∀ t, θ t ∈ SetLike.GradeZero.subalgebra (awayPiece 𝒜 hx) := by
    intro t
    obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective ℬ hF t
    refine ⟨n, φ s, ?_, hθ n s hs⟩
    rw [zero_add, ← mul_smul, ← smul_eq_mul]
    exact (hφ.2 _ _).mp ⟨s, hs, rfl⟩
  refine ⟨RingEquiv.ofBijective (θ.codRestrict _ hmem) ⟨?_, ?_⟩, hθ⟩
  · intro a b hab
    have h := congrArg Subtype.val hab
    exact HomogeneousLocalization.val_injective _ (hinj h)
  · rintro ⟨y, n, a, ha, hya⟩
    have ha' : a ∈ 𝒜 ((n • d) • χ) := by
      rw [zero_add] at ha
      rw [smul_eq_mul, mul_smul]
      exact ha
    obtain ⟨s, hs, rfl⟩ := (hφ.2 _ _).mpr ha'
    refine ⟨Away.mk ℬ hF n s hs, Subtype.ext ?_⟩
    change θ (Away.mk ℬ hF n s hs) = y
    exact (hu.pow n).mul_left_injective ((hθ n s hs).trans hya.symm)

section Scheme

variable {S : Type u} [CommRing S] {σ' : Type*} [SetLike σ' S] [AddSubgroupClass σ' S]
  (ℬ : ℕ → σ') [GradedRing ℬ]

/-- `Proj.toSpecZero` on sections over `D₊(f)`. -/
theorem toSpecZero_appTop_basicOpen {d : ℕ} {f : S} (hf : f ∈ ℬ d) (hd : 0 < d) :
    (Scheme.ΓSpecIso (CommRingCat.of (ℬ 0))).inv ≫ (Proj.toSpecZero ℬ).appTop ≫
        (Proj ℬ).presheaf.map (homOfLE (le_top : Proj.basicOpen ℬ f ≤ ⊤)).op =
      CommRingCat.ofHom (fromZeroRingHom ℬ (Submonoid.powers f)) ≫ Proj.awayToSection ℬ f := by
  have h1 := congrArg Scheme.Hom.appTop (Proj.awayι_toSpecZero ℬ f hf hd)
  rw [Scheme.Hom.comp_appTop, Proj.awayι, Scheme.Hom.comp_appTop] at h1
  have hb : (Proj.basicOpenIsoSpec ℬ f hf hd).hom.appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection ℬ f ≫ (Proj.basicOpen ℬ f).topIso.inv := by
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top ℬ f
  have h2 : (Proj.basicOpenIsoSpec ℬ f hf hd).inv.appTop ≫
      (Proj.basicOpenIsoSpec ℬ f hf hd).hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  have h3 := congrArg (fun q => q ≫ (Proj.basicOpenIsoSpec ℬ f hf hd).hom.appTop ≫
    (Proj.basicOpen ℬ f).topIso.hom) h1
  simp only [Category.assoc] at h3
  rw [reassoc_of% h2, hb] at h3
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h3
  have h4 : (Proj.basicOpen ℬ f).ι.appTop ≫ (Proj.basicOpen ℬ f).topIso.hom =
      (Proj ℬ).presheaf.map (homOfLE (le_top : Proj.basicOpen ℬ f ≤ ⊤)).op := by
    change (Proj ℬ).presheaf.map
        (homOfLE (le_top : (Proj.basicOpen ℬ f).ι ''ᵁ ⊤ ≤ ⊤)).op ≫
      (Proj ℬ).presheaf.map (eqToHom (Proj.basicOpen ℬ f).ι_image_top.symm).op = _
    rw [← Functor.map_comp]
    rfl
  rw [h4] at h3
  rw [h3, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]

end Scheme

/-- Sections of `Proj` of a ray subring on `D₊(F_σ)`. -/
theorem rayChartSections (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (χ : ι)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A) (hφ : Spec.IsRaySubring 𝒜 χ ℬ (φ : S →+* A))
    (J : Type) (F : J → S) (m : J → ℕ) (hF : ∀ j, F j ∈ ℬ (m j)) (hm : ∀ j, 0 < m j)
    (hx : ∀ j, φ (F j) ∈ 𝒜 (m j • χ)) :
    ∃ ε : ∀ σ : Finset J, σ.Nonempty →
        (Γ(Proj ℬ, Proj.basicOpen ℬ (∏ i ∈ σ, F i)) ≃+*
          SetLike.GradeZero.subalgebra (RouteC.awayPiece 𝒜
            (prod_mem_deg k 𝒜 (fun j => φ (F j)) (fun j => m j • χ) hx σ))),
      (∀ (σ : Finset J) (hσ : σ.Nonempty) (c : k),
        ε σ hσ (((Omega.structureMap (Proj.toSpecZero ℬ ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0))))).app
          (Opposite.op (Proj.basicOpen ℬ (∏ i ∈ σ, F i)))).hom c) = algebraMap k _ c) ∧
      (∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty), σ ⊆ τ →
        ∀ (h : Proj.basicOpen ℬ (∏ i ∈ τ, F i) ≤ Proj.basicOpen ℬ (∏ i ∈ σ, F i))
          (g : Localization.Away (∏ i ∈ σ, φ (F i)) →ₐ[k] Localization.Away (∏ i ∈ τ, φ (F i))),
          (∀ a : A, g (algebraMap A _ a) = algebraMap A _ a) →
          ∀ s : Γ(Proj ℬ, Proj.basicOpen ℬ (∏ i ∈ σ, F i)),
            ((ε τ hτ (((Proj ℬ).presheaf.map (homOfLE h).op).hom s) :
              SetLike.GradeZero.subalgebra _) : Localization.Away (∏ i ∈ τ, φ (F i))) =
            g ((ε σ hσ s : SetLike.GradeZero.subalgebra _) :
              Localization.Away (∏ i ∈ σ, φ (F i)))) := by
  classical
  have hdeg : ∀ σ : Finset J, ∏ i ∈ σ, F i ∈ ℬ (∑ i ∈ σ, m i) := fun σ =>
    SetLike.prod_mem_graded ℬ m F fun i _ => hF i
  have hpos : ∀ σ : Finset J, σ.Nonempty → 0 < ∑ i ∈ σ, m i := fun σ hσ =>
    Finset.sum_pos (fun i _ => hm i) hσ
  have H : ∀ σ : Finset J, ∃ e : Away ℬ (∏ i ∈ σ, F i) ≃+*
      SetLike.GradeZero.subalgebra (awayPiece 𝒜
        (prod_mem_deg k 𝒜 (fun j => φ (F j)) (fun j => m j • χ) hx σ)),
      ∀ (n : ℕ) (s : S) (hs : s ∈ ℬ (n • ∑ i ∈ σ, m i)),
        ((e (Away.mk ℬ (hdeg σ) n s hs) : SetLike.GradeZero.subalgebra _) :
            Localization.Away (∏ i ∈ σ, φ (F i))) *
            algebraMap A (Localization.Away (∏ i ∈ σ, φ (F i))) (∏ i ∈ σ, φ (F i)) ^ n =
          algebraMap A (Localization.Away (∏ i ∈ σ, φ (F i))) (φ s) := fun σ =>
    rayAwayEquiv k A ι 𝒜 χ S ℬ φ hφ (hdeg σ)
      (prod_mem_deg k 𝒜 (fun j => φ (F j)) (fun j => m j • χ) hx σ) (map_prod φ F σ)
      (Finset.sum_smul).symm
  choose e he using H
  refine ⟨fun σ hσ => ((Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ)
    (hpos σ hσ)).commRingCatIsoToRingEquiv).symm.trans (e σ), ?_, ?_⟩
  · intro σ hσ c
    have h1 : ((Omega.structureMap (Proj.toSpecZero ℬ ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0))))).app
        (Opposite.op (Proj.basicOpen ℬ (∏ i ∈ σ, F i)))).hom c =
        (Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom
          (fromZeroRingHom ℬ (Submonoid.powers (∏ i ∈ σ, F i)) (algebraMap k (ℬ 0) c)) := by
      have h0 := toSpecZero_appTop_basicOpen ℬ (hdeg σ) (hpos σ hσ)
      have h2 : (Omega.structureMap (Proj.toSpecZero ℬ ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0))))).app
          (Opposite.op (Proj.basicOpen ℬ (∏ i ∈ σ, F i))) =
          CommRingCat.ofHom (algebraMap k (ℬ 0)) ≫
            CommRingCat.ofHom (fromZeroRingHom ℬ (Submonoid.powers (∏ i ∈ σ, F i))) ≫
              Proj.awayToSection ℬ (∏ i ∈ σ, F i) := by
        rw [← h0, Scheme.ΓSpecIso_inv_naturality_assoc]
        change _ ≫ (Proj.toSpecZero ℬ ≫ Spec.map _).appTop ≫ _ = _
        rw [Scheme.Hom.comp_appTop, Category.assoc]
      rw [h2]
      rfl
    rw [h1]
    change e σ ((Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ) (hpos σ hσ)).inv.hom
      ((Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom _)) = _
    have h3 : ∀ t, (Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ) (hpos σ hσ)).inv.hom
        ((Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom t) = t := fun t =>
      (Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ) (hpos σ hσ)).hom_inv_id_apply t
    rw [h3]
    have h4 : fromZeroRingHom ℬ (Submonoid.powers (∏ i ∈ σ, F i)) (algebraMap k (ℬ 0) c) =
        Away.mk ℬ (hdeg σ) 0 (algebraMap k S c) (by
          rw [zero_smul]; exact (algebraMap k (ℬ 0) c).2) := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk]
      change Localization.mk _ 1 = _
      exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
    rw [h4]
    apply Subtype.ext
    have h5 := he σ 0 (algebraMap k S c) (by rw [zero_smul]; exact (algebraMap k (ℬ 0) c).2)
    rw [pow_zero, mul_one, AlgHom.commutes] at h5
    rw [h5]
    exact (IsScalarTower.algebraMap_apply k A _ c).symm
  · intro σ τ hσ hτ hστ h g hg s
    obtain ⟨t, rfl⟩ : ∃ t, (Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom t = s :=
      ⟨_, (Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ) (hpos σ hσ)).inv_hom_id_apply s⟩
    have hprod : ∏ i ∈ τ, F i = (∏ i ∈ σ, F i) * ∏ i ∈ τ \ σ, F i :=
      (Finset.prod_sdiff hστ).symm.trans (mul_comm _ _)
    have key := congrArg (fun q => q.hom t) (Proj.awayMap_awayToSection ℬ
      (SetLike.prod_mem_graded ℬ m F fun i (_ : i ∈ τ \ σ) => hF i) hprod)
    have key' : ((Proj ℬ).presheaf.map (homOfLE h).op).hom
        ((Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom t) =
        (Proj.awayToSection ℬ (∏ i ∈ τ, F i)).hom (awayMap ℬ
          (SetLike.prod_mem_graded ℬ m F fun i (_ : i ∈ τ \ σ) => hF i) hprod t) := key.symm
    rw [key']
    change ((e τ ((Proj.basicOpenIsoAway ℬ (∏ i ∈ τ, F i) (hdeg τ) (hpos τ hτ)).inv.hom
      ((Proj.awayToSection ℬ (∏ i ∈ τ, F i)).hom _)) : SetLike.GradeZero.subalgebra _) :
        Localization.Away (∏ i ∈ τ, φ (F i))) =
      g ((e σ ((Proj.basicOpenIsoAway ℬ (∏ i ∈ σ, F i) (hdeg σ) (hpos σ hσ)).inv.hom
        ((Proj.awayToSection ℬ (∏ i ∈ σ, F i)).hom t)) : SetLike.GradeZero.subalgebra _) :
          Localization.Away (∏ i ∈ σ, φ (F i)))
    have h3 : ∀ (υ : Finset J) (hυ : υ.Nonempty) (t),
        (Proj.basicOpenIsoAway ℬ (∏ i ∈ υ, F i) (hdeg υ) (hpos υ hυ)).inv.hom
          ((Proj.awayToSection ℬ (∏ i ∈ υ, F i)).hom t) = t := fun υ hυ t =>
      (Proj.basicOpenIsoAway ℬ (∏ i ∈ υ, F i) (hdeg υ) (hpos υ hυ)).hom_inv_id_apply t
    rw [h3 τ hτ, h3 σ hσ]
    obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective ℬ (hdeg σ) t
    have hsum : ∑ i ∈ σ, m i + ∑ i ∈ τ \ σ, m i = ∑ i ∈ τ, m i := by
      rw [add_comm]
      exact Finset.sum_sdiff hστ
    have hmem : s * (∏ i ∈ τ \ σ, F i) ^ n ∈ ℬ (n • ∑ i ∈ τ, m i) := by
      rw [← hsum, smul_add]
      exact SetLike.mul_mem_graded hs (SetLike.pow_mem_graded n
        (SetLike.prod_mem_graded ℬ m F fun i (_ : i ∈ τ \ σ) => hF i))
    have heq : ∀ (d' : ℕ) (hf' : ∏ i ∈ τ, F i ∈ ℬ d')
        (ha' : s * (∏ i ∈ τ \ σ, F i) ^ n ∈ ℬ (n • d')),
        Away.mk ℬ hf' n (s * (∏ i ∈ τ \ σ, F i) ^ n) ha' =
          Away.mk ℬ (hdeg τ) n (s * (∏ i ∈ τ \ σ, F i) ^ n) hmem := fun _ _ _ =>
      HomogeneousLocalization.val_injective _ (by rw [Away.val_mk, Away.val_mk])
    rw [awayMap_mk ℬ _ hprod n (hdeg σ) s hs, heq]
    have hu : IsUnit (algebraMap A (Localization.Away (∏ i ∈ τ, φ (F i))) (∏ i ∈ τ, φ (F i))) :=
      IsLocalization.Away.algebraMap_isUnit _
    refine (hu.pow n).mul_left_injective ?_
    change _ * _ = _ * _
    have hτe := he τ n (s * (∏ i ∈ τ \ σ, F i) ^ n) hmem
    have hσe := congrArg g (he σ n s hs)
    rw [map_mul, map_pow, hg, hg] at hσe
    have hprod' : ∏ i ∈ τ, φ (F i) = (∏ i ∈ σ, φ (F i)) * φ (∏ i ∈ τ \ σ, F i) := by
      rw [map_prod]
      exact (Finset.prod_sdiff hστ).symm.trans (mul_comm _ _)
    rw [hτe, map_mul, map_pow, map_mul, map_pow]
    have hfτ : algebraMap A (Localization.Away (∏ i ∈ τ, φ (F i))) (∏ i ∈ τ, φ (F i)) =
        algebraMap A (Localization.Away (∏ i ∈ τ, φ (F i))) (∏ i ∈ σ, φ (F i)) *
          algebraMap A (Localization.Away (∏ i ∈ τ, φ (F i))) (φ (∏ i ∈ τ \ σ, F i)) := by
      rw [← map_mul, ← hprod']
    rw [hfτ, mul_pow, ← mul_assoc, hσe]

end QHKernels.RationalOmega3
