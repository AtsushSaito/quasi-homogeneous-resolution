module

/-
TopForms/ProjStart/ProjPiece.lean — `Spec.RayProjOmegaPieceIso` (Spec/RationalOmega3Proj.lean) and
`Spec.RayProjOmegaCechIff` (Spec/RationalOmega2.lean).

`pieceIso_of_chart`: given ring isomorphisms `ε σ : Γ(X, U σ) ≃ (A_{x_σ})_0` (σ non-empty)
compatible with `k` and with the restrictions, the maps
`e σ = Ψ σ ∘ κ σ` (`Ψ` of ProjAwayFamily.lean, `κ` of ProjSections.lean) are injective, have
the degree-`0` fractions as image and commute with the restrictions.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjFreeMain
public import QHKernels.TopForms.ProjStart.ProjSections
public import QHKernels.Spec.ProjCoh
public import QHKernels.TopForms.ProjStart.ProjChart
public import QHKernels.TopForms.ProjStart.ProjReduce

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees AlgebraicGeometry CategoryTheory Opposite

universe u

/-- The canonical `k`-algebra map `A_{x_σ} → A_{x_τ}` for `σ ⊆ τ`. -/
theorem exists_away_algHom (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
    {J : Type} (x : J → A) {σ τ : Finset J} (hστ : σ ⊆ τ) :
    ∃ g : Localization.Away (∏ i ∈ σ, x i) →ₐ[k] Localization.Away (∏ i ∈ τ, x i),
      ∀ a : A, g (algebraMap A _ a) = algebraMap A _ a := by
  classical
  have hunit : IsUnit (algebraMap A (Localization.Away (∏ i ∈ τ, x i)) (∏ i ∈ σ, x i)) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (∏ i ∈ τ, x i))
      (∏ i ∈ τ, x i)
    have hmul : algebraMap A (Localization.Away (∏ i ∈ τ, x i)) (∏ i ∈ τ \ σ, x i) *
        algebraMap A (Localization.Away (∏ i ∈ τ, x i)) (∏ i ∈ σ, x i) =
        algebraMap A (Localization.Away (∏ i ∈ τ, x i)) (∏ i ∈ τ, x i) := by
      rw [← map_mul, Finset.prod_sdiff hστ]
    rw [← hmul] at h
    exact isUnit_of_mul_isUnit_right h
  refine ⟨{ toRingHom := IsLocalization.Away.lift (∏ i ∈ σ, x i) hunit, commutes' := ?_ },
    fun a => IsLocalization.Away.lift_eq (∏ i ∈ σ, x i) hunit a⟩
  intro c
  change IsLocalization.Away.lift (∏ i ∈ σ, x i) hunit (algebraMap k _ c) = _
  rw [IsScalarTower.algebraMap_apply k A (Localization.Away (∏ i ∈ σ, x i)),
    IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply]

theorem locCechPiece_ray_eq {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
    {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (χ : ι) {J : Type} (x : J → A) (m : J → ℕ) (d : ℕ) (σ : Finset J) :
    locCechPiece x (⋀[A]^d Ω[A⁄k]) (fun n : ℤ => kaehlerTopPiece k 𝒜 d (n • χ))
        (fun j => (m j : ℤ)) 0 σ =
      AddSubgroup.closure {w : LocCechObj x (⋀[A]^d Ω[A⁄k]) σ |
        ∃ (N : ℕ) (y : ⋀[A]^d Ω[A⁄k]),
          y ∈ kaehlerTopPiece k 𝒜 d (N • ∑ i ∈ σ, m i • χ) ∧
          (∏ i ∈ σ, x i) ^ N • w =
            LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) (⋀[A]^d Ω[A⁄k]) y} := by
  have hdeg : ∀ N : ℕ, ((0 : ℤ) + N * ∑ i ∈ σ, (m i : ℤ)) • χ = N • ∑ i ∈ σ, m i • χ := by
    intro N
    rw [zero_add, mul_smul, Finset.sum_smul, natCast_zsmul]
    simp only [natCast_zsmul]
  unfold locCechPiece
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, hdeg]

/-- The assembly: from chart isomorphisms to the maps `e σ`. -/
theorem pieceIso_of_chart (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (n : ℕ) (b : Module.Basis (Fin n) ℤ ι) (J : Type) [LinearOrder J] (x : J → A) (ε : J → ι)
    (hx : ∀ j, x j ∈ 𝒜 (ε j))
    (hfree : ∀ j, ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → x j ∉ P →
      stabLattice 𝒜 P = ⊤)
    (D : ℕ) (htor : KaehlerTopTorsion k (D + n + 1) x)
    {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k)) (U : Finset J → X.Opens)
    (eps : ∀ σ : Finset J, σ.Nonempty →
      (Γ(X, U σ) ≃+* SetLike.GradeZero.subalgebra (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx σ))))
    (hk : ∀ (σ : Finset J) (hσ : σ.Nonempty) (c : k),
      eps σ hσ (((Omega.structureMap π).app (op (U σ))).hom c) = algebraMap k _ c)
    (hres : ∀ (σ τ : Finset J) (hσ : σ.Nonempty) (hτ : τ.Nonempty), σ ⊆ τ →
      ∀ (h : U τ ≤ U σ)
        (g : Localization.Away (∏ i ∈ σ, x i) →ₐ[k] Localization.Away (∏ i ∈ τ, x i)),
        (∀ a : A, g (algebraMap A _ a) = algebraMap A _ a) →
        ∀ s : Γ(X, U σ),
          ((eps τ hτ ((X.presheaf.map (homOfLE h).op).hom s) :
            SetLike.GradeZero.subalgebra (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx τ))) :
              Localization.Away (∏ i ∈ τ, x i)) =
          g ((eps σ hσ s : SetLike.GradeZero.subalgebra
            (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx σ))) : Localization.Away (∏ i ∈ σ, x i))) :
    ∃ e : ∀ σ : Finset J,
        ((Omega.presheafExteriorPower (R := X.presheaf) (Omega.kaehlerPresheaf π) D).presheaf.obj
          (op (U σ))) →+ LocCechObj x (⋀[A]^(D + n) Ω[A⁄k]) σ,
      (∀ σ : Finset J, σ.Nonempty → Function.Injective (e σ)) ∧
      (∀ σ : Finset J, σ.Nonempty → ∀ z : LocCechObj x (⋀[A]^(D + n) Ω[A⁄k]) σ,
        z ∈ AddSubgroup.closure {w : LocCechObj x (⋀[A]^(D + n) Ω[A⁄k]) σ |
          ∃ (N : ℕ) (y : ⋀[A]^(D + n) Ω[A⁄k]),
            y ∈ kaehlerTopPiece k 𝒜 (D + n) (N • ∑ i ∈ σ, ε i) ∧
            (∏ i ∈ σ, x i) ^ N • w =
              LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i))
                (⋀[A]^(D + n) Ω[A⁄k]) y} ↔ ∃ y, e σ y = z) ∧
      (∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ (h : U τ ≤ U σ)
        (y : (Omega.presheafExteriorPower (R := X.presheaf)
          (Omega.kaehlerPresheaf π) D).presheaf.obj (op (U σ))),
        e τ (((Omega.presheafExteriorPower (R := X.presheaf)
          (Omega.kaehlerPresheaf π) D).presheaf.map (homOfLE h).op).hom y) =
          locCechRes x (⋀[A]^(D + n) Ω[A⁄k]) σ τ (e σ y)) := by
  classical
  obtain ⟨Ψ, hΨinj, hΨrange, hΨres⟩ := awayFamily_assuming_freeTopForm freeTopForm
    freeTopFormNatural k A ι 𝒜 n b J x ε hx hfree D htor
  have hE : ∀ (σ : Finset J) (h : σ.Nonempty),
      (if h : σ.Nonempty then
        (Ψ σ).comp (sectionsKappa k π D (U σ) _ (eps σ h) (hk σ h)).toAddMonoidHom else 0) =
        (Ψ σ).comp (sectionsKappa k π D (U σ) _ (eps σ h) (hk σ h)).toAddMonoidHom :=
    fun σ h => dite_eq_left h
  refine ⟨fun σ => if h : σ.Nonempty then
      (Ψ σ).comp (sectionsKappa k π D (U σ) _ (eps σ h) (hk σ h)).toAddMonoidHom else 0,
    fun σ hσ => ?_, fun σ hσ z => ?_, fun σ τ hσ hστ h y => ?_⟩
  · beta_reduce
    rw [hE σ hσ]
    exact (hΨinj σ hσ).comp (sectionsKappa k π D (U σ) _ (eps σ hσ) (hk σ hσ)).injective
  · beta_reduce
    rw [hE σ hσ, hΨrange σ hσ z]
    constructor
    · rintro ⟨η, rfl⟩
      exact ⟨(sectionsKappa k π D (U σ) _ (eps σ hσ) (hk σ hσ)).symm η, by
        change Ψ σ (sectionsKappa k π D (U σ) _ (eps σ hσ) (hk σ hσ) _) = _
        rw [AddEquiv.apply_symm_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  · have hτ : τ.Nonempty := hσ.mono hστ
    beta_reduce
    rw [hE σ hσ, hE τ hτ]
    obtain ⟨g, hg⟩ := exists_away_algHom k x hστ
    obtain ⟨G, hG⟩ : ∃ G : SetLike.GradeZero.subalgebra
        (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx σ)) →ₐ[k]
        SetLike.GradeZero.subalgebra (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx τ)),
        ∀ z, ((G z : SetLike.GradeZero.subalgebra
          (awayPiece 𝒜 (prod_mem_deg k 𝒜 x ε hx τ))) : Localization.Away (∏ i ∈ τ, x i)) =
          g (z : Localization.Away (∏ i ∈ σ, x i)) :=
      ⟨(g.comp (Subalgebra.val _)).codRestrict _
        (fun z => away_map_mem k 𝒜 x ε hx hστ g hg 0 z z.2), fun _ => rfl⟩
    obtain ⟨ρ, hρ, -⟩ := exists_extKaehler_of_algHom k G D
    have h1 := sectionsKappa_res k π D h _ (eps σ hσ) (hk σ hσ) _ (eps τ hτ) (hk τ hτ) G
      (fun s => Subtype.ext ((hres σ τ hσ hτ hστ h g hg s).trans (hG _).symm)) ρ hρ y
    change Ψ τ (sectionsKappa k π D (U τ) _ (eps τ hτ) (hk τ hτ) _) =
      locCechRes x _ σ τ (Ψ σ (sectionsKappa k π D (U σ) _ (eps σ hσ) (hk σ hσ) y))
    rw [h1]
    refine addHom_ext_smul_ιMulti_D k D ((Ψ τ).comp ρ)
      ((locCechRes x (⋀[A]^(D + n) Ω[A⁄k]) σ τ).toAddMonoidHom.comp (Ψ σ)) (fun γ cc => ?_) _
    change Ψ τ (ρ _) = locCechRes x _ σ τ (Ψ σ _)
    rw [hρ]
    exact hΨres σ τ hσ hστ g hg γ cc (G γ) (fun j => G (cc j)) (hG γ) (fun j => hG (cc j))

theorem rayProjMap_comp_eq (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (A : Type u) [CommRing A] [Algebra k A] (θ : R →ₐ[k] A)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A) (ψ : R →+* ℬ 0) (hinj : Function.Injective φ)
    (hψ : ∀ ρ, φ (ψ ρ : S) = θ ρ) :
    rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0))) := by
  have h : ψ.comp (algebraMap k R) = algebraMap k (ℬ 0) := by
    ext c
    apply hinj
    change φ (ψ (algebraMap k R c) : S) = φ (algebraMap k S c)
    rw [hψ, AlgHom.commutes, AlgHom.commutes]
  rw [rayProjMap, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- `Spec.RayProjOmegaPieceIso` (Spec/RationalOmega3Proj.lean). -/
theorem rayProjOmegaPieceIso : RayProjOmegaPieceIso.{u} := by
  intro k _ R _ _ Ρ t ht hfree _ _ S _ _ ℬ _ φ ψ hray hψ J _ _ F m hF hm D d hd htor
  subst hd
  have hx : ∀ j, φ (F j) ∈ t.𝒜 (m j • t.χ) := fun j => (hray.2 (m j) _).mp ⟨F j, hF j, rfl⟩
  obtain ⟨eps, hk, hres⟩ := rayChartSections k t.A t.ι t.𝒜 t.χ S ℬ φ hray J F m hF hm hx
  have hπ := rayProjMap_comp_eq k R t.A t.θ S ℬ φ ψ hray.1 hψ
  rw [← hπ] at hk
  have key := pieceIso_of_chart k t.A t.ι t.𝒜 (Module.finrank ℤ t.ι)
    (Module.finBasis ℤ t.ι) J (fun j => φ (F j)) (fun j => m j • t.χ) hx
    (fun j P hP hPh hfP => stage_free_away t ht hfree (hm j) (hx j) P hP hPh hfP) D htor
    (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (fun σ => Proj.basicOpen ℬ (∏ i ∈ σ, F i)) eps hk hres
  beta_reduce at key ⊢
  obtain ⟨e, he1, he2, he3⟩ := key
  refine ⟨e, ?_, ?_, ?_⟩
  · exact he1
  · intro σ hσ z
    rw [locCechPiece_ray_eq]
    exact he2 σ hσ z
  · intro σ τ hσ hστ h y
    have h3 := he3 σ τ hσ hστ h y
    rw [h3]

/-- `Spec.RayProjOmegaCechIff` (Spec/RationalOmega2.lean), exactly as stated there. -/
theorem rayProjOmegaCechIff : RayProjOmegaCechIff.{u} :=
  rayProjOmegaCechIff_assuming_pieceIso rayProjOmegaPieceIso

end QHKernels.RationalOmega3

end
