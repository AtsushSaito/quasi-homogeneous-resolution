module

/-
TopForms/Chain/Transfer.lean — `Spec.LocCechExactOfLinearEquiv`: exactness of the augmented Čech
complex, at every position, is transported along a linear isomorphism matching the pieces.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import QHKernels.TopForms.Hypersurface.Twist

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega

universe u v w

section

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N)

/-- The map `M[1/x_σ] → N[1/x_σ]` induced by `f`. -/
noncomputable def locMapGen (σ : Finset J) : LocCechObj x M σ →ₗ[R] LocCechObj x N σ :=
  IsLocalizedModule.map (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) N) f

omit [LinearOrder J] in
theorem locMapGen_mk (σ : Finset J) (m : M) :
    locMapGen x f σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) N (f m) :=
  IsLocalizedModule.map_apply _ _ _ f m

theorem locMapGen_res {σ τ : Finset J} (h : σ ⊆ τ) (z : LocCechObj x M σ) :
    locMapGen x f τ (locCechRes x M σ τ z) = locCechRes x N σ τ (locMapGen x f σ z) := by
  have key : (locMapGen x f τ).comp (locCechRes x M σ τ) =
      (locCechRes x N σ τ).comp (locMapGen x f σ) := by
    refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
      (isUnit_of_subset x N h) ?_
    ext m
    simp only [LinearMap.comp_apply]
    rw [locCechRes_mk x M h, locMapGen_mk, locMapGen_mk, locCechRes_mk x N h]
  exact LinearMap.congr_fun key z

omit [LinearOrder J] in
theorem locMapGen_comp {P : Type*} [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) (σ : Finset J)
    (z : LocCechObj x M σ) :
    locMapGen x g σ (locMapGen x f σ z) = locMapGen x (g.comp f) σ z := by
  have key : (locMapGen x g σ).comp (locMapGen x f σ) = locMapGen x (g.comp f) σ := by
    refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
      (IsLocalizedModule.map_units
        (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) P)) ?_
    ext m
    simp only [LinearMap.comp_apply]
    rw [locMapGen_mk, locMapGen_mk, locMapGen_mk, LinearMap.comp_apply]
  exact LinearMap.congr_fun key z

omit [LinearOrder J] in
theorem locMapGen_id (σ : Finset J) (z : LocCechObj x M σ) :
    locMapGen x (LinearMap.id : M →ₗ[R] M) σ z = z := by
  have key : locMapGen x (LinearMap.id : M →ₗ[R] M) σ = LinearMap.id := by
    refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
      (IsLocalizedModule.map_units
        (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)) ?_
    ext m
    simp only [LinearMap.comp_apply]
    rw [locMapGen_mk, LinearMap.id_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun key z

omit [LinearOrder J] in
/-- The induced maps send the pieces into the pieces. -/
theorem locMapGen_mem_piece (𝒢 : ℤ → AddSubgroup M) (ℋ : ℤ → AddSubgroup N) (ε : J → ℤ)
    (h : ∀ n, ∀ y ∈ 𝒢 n, f y ∈ ℋ n) (n : ℤ) (σ : Finset J) (z : LocCechObj x M σ)
    (hz : z ∈ locCechPiece x M 𝒢 ε n σ) : locMapGen x f σ z ∈ locCechPiece x N ℋ ε n σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => locMapGen x f σ z ∈ locCechPiece x N ℋ ε n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, hk⟩
    refine AddSubgroup.subset_closure ⟨k, f m, h _ m hm, ?_⟩
    rw [← map_smul, hk, locMapGen_mk]
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ hy hy'
    rw [map_add]; exact add_mem hy hy'
  · intro y _ hy
    rw [map_neg]; exact neg_mem hy

/-- One direction of the transport. -/
theorem locCechExactAt_of_maps (g : N →ₗ[R] M) (hgf : g.comp f = LinearMap.id)
    (𝒢 : ℤ → AddSubgroup M) (ℋ : ℤ → AddSubgroup N) (ε : J → ℤ)
    (hf : ∀ n, ∀ y ∈ 𝒢 n, f y ∈ ℋ n) (hg : ∀ n, ∀ z ∈ ℋ n, g z ∈ 𝒢 n) (n : ℤ) (p : ℕ)
    (hex : LocCechExactAt x N (locCechPiece x N ℋ ε n) p) :
    LocCechExactAt x M (locCechPiece x M 𝒢 ε n) p := by
  intro c hc hpos hd
  have hcomm : ∀ (c : LocCechCochain x M) (τ : Finset J),
      locMapGen x f τ (locCechD x M c τ) = locCechD x N (fun σ => locMapGen x f σ (c σ)) τ :=
    fun c τ => map_locCechD x (fun σ => (locMapGen x f σ).toAddMonoidHom) c τ
      fun i _ z => locMapGen_res x f (Finset.erase_subset i τ) z
  have hcomm' : ∀ (b : LocCechCochain x N) (τ : Finset J),
      locMapGen x g τ (locCechD x N b τ) = locCechD x M (fun σ => locMapGen x g σ (b σ)) τ :=
    fun b τ => map_locCechD x (fun σ => (locMapGen x g σ).toAddMonoidHom) b τ
      fun i _ z => locMapGen_res x g (Finset.erase_subset i τ) z
  obtain ⟨b, hb, hbpos, hdb⟩ := hex (fun σ => locMapGen x f σ (c σ))
    (fun σ => locMapGen_mem_piece x f 𝒢 ℋ ε hf n σ _ (hc σ))
    (fun σ hσ => by rw [hpos σ hσ, map_zero])
    (funext fun τ => by rw [← hcomm, hd]; exact map_zero _)
  refine ⟨fun σ => locMapGen x g σ (b σ),
    fun σ => locMapGen_mem_piece x g ℋ 𝒢 ε hg n σ _ (hb σ),
    fun σ hσ => by
      change locMapGen x g σ (b σ) = 0
      rw [hbpos σ hσ, map_zero], funext fun τ => ?_⟩
  rw [← hcomm', hdb, locMapGen_comp, hgf, locMapGen_id]

end

theorem locCechExactOfLinearEquiv : LocCechExactOfLinearEquiv.{u, v, w} := by
  intro R _ J _ x M _ _ N _ _ e 𝒢 ℋ ε he he' n p
  constructor
  · exact locCechExactAt_of_maps x e.symm.toLinearMap e.toLinearMap
      (LinearMap.ext fun z => e.apply_symm_apply z) ℋ 𝒢 ε he' he n p
  · exact locCechExactAt_of_maps x e.toLinearMap e.symm.toLinearMap
      (LinearMap.ext fun y => e.symm_apply_apply y) 𝒢 ℋ ε he he' n p

end QHKernels.RationalOmega2

end
