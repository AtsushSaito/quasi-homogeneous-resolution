module

/-
CompleteIntersection/Restrict.lean — restriction of scalars for the augmented Čech complex of
localisations (Spec/CechRees.lean): for an `A`-algebra `B`, a `B`-module `M` and `x : J → A`, the
complex of `M` over `A` on the `x j` and the complex of `M` over `B` on the images of the `x j`
are exact at the same positions, for the pieces of any family of subgroups of `M`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.CompleteIntersection.Step

@[expose] public section

namespace QHKernels.CompleteIntersection

open QHKernels.Spec QHKernels.CechRees

universe u u' v

section Restrict

variable {A : Type u} [CommRing A] {B : Type u'} [CommRing B] [Algebra A B]
  {M : Type v} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

/-- `M[1/r]` over `A` is `M[1/s]` over `B` when `s` is the image of `r`. -/
noncomputable def isoGen (r : A) (s : B) (hs : algebraMap A B r = s) :
    LocalizedModule (Submonoid.powers r) M ≃ₗ[A] LocalizedModule (Submonoid.powers s) M := by
  subst hs
  haveI := IsLocalizedModule.restrictScalars_powers (R := A) (A := B) r
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B r)) M)
  exact IsLocalizedModule.iso (Submonoid.powers r)
    ((LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B r)) M).restrictScalars A)

theorem isoGen_mk (r : A) (s : B) (hs : algebraMap A B r = s) (m : M) :
    isoGen r s hs (LocalizedModule.mkLinearMap (Submonoid.powers r) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers s) M m := by
  subst hs
  have := IsLocalizedModule.restrictScalars_powers (R := A) (A := B) r
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B r)) M)
  exact IsLocalizedModule.iso_mk_one (S := Submonoid.powers r)
    (f := (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B r)) M).restrictScalars A) m

variable {J : Type} [LinearOrder J] (x : J → A)

omit [LinearOrder J] in
theorem algebraMap_prod_pow (σ : Finset J) (k : ℕ) :
    algebraMap A B ((∏ i ∈ σ, x i) ^ k) = (∏ i ∈ σ, algebraMap A B (x i)) ^ k := by
  rw [map_pow, map_prod]

omit [LinearOrder J] in
theorem smul_prod_pow (σ τ : Finset J) (k : ℕ)
    (v : LocCechObj (fun j => algebraMap A B (x j)) M τ) :
    (∏ i ∈ σ, x i) ^ k • v = (∏ i ∈ σ, algebraMap A B (x i)) ^ k • v := by
  rw [← algebraMap_prod_pow, algebraMap_smul]

/-- The isomorphisms `M[1/x_σ]` (over `A`) `≃ M[1/x_σ]` (over `B`). -/
noncomputable def resIso (σ : Finset J) :
    LocCechObj x M σ ≃+ LocCechObj (fun j => algebraMap A B (x j)) M σ :=
  (isoGen (∏ i ∈ σ, x i) (∏ i ∈ σ, algebraMap A B (x i)) (map_prod _ _ _)).toAddEquiv

omit [LinearOrder J] in
theorem resIso_mk (σ : Finset J) (m : M) :
    resIso x σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, algebraMap A B (x i))) M m :=
  isoGen_mk _ _ _ m

omit [LinearOrder J] in
theorem resIso_smul (σ : Finset J) (a : A) (z : LocCechObj x M σ) :
    resIso (B := B) x σ (a • z) = a • resIso (B := B) x σ z :=
  (isoGen (A := A) (B := B) (M := M) (∏ i ∈ σ, x i) (∏ i ∈ σ, algebraMap A B (x i)) (map_prod _ _ _)).map_smul a z

omit [LinearOrder J] in
theorem resIso_symm_mk (σ : Finset J) (m : M) :
    (resIso x σ).symm
        (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, algebraMap A B (x i))) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m := by
  rw [← resIso_mk, AddEquiv.symm_apply_apply]

omit [LinearOrder J] in
theorem resIso_symm_smul (σ : Finset J) (a : A)
    (z : LocCechObj (fun j => algebraMap A B (x j)) M σ) :
    (resIso x σ).symm (a • z) = a • (resIso x σ).symm z := by
  apply (resIso (B := B) x σ).injective
  rw [resIso_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

omit [Module A M] [IsScalarTower A B M] in
theorem smul_inj_of_subset {σ τ : Finset J} (h : σ ⊆ τ) (k : ℕ)
    {v v' : LocCechObj (fun j => algebraMap A B (x j)) M τ}
    (hv : (∏ i ∈ σ, algebraMap A B (x i)) ^ k • v = (∏ i ∈ σ, algebraMap A B (x i)) ^ k • v') :
    v = v' := by
  have hu := isUnit_of_subset (fun j => algebraMap A B (x j)) M h
    ⟨(∏ i ∈ σ, algebraMap A B (x i)) ^ k, k, rfl⟩
  exact ((Module.End.isUnit_iff _).mp hu).1 hv

theorem resIso_commRes :
    CommRes (x := x) (y := fun j => algebraMap A B (x j)) (M := M) (N := M)
      fun σ => (resIso x σ).toAddMonoidHom := by
  intro σ τ h z
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  obtain ⟨k, m, hkm⟩ := locExists x σ z
  refine smul_inj_of_subset x h k ?_
  rw [← smul_prod_pow, ← resIso_smul, ← LinearMap.map_smul, hkm, locCechRes_mk x M h, resIso_mk,
    ← LinearMap.map_smul, ← smul_prod_pow, ← resIso_smul, hkm, resIso_mk,
    locCechRes_mk (fun j => algebraMap A B (x j)) M h]

omit [LinearOrder J] in
theorem resIso_mem (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ) (n : ℤ) (σ : Finset J)
    (z : LocCechObj x M σ) (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    resIso x σ z ∈ locCechPiece (fun j => algebraMap A B (x j)) M 𝒢 e n σ := by
  refine AddSubgroup.closure_induction (p := fun z _ =>
    resIso x σ z ∈ locCechPiece (fun j => algebraMap A B (x j)) M 𝒢 e n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, h⟩
    refine AddSubgroup.subset_closure ⟨k, m, hm, ?_⟩
    rw [← smul_prod_pow, ← resIso_smul, h, resIso_mk]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a _ ha; rw [map_neg]; exact neg_mem ha

omit [LinearOrder J] in
theorem resIso_symm_mem (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ) (n : ℤ) (σ : Finset J)
    (z : LocCechObj (fun j => algebraMap A B (x j)) M σ)
    (hz : z ∈ locCechPiece (fun j => algebraMap A B (x j)) M 𝒢 e n σ) :
    (resIso x σ).symm z ∈ locCechPiece x M 𝒢 e n σ := by
  refine AddSubgroup.closure_induction (p := fun z _ =>
    (resIso x σ).symm z ∈ locCechPiece x M 𝒢 e n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, h⟩
    refine AddSubgroup.subset_closure ⟨k, m, hm, ?_⟩
    rw [← resIso_symm_smul, smul_prod_pow, h, resIso_symm_mk]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a _ ha; rw [map_neg]; exact neg_mem ha

/-- Restriction of scalars does not change exactness. -/
theorem locCechExactAt_restrict_iff (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ) (n : ℤ) (p : ℕ) :
    LocCechExactAt x M (locCechPiece x M 𝒢 e n) p ↔
      LocCechExactAt (fun j => algebraMap A B (x j)) M
        (locCechPiece (fun j => algebraMap A B (x j)) M 𝒢 e n) p :=
  exact_iff_of_iso (resIso x) (resIso_commRes x) _ _ (resIso_mem x 𝒢 e n)
    (resIso_symm_mem x 𝒢 e n) p

end Restrict

end QHKernels.CompleteIntersection

end
