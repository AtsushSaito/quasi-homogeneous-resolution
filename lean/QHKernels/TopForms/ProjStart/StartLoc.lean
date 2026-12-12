module

/-
TopForms/ProjStart/StartLoc.lean — `R`-linear maps between an `R`-module `Q` and an `R[s]`-module
`N` induce maps between the localisations `Q[1/f_σ]` and `N[1/C(f_σ)]`, compatible with the
restriction maps and the Čech differential (`upLoc`, `downLoc`); the pieces
(`upLoc_mem`, `downLoc_mem`); and the decomposition of an element of `N[1/C(f_σ)]`, `σ ≠ ∅`,
into components when the defect is killed by powers of the `f j`
(`exists_sum_upLoc_downLoc`).  The module version of the maps `coeffLoc`, `monomialLoc` of
StructureSheaf/Start.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.StructureSheaf.Start

@[expose] public section

namespace QHKernels.RationalOmega3

open Polynomial TensorProduct

universe u

noncomputable section

section Loc

open QHKernels.Spec QHKernels.CechRees

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (f : J → R)
  (N : Type u) [AddCommGroup N] [Module R[X] N] [Module R N] [IsScalarTower R R[X] N]
  (Q : Type u) [AddCommGroup Q] [Module R Q]

omit [LinearOrder J] in
theorem smul_eq_C_smul_loc (S : Submonoid R[X]) (r : R) (z : LocalizedModule S N) :
    r • z = C r • z := by
  rw [C_eq_algebraMap, algebraMap_smul]

/-- For `σ ⊆ τ` the powers of `f_σ` act invertibly on the `R`-module `N[1/C(f_τ)]`. -/
theorem isUnit_polyLocN {σ τ : Finset J} (h : σ ⊆ τ) (t : Submonoid.powers (∏ i ∈ σ, f i)) :
    IsUnit (algebraMap R (Module.End R (LocCechObj (fun j => C (f j)) N τ)) t) := by
  have hB := isUnit_of_subset (fun j => C (f j)) N h ⟨C (t : R), RationalO.C_mem_powers f σ t⟩
  rw [Module.End.isUnit_iff] at hB ⊢
  have e : (⇑(algebraMap R (Module.End R (LocCechObj (fun j => C (f j)) N τ)) t) :
      LocCechObj (fun j => C (f j)) N τ → _) =
      ⇑(algebraMap R[X] (Module.End R[X] (LocCechObj (fun j => C (f j)) N τ)) (C (t : R))) := by
    funext z
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact smul_eq_C_smul_loc N _ _ z
  rw [e]
  exact hB

/-- `N → N[1/C(f_σ)]` is the localisation of the `R`-module `N` at the powers of `f_σ`. -/
instance isLocalizedModule_polyLocN (σ : Finset J) :
    IsLocalizedModule (Submonoid.powers (∏ i ∈ σ, f i))
      ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R) := by
  refine IsLocalizedModule.mk (isUnit_polyLocN f N (Finset.Subset.refl σ)) ?_ ?_
  · intro y
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N) y
    obtain ⟨t, ht⟩ := RationalO.exists_C_eq f σ s
    refine ⟨(b, t), ?_⟩
    rw [Submonoid.smul_def, ht] at hs
    rw [Submonoid.smul_def, smul_eq_C_smul_loc]
    exact hs
  · intro x₁ x₂ hx
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (∏ i ∈ σ, C (f i)))
      (f := LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N) hx
    obtain ⟨t, ht⟩ := RationalO.exists_C_eq f σ s
    refine ⟨t, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ht] at hs
    rw [Submonoid.smul_def, Submonoid.smul_def, ← algebraMap_smul R[X] (t : R) x₁,
      ← algebraMap_smul R[X] (t : R) x₂, ← C_eq_algebraMap]
    exact hs

/-- The map `Q[1/f_σ] → N[1/C(f_σ)]` induced by an `R`-linear map `Q → N`. -/
def upLoc (g : Q →ₗ[R] N) (σ : Finset J) :
    LocCechObj f Q σ →ₗ[R] LocCechObj (fun j => C (f j)) N σ :=
  LocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, f i))
    (((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R).comp g)
    (isUnit_polyLocN f N (Finset.Subset.refl σ))

theorem upLoc_mk (g : Q →ₗ[R] N) (σ : Finset J) (q : Q) :
    upLoc f N Q g σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q q) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N (g q) :=
  LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers (∏ i ∈ σ, f i))
    (((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R).comp g)
    (isUnit_polyLocN f N (Finset.Subset.refl σ))) q

/-- The map `N[1/C(f_σ)] → Q[1/f_σ]` induced by an `R`-linear map `N → Q`. -/
def downLoc (h : N →ₗ[R] Q) (σ : Finset J) :
    LocCechObj (fun j => C (f j)) N σ →ₗ[R] LocCechObj f Q σ :=
  IsLocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R)
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q).comp h)
    (isUnit_of_subset f Q (Finset.Subset.refl σ))

theorem downLoc_mk (h : N →ₗ[R] Q) (σ : Finset J) (y : N) :
    downLoc f N Q h σ
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N y) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q (h y) :=
  IsLocalizedModule.lift_apply (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R)
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q).comp h)
    (isUnit_of_subset f Q (Finset.Subset.refl σ)) y

theorem downLoc_upLoc (g : Q →ₗ[R] N) (h : N →ₗ[R] Q) (hgh : ∀ q, h (g q) = q) (σ : Finset J)
    (z : LocCechObj f Q σ) : downLoc f N Q h σ (upLoc f N Q g σ z) = z := by
  have e : (downLoc f N Q h σ).comp (upLoc f N Q g σ) = LinearMap.id :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q)
      (isUnit_of_subset f Q (Finset.Subset.refl σ)) (LinearMap.ext fun r => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, upLoc_mk, downLoc_mk, hgh,
          LinearMap.id_comp])
  exact LinearMap.congr_fun e z

theorem downLoc_res (h : N →ₗ[R] Q) {σ τ : Finset J} (hστ : σ ⊆ τ)
    (z : LocCechObj (fun j => C (f j)) N σ) :
    downLoc f N Q h τ (locCechRes (fun j => C (f j)) N σ τ z) =
      locCechRes f Q σ τ (downLoc f N Q h σ z) := by
  have e : (downLoc f N Q h τ).comp
      ((locCechRes (fun j => C (f j)) N σ τ).restrictScalars R) =
      (locCechRes f Q σ τ).comp (downLoc f N Q h σ) :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R)
      (isUnit_of_subset f Q hστ) (LinearMap.ext fun b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
          locCechRes_mk _ _ hστ, downLoc_mk, downLoc_mk, locCechRes_mk _ _ hστ])
  exact LinearMap.congr_fun e z

theorem upLoc_res (g : Q →ₗ[R] N) {σ τ : Finset J} (hστ : σ ⊆ τ) (z : LocCechObj f Q σ) :
    upLoc f N Q g τ (locCechRes f Q σ τ z) =
      locCechRes (fun j => C (f j)) N σ τ (upLoc f N Q g σ z) := by
  have e : (upLoc f N Q g τ).comp (locCechRes f Q σ τ) =
      ((locCechRes (fun j => C (f j)) N σ τ).restrictScalars R).comp (upLoc f N Q g σ) :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) Q)
      (isUnit_polyLocN f N hστ) (LinearMap.ext fun r => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          locCechRes_mk _ _ hστ, upLoc_mk, upLoc_mk, locCechRes_mk _ _ hστ])
  exact LinearMap.congr_fun e z

theorem downLoc_d (h : N →ₗ[R] Q) (c : LocCechCochain (fun j => C (f j)) N) (τ : Finset J) :
    downLoc f N Q h τ (locCechD (fun j => C (f j)) N c τ) =
      locCechD f Q (fun σ => downLoc f N Q h σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, downLoc_res f N Q h (Finset.erase_subset i τ)]

theorem upLoc_d (g : Q →ₗ[R] N) (c : LocCechCochain f Q) (τ : Finset J) :
    upLoc f N Q g τ (locCechD f Q c τ) =
      locCechD (fun j => C (f j)) N (fun σ => upLoc f N Q g σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, upLoc_res f N Q g (Finset.erase_subset i τ)]

omit [Module R N] [IsScalarTower R R[X] N] in
/-- An element killed by a power of some `C (f j)`, `j ∈ σ`, is zero in `N[1/C(f_σ)]`. -/
theorem mk_eq_zero_of_torsion {σ : Finset J} {j : J} (hj : j ∈ σ) (y : N) (n : ℕ)
    (hy : C (f j) ^ n • y = 0) :
    LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N y = 0 := by
  have h1 : (∏ i ∈ σ, C (f i)) ^ n • y = 0 := by
    rw [← Finset.mul_prod_erase σ _ hj, mul_pow, mul_comm, mul_smul, hy, smul_zero]
  have hinj := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N)
    (⟨(∏ i ∈ σ, C (f i)) ^ n, n, rfl⟩ : Submonoid.powers (∏ i ∈ σ, C (f i))))).1
  apply hinj
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_zero, ← map_smul]
  exact (congrArg _ h1).trans (map_zero _)

/-- If `Σ_a g_a (h_a y) = E y` for large sums and `y - E y` is killed by powers of the `f j`,
every element of `N[1/C(f_σ)]`, `σ ≠ ∅`, is the sum of its components. -/
theorem exists_sum_upLoc_downLoc (g : ℕ → Q →ₗ[R] N) (h : ℕ → N →ₗ[R] Q) (E : N → N)
    (hsum : ∀ y : N, ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∑ a ∈ Finset.range M, g a (h a y) = E y)
    (htor : ∀ (y : N) (j : J), ∃ n : ℕ, C (f j) ^ n • (y - E y) = 0)
    (σ : Finset J) (hσ : σ.Nonempty) (z : LocCechObj (fun j => C (f j)) N σ) :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      ∑ a ∈ Finset.range M, upLoc f N Q (g a) σ (downLoc f N Q (h a) σ z) = z := by
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N).restrictScalars R) z
  rw [LinearMap.restrictScalars_apply, Submonoid.smul_def] at hs
  obtain ⟨N0, hN0⟩ := hsum y
  obtain ⟨j, hj⟩ := hσ
  obtain ⟨n, hn⟩ := htor y j
  refine ⟨N0, fun M hM => ?_⟩
  have hinj := ((Module.End.isUnit_iff _).mp (isUnit_polyLocN f N (Finset.Subset.refl σ) s)).1
  apply hinj
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, Finset.smul_sum, hs]
  have h1 : ∀ a ∈ Finset.range M,
      (s : R) • upLoc f N Q (g a) σ (downLoc f N Q (h a) σ z) =
        LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) N (g a (h a y)) := by
    intro a _
    rw [← map_smul, ← map_smul, hs, downLoc_mk, upLoc_mk]
  rw [Finset.sum_congr rfl h1, ← map_sum, hN0 M hM]
  have h2 := mk_eq_zero_of_torsion f N hj (y - E y) n hn
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

theorem upLoc_mem (g : Q →ₗ[R] N) (𝒢 : ℤ → AddSubgroup Q) (ℋ : ℤ → AddSubgroup N) (e : J → ℤ)
    (n n' : ℤ) (hg : ∀ c : ℤ, ∀ y ∈ 𝒢 (n + c), g y ∈ ℋ (n' + c)) (σ : Finset J)
    (z : LocCechObj f Q σ) (hz : z ∈ locCechPiece f Q 𝒢 e n σ) :
    upLoc f N Q g σ z ∈ locCechPiece (fun j => C (f j)) N ℋ e n' σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => upLoc f N Q g σ z ∈ locCechPiece (fun j => C (f j)) N ℋ e n' σ)
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, hz⟩
    have e2 : (∏ i ∈ σ, C (f i)) ^ k = C ((∏ i ∈ σ, f i) ^ k) := by
      rw [RationalO.prod_C, C_pow]
    refine AddSubgroup.subset_closure ⟨k, g m, hg _ m hm, ?_⟩
    change (∏ i ∈ σ, C (f i)) ^ k • upLoc f N Q g σ z = _
    rw [e2, ← smul_eq_C_smul_loc, ← map_smul, hz, upLoc_mk]
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]; exact neg_mem hx

theorem downLoc_mem (h : N →ₗ[R] Q) (𝒢 : ℤ → AddSubgroup Q) (ℋ : ℤ → AddSubgroup N) (e : J → ℤ)
    (n n' : ℤ) (hh : ∀ c : ℤ, ∀ y ∈ ℋ (n' + c), h y ∈ 𝒢 (n + c)) (σ : Finset J)
    (z : LocCechObj (fun j => C (f j)) N σ)
    (hz : z ∈ locCechPiece (fun j => C (f j)) N ℋ e n' σ) :
    downLoc f N Q h σ z ∈ locCechPiece f Q 𝒢 e n σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => downLoc f N Q h σ z ∈ locCechPiece f Q 𝒢 e n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, b, hb, hz⟩
    refine AddSubgroup.subset_closure ⟨k, h b, hh _ b hb, ?_⟩
    rw [← map_smul, ← downLoc_mk, smul_eq_C_smul_loc, C_pow, ← RationalO.prod_C, hz]
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]; exact neg_mem hx

end Loc

end

end QHKernels.RationalOmega3

end
