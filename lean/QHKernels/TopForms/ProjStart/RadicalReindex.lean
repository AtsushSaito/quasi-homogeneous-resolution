module

/-
TopForms/ProjStart/RadicalReindex.lean — the Čech complex of localised modules on a family
`j ↦ X (g j)`, `g : J → J₀` strictly monotone, is the complex on the image of `g` of the family
`X` (`LocExactOn` of RadicalChase.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `locEq`: `M[1/a] ≃ M[1/b]` for `a = b`.
* `reTheta`: `M[1/∏_{i ∈ σ} X (g i)] ≃ M[1/∏_{i ∈ g(σ)} X i]`, compatible with the restriction
  maps, the pieces and the differentials.
* `locCechExactAt_iff_locExactOn`: the comparison.
-/
public import QHKernels.TopForms.ProjStart.RadicalChase
public import QHKernels.Foundations.CechRees.GeneralCone

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec QHKernels.CechRees

universe u v

section LocEq

variable {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- `M[1/a] ≃ M[1/b]` for `a = b`. -/
noncomputable def locEq {a b : R} (h : a = b) :
    LocalizedModule (Submonoid.powers a) M ≃ₗ[R] LocalizedModule (Submonoid.powers b) M :=
  h ▸ LinearEquiv.refl R _

theorem locEq_mk {a b : R} (h : a = b) (m : M) :
    locEq M h (LocalizedModule.mkLinearMap (Submonoid.powers a) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) M m := by
  subst h; rfl

/-- The piece of `M[1/a]` of degree `n`, for `a` of degree `E`. -/
def genPiece (𝒢 : ℤ → AddSubgroup M) (a : R) (E n : ℤ) :
    AddSubgroup (LocalizedModule (Submonoid.powers a) M) :=
  AddSubgroup.closure {z | ∃ (k : ℕ) (m : M), m ∈ 𝒢 (n + k * E) ∧
    a ^ k • z = LocalizedModule.mkLinearMap (Submonoid.powers a) M m}

theorem locEq_mem_genPiece (𝒢 : ℤ → AddSubgroup M) {a b : R} (h : a = b) {E E' : ℤ}
    (hE : E = E') (n : ℤ) (z : LocalizedModule (Submonoid.powers a) M) :
    locEq M h z ∈ genPiece M 𝒢 b E' n ↔ z ∈ genPiece M 𝒢 a E n := by
  subst h hE; rfl

end LocEq

section Reindex

variable {R : Type u} [CommRing R] {J J₀ : Type} [LinearOrder J] [LinearOrder J₀]
  {g : J → J₀} (X : J₀ → R) (M : Type v) [AddCommGroup M] [Module R M]

omit [LinearOrder J] in
theorem prod_image_eq (hg : Function.Injective g) (σ : Finset J) :
    ∏ i ∈ σ.image g, X i = ∏ i ∈ σ, X (g i) :=
  Finset.prod_image fun _ _ _ _ h => hg h

/-- `M[1/∏_{i ∈ σ} X (g i)] ≃ M[1/∏_{i ∈ g(σ)} X i]`. -/
noncomputable def reTheta (hg : Function.Injective g) (σ : Finset J) :
    LocCechObj (fun j => X (g j)) M σ ≃ₗ[R] LocCechObj X M (σ.image g) :=
  locEq M (prod_image_eq X hg σ).symm

variable {X M}

omit [LinearOrder J] in
theorem reTheta_mk (hg : Function.Injective g) (σ : Finset J) (m : M) :
    reTheta X M hg σ (lmk (fun j => X (g j)) M σ m) = lmk X M (σ.image g) m :=
  locEq_mk M _ m

theorem reTheta_res (hg : Function.Injective g) {σ τ : Finset J} (h : σ ⊆ τ)
    (z : LocCechObj (fun j => X (g j)) M σ) :
    reTheta X M hg τ (locCechRes (fun j => X (g j)) M σ τ z) =
      locCechRes X M (σ.image g) (τ.image g) (reTheta X M hg σ z) := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  have h' : σ.image g ⊆ τ.image g := Finset.image_subset_image h
  refine smul_pow_inj h' t ?_
  have eP : (∏ i ∈ σ.image g, X i) ^ t = (∏ i ∈ σ, X (g i)) ^ t := by rw [prod_image_eq X hg]
  rw [eP, ← map_smul, ← map_smul, ← map_smul, ← map_smul, hm,
    locCechRes_mk (fun j => X (g j)) M h, reTheta_mk, reTheta_mk, locCechRes_mk X M h']

omit [LinearOrder J] in
theorem reTheta_mem_piece (hg : Function.Injective g) (𝒢 : ℤ → AddSubgroup M) (e : J₀ → ℤ)
    (n : ℤ) (σ : Finset J) (z : LocCechObj (fun j => X (g j)) M σ) :
    reTheta X M hg σ z ∈ locCechPiece X M 𝒢 e n (σ.image g) ↔
      z ∈ locCechPiece (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n σ :=
  locEq_mem_genPiece M 𝒢 (prod_image_eq X hg σ).symm
    (Finset.sum_image fun _ _ _ _ h => hg h).symm n z

theorem reTheta_d (hg : StrictMono g) (c : LocCechCochain (fun j => X (g j)) M)
    (c' : LocCechCochain X M) (h : ∀ σ, c' (σ.image g) = reTheta X M hg.injective σ (c σ))
    (τ : Finset J) :
    locCechD X M c' (τ.image g) =
      reTheta X M hg.injective τ (locCechD (fun j => X (g j)) M c τ) := by
  have hΦ : ∀ σ' σ'' : Finset J₀, σ' = σ'' →
      locCechRes X M σ' (τ.image g) (c' σ') = locCechRes X M σ'' (τ.image g) (c' σ'') := by
    rintro _ _ rfl; rfl
  rw [locCechD_apply, locCechD_apply, map_sum, Finset.sum_image hg.injective.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [locCechSign_image hg, hΦ _ _ (Finset.image_erase hg.injective τ i).symm, h, map_zsmul,
    reTheta_res hg.injective (Finset.erase_subset i τ)]

variable [Fintype J]

open Classical in
/-- The indices `j` with `g j ∈ τ`. -/
noncomputable def preIdx (g : J → J₀) (τ : Finset J₀) : Finset J :=
  Finset.univ.filter fun j => g j ∈ τ

omit [LinearOrder J] in
open Classical in
theorem image_preIdx {τ : Finset J₀} (h : τ ⊆ Finset.univ.image g) :
    (preIdx g τ).image g = τ := by
  ext l
  simp only [preIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hl
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (h hl)
    exact ⟨j, hl, rfl⟩

omit [LinearOrder J] in
open Classical in
theorem preIdx_image (hg : Function.Injective g) (σ : Finset J) : preIdx g (σ.image g) = σ := by
  ext j
  simp only [preIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨j', hj', e⟩ => hg e ▸ hj', fun h => ⟨j, h, rfl⟩⟩

open Classical in
/-- Transport of a cochain to the index type `J₀`. -/
noncomputable def pushCochain (hg : Function.Injective g)
    (c : LocCechCochain (fun j => X (g j)) M) : LocCechCochain X M := fun τ =>
  if τ ⊆ Finset.univ.image g then
    locCechRes X M ((preIdx g τ).image g) τ (reTheta X M hg (preIdx g τ) (c (preIdx g τ)))
  else 0

omit [LinearOrder J] in
theorem pushCochain_image (hg : Function.Injective g) (c : LocCechCochain (fun j => X (g j)) M)
    (σ : Finset J) : pushCochain hg c (σ.image g) = reTheta X M hg σ (c σ) := by
  have hΨ : ∀ σ₁ : Finset J, σ₁ = σ →
      locCechRes X M (σ₁.image g) (σ.image g) (reTheta X M hg σ₁ (c σ₁)) =
        reTheta X M hg σ (c σ) := by
    rintro _ rfl
    rw [locCechRes_self]; rfl
  rw [pushCochain, ite_eq_left (Finset.image_subset_image (Finset.subset_univ σ))]
  exact hΨ _ (preIdx_image hg σ)

omit [LinearOrder J] in
theorem pushCochain_mem (hg : Function.Injective g) (𝒢 : ℤ → AddSubgroup M) (e : J₀ → ℤ)
    (n : ℤ) {c : LocCechCochain (fun j => X (g j)) M}
    (hc : ∀ σ, c σ ∈ locCechPiece (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n σ)
    (τ : Finset J₀) : pushCochain hg c τ ∈ locCechPiece X M 𝒢 e n τ := by
  by_cases hτ : τ ⊆ Finset.univ.image g
  · obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
    rw [pushCochain_image]
    exact (reTheta_mem_piece hg 𝒢 e n σ _).mpr (hc σ)
  · rw [pushCochain, ite_eq_right hτ]
    exact zero_mem _

omit [LinearOrder J] in
theorem pushCochain_eq_zero (hg : Function.Injective g)
    {c : LocCechCochain (fun j => X (g j)) M} {τ : Finset J₀}
    (h : ∀ σ : Finset J, τ = σ.image g → c σ = 0) : pushCochain hg c τ = 0 := by
  by_cases hτ : τ ⊆ Finset.univ.image g
  · obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
    rw [pushCochain_image, h σ rfl, map_zero]
  · rw [pushCochain, ite_eq_right hτ]

/-- The complex on the family `j ↦ X (g j)` is the complex of `X` on the image of `g`. -/
theorem locCechExactAt_iff_locExactOn (hg : StrictMono g) (𝒢 : ℤ → AddSubgroup M)
    (e : J₀ → ℤ) (n : ℤ) (p : ℕ) :
    LocCechExactAt (fun j => X (g j)) M
        (locCechPiece (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n) p ↔
      LocExactOn X M (Finset.univ.image g) (locCechPiece X M 𝒢 e n) p := by
  classical
  have hinj := hg.injective
  have hsubU : ∀ σ : Finset J, σ.image g ⊆ Finset.univ.image g := fun σ =>
    Finset.image_subset_image (Finset.subset_univ σ)
  have hcard : ∀ σ : Finset J, (σ.image g).card = σ.card := fun σ =>
    Finset.card_image_of_injective σ hinj
  constructor
  · intro hE c' hc' hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := hE (fun σ => (reTheta X M hinj σ).symm (c' (σ.image g)))
      (fun σ => (reTheta_mem_piece hinj 𝒢 e n σ _).mp (by
        rw [LinearEquiv.apply_symm_apply]; exact hc' _))
      (fun σ h => by
        rw [hsupp (σ.image g) fun h' => h (by rw [← h'.2, hcard]), map_zero])
      (by
        funext τ
        apply (reTheta X M hinj τ).injective
        rw [← reTheta_d hg _ c' (fun σ => (LinearEquiv.apply_symm_apply _ _).symm) τ,
          hcoc _ (hsubU τ), Pi.zero_apply, map_zero])
    refine ⟨pushCochain hinj b, pushCochain_mem hinj 𝒢 e n hb, fun τ h => ?_, fun τ hτ => ?_⟩
    · refine pushCochain_eq_zero hinj fun σ hσ => hbs σ fun h' => h ?_
      rw [hσ, hcard]
      exact ⟨hsubU σ, h'⟩
    · obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
      rw [reTheta_d hg b _ (pushCochain_image hinj b) σ, hbd, LinearEquiv.apply_symm_apply]
  · intro hE c hc hsupp hcoc
    obtain ⟨b', hb', hbs', hbd'⟩ := hE (pushCochain hinj c) (pushCochain_mem hinj 𝒢 e n hc)
      (fun τ h => pushCochain_eq_zero hinj fun σ hσ => hsupp σ fun h' => h (by
        rw [hσ, hcard]; exact ⟨hsubU σ, h'⟩))
      (fun τ hτ => by
        obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
        rw [reTheta_d hg c _ (pushCochain_image hinj c) σ, hcoc, Pi.zero_apply, map_zero])
    refine ⟨fun σ => (reTheta X M hinj σ).symm (b' (σ.image g)), fun σ => ?_, fun σ h => ?_, ?_⟩
    · exact (reTheta_mem_piece hinj 𝒢 e n σ _).mp (by
        rw [LinearEquiv.apply_symm_apply]; exact hb' _)
    · change (reTheta X M hinj σ).symm (b' (σ.image g)) = 0
      rw [hbs' (σ.image g) fun h' => h (by rw [← h'.2, hcard]), map_zero]
    · funext τ
      apply (reTheta X M hinj τ).injective
      rw [← reTheta_d hg _ b' (fun σ => (LinearEquiv.apply_symm_apply _ _).symm) τ,
        hbd' _ (hsubU τ), pushCochain_image]

end Reindex

end QHKernels.RationalOmega3

end
