module

/-
TopForms/StepFine/GReindex.lean — the Čech complex of localised modules on a family `j ↦ X (g j)`,
`g : J → J₀` strictly monotone, is the complex on the image of `g` of the family `X`, for the
pieces `Spec.locCechPieceG` indexed by a commutative group `𝔐`: the piece lemmas and the final
theorem of TopForms/ProjStart/RadicalReindex.lean with the index `ℤ` replaced by `𝔐`.  `locEq`,
`reTheta`, `pushCochain` are those of that file.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.RadicalReindex
public import QHKernels.TopForms.StepFine.GCompat

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v w

section LocEq

variable {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {𝔐 : Type w} [AddCommGroup 𝔐]

/-- The piece of `M[1/a]` of degree `n`, for `a` of degree `E`. -/
def gGenPiece (𝒢 : 𝔐 → AddSubgroup M) (a : R) (E n : 𝔐) :
    AddSubgroup (LocalizedModule (Submonoid.powers a) M) :=
  AddSubgroup.closure {z | ∃ (k : ℕ) (m : M), m ∈ 𝒢 (n + k • E) ∧
    a ^ k • z = LocalizedModule.mkLinearMap (Submonoid.powers a) M m}

theorem gLocEq_mem_genPiece (𝒢 : 𝔐 → AddSubgroup M) {a b : R} (h : a = b) {E E' : 𝔐}
    (hE : E = E') (n : 𝔐) (z : LocalizedModule (Submonoid.powers a) M) :
    locEq M h z ∈ gGenPiece M 𝒢 b E' n ↔ z ∈ gGenPiece M 𝒢 a E n := by
  subst h hE; rfl

end LocEq

section Reindex

variable {R : Type u} [CommRing R] {J J₀ : Type} [LinearOrder J] [LinearOrder J₀]
  {g : J → J₀} {X : J₀ → R} {M : Type v} [AddCommGroup M] [Module R M]
  {𝔐 : Type w} [AddCommGroup 𝔐]

theorem gReTheta_mem_piece (hg : Function.Injective g) (𝒢 : 𝔐 → AddSubgroup M) (e : J₀ → 𝔐)
    (n : 𝔐) (σ : Finset J) (z : LocCechObj (fun j => X (g j)) M σ) :
    reTheta X M hg σ z ∈ locCechPieceG X M 𝒢 e n (σ.image g) ↔
      z ∈ locCechPieceG (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n σ :=
  gLocEq_mem_genPiece M 𝒢 (prod_image_eq X hg σ).symm
    (Finset.sum_image fun _ _ _ _ h => hg h).symm n z

variable [Fintype J]

theorem gPushCochain_mem (hg : Function.Injective g) (𝒢 : 𝔐 → AddSubgroup M) (e : J₀ → 𝔐)
    (n : 𝔐) {c : LocCechCochain (fun j => X (g j)) M}
    (hc : ∀ σ, c σ ∈ locCechPieceG (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n σ)
    (τ : Finset J₀) : pushCochain hg c τ ∈ locCechPieceG X M 𝒢 e n τ := by
  by_cases hτ : τ ⊆ Finset.univ.image g
  · obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
    rw [pushCochain_image]
    exact (gReTheta_mem_piece hg 𝒢 e n σ _).mpr (hc σ)
  · rw [pushCochain, ite_eq_right hτ]
    exact zero_mem _

/-- The complex on the family `j ↦ X (g j)` is the complex of `X` on the image of `g`. -/
theorem gLocCechExactAt_iff_locExactOn (hg : StrictMono g) (𝒢 : 𝔐 → AddSubgroup M)
    (e : J₀ → 𝔐) (n : 𝔐) (p : ℕ) :
    LocCechExactAt (fun j => X (g j)) M
        (locCechPieceG (fun j => X (g j)) M 𝒢 (fun j => e (g j)) n) p ↔
      LocExactOn X M (Finset.univ.image g) (locCechPieceG X M 𝒢 e n) p := by
  classical
  have hinj := hg.injective
  have hsubU : ∀ σ : Finset J, σ.image g ⊆ Finset.univ.image g := fun σ =>
    Finset.image_subset_image (Finset.subset_univ σ)
  have hcard : ∀ σ : Finset J, (σ.image g).card = σ.card := fun σ =>
    Finset.card_image_of_injective σ hinj
  constructor
  · intro hE c' hc' hsupp hcoc
    obtain ⟨b, hb, hbs, hbd⟩ := hE (fun σ => (reTheta X M hinj σ).symm (c' (σ.image g)))
      (fun σ => (gReTheta_mem_piece hinj 𝒢 e n σ _).mp (by
        rw [LinearEquiv.apply_symm_apply]; exact hc' _))
      (fun σ h => by
        rw [hsupp (σ.image g) fun h' => h (by rw [← h'.2, hcard]), map_zero])
      (by
        funext τ
        apply (reTheta X M hinj τ).injective
        rw [← reTheta_d hg _ c' (fun σ => (LinearEquiv.apply_symm_apply _ _).symm) τ,
          hcoc _ (hsubU τ), Pi.zero_apply, map_zero])
    refine ⟨pushCochain hinj b, gPushCochain_mem hinj 𝒢 e n hb, fun τ h => ?_, fun τ hτ => ?_⟩
    · refine pushCochain_eq_zero hinj fun σ hσ => hbs σ fun h' => h ?_
      rw [hσ, hcard]
      exact ⟨hsubU σ, h'⟩
    · obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
      rw [reTheta_d hg b _ (pushCochain_image hinj b) σ, hbd, LinearEquiv.apply_symm_apply]
  · intro hE c hc hsupp hcoc
    obtain ⟨b', hb', hbs', hbd'⟩ := hE (pushCochain hinj c) (gPushCochain_mem hinj 𝒢 e n hc)
      (fun τ h => pushCochain_eq_zero hinj fun σ hσ => hsupp σ fun h' => h (by
        rw [hσ, hcard]; exact ⟨hsubU σ, h'⟩))
      (fun τ hτ => by
        obtain ⟨σ, rfl⟩ : ∃ σ : Finset J, τ = σ.image g := ⟨_, (image_preIdx hτ).symm⟩
        rw [reTheta_d hg c _ (pushCochain_image hinj c) σ, hcoc, Pi.zero_apply, map_zero])
    refine ⟨fun σ => (reTheta X M hinj σ).symm (b' (σ.image g)), fun σ => ?_, fun σ h => ?_, ?_⟩
    · exact (gReTheta_mem_piece hinj 𝒢 e n σ _).mp (by
        rw [LinearEquiv.apply_symm_apply]; exact hb' _)
    · change (reTheta X M hinj σ).symm (b' (σ.image g)) = 0
      rw [hbs' (σ.image g) fun h' => h (by rw [← h'.2, hcard]), map_zero]
    · funext τ
      apply (reTheta X M hinj τ).injective
      rw [← reTheta_d hg _ b' (fun σ => (LinearEquiv.apply_symm_apply _ _).symm) τ,
        hbd' _ (hsubU τ), pushCochain_image]

end Reindex

end QHKernels.RationalOmega5

end
