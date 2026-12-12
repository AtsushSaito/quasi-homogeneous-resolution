module

/-
TopForms/StepFine/HIffLoc.lean — top differentials and an abstract localisation `T` of `S` away from
a homogeneous element `x` of ANY degree `e0`: the additive isomorphism
`topLocIso : (⋀^d Ω_{S/k})[1/x] → ⋀^d Ω_{T/k}` (bijective) and the correspondence of the graded pieces
(`topLocIso_mem_piece_iff`), in the format of `Spec.locCechPieceG`.  Generalises
`exists_topLoc_eq` of TopForms/StepRoot/StepKTop.lean (there `x` has degree `0`) and
`kaehlerTopAwayPiece` of TopForms/ProjStart/StepAwayPiece.lean (there `T = Localization.Away x`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepKTop
public import QHKernels.TopForms.StepFine.HIffForms

@[expose] public section

namespace QHKernels.RationalOmega5

open TensorProduct KaehlerDifferential
open QHKernels.Spec QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u v w

noncomputable section

section Iso

variable (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S]
  (T : Type w) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  (x : S) [IsLocalization.Away x T] (d : ℕ)

/-- `(⋀^d Ω_{S/k})[1/x] ≃ ⋀^d Ω_{T/k}` for a localisation `T` of `S` away from `x`. -/
def topLocIso : LocalizedModule (Submonoid.powers x) (⋀[S]^d Ω[S⁄k]) →+ ⋀[T]^d Ω[T⁄k] :=
  (topLocEquiv k S T x d).toLinearMap.toAddMonoidHom.comp
    (IsLocalizedModule.iso (Submonoid.powers x)
      (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)).toLinearMap.toAddMonoidHom

theorem topLocIso_bijective : Function.Bijective (topLocIso k S T x d) :=
  (topLocEquiv k S T x d).bijective.comp (IsLocalizedModule.iso (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)).bijective

theorem topLocIso_mk (y : ⋀[S]^d Ω[S⁄k]) :
    topLocIso k S T x d (LocalizedModule.mkLinearMap (Submonoid.powers x) _ y) =
      topLoc k S T x d y := by
  have h := LinearMap.congr_fun (IsLocalizedModule.iso_symm_comp (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) y
  rw [LinearMap.comp_apply] at h
  rw [← h]
  change topLocEquiv k S T x d ((IsLocalizedModule.iso (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) ((IsLocalizedModule.iso (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem topLocIso_smul (a : S) (z : LocalizedModule (Submonoid.powers x) (⋀[S]^d Ω[S⁄k])) :
    topLocIso k S T x d (a • z) = algebraMap S T a • topLocIso k S T x d z := by
  change topLocEquiv k S T x d ((IsLocalizedModule.iso (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) (a • z)) = algebraMap S T a •
    topLocEquiv k S T x d ((IsLocalizedModule.iso (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) z)
  have h1 : (IsLocalizedModule.iso (Submonoid.powers x)
      (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) (a • z) = a • (IsLocalizedModule.iso
      (Submonoid.powers x) (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)) z := map_smul _ a z
  rw [h1, ← algebraMap_smul T a, map_smul]

end Iso

theorem piece_cast' {ι : Type*} {N : Type*} [AddCommGroup N] {𝒢 : ι → AddSubgroup N} {y : N}
    {a b : ι} (h : y ∈ 𝒢 a) (hab : a = b) : y ∈ 𝒢 b := hab ▸ h

section Graded

variable {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S]
  {T : Type w} [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  {x : S} [IsLocalization.Away x T] {d : ℕ}
  {ι : Type*} [AddCommGroup ι] {𝒮 : ι → AddSubgroup S} {𝒯 : ι → AddSubgroup T}
  [SetLike.GradedMonoid 𝒮]

/-- Lifting of the pieces of the top differentials, up to a power of `x` (`x` of degree `e0`). -/
theorem exists_topLoc_eq_deg {e0 : ι} (hx : x ∈ 𝒮 e0)
    (hlift : ∀ n, ∀ b' ∈ 𝒯 n, ∃ (N : ℕ) (b : S), b ∈ 𝒮 (n + N • e0) ∧
      algebraMap S T b = algebraMap S T x ^ N * b')
    {n : ι} {y' : ⋀[T]^d Ω[T⁄k]} (hy' : y' ∈ kaehlerTopPiece k 𝒯 d n) :
    ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d (n + N • e0) ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y' := by
  classical
  have hxpow : ∀ N : ℕ, x ^ N ∈ 𝒮 (N • e0) := fun N => SetLike.pow_mem_graded N hx
  have hpow : ∀ (N : ℕ) {m : ι} {y : ⋀[S]^d Ω[S⁄k]}, y ∈ kaehlerTopPiece k 𝒮 d m →
      x ^ N • y ∈ kaehlerTopPiece k 𝒮 d (N • e0 + m) := fun N m y hy =>
    RationalOmega2.kaehlerTopPieceSmul k S ι (AddSubgroup S) 𝒮 d (N • e0) m (x ^ N) (hxpow N) y hy
  refine AddSubgroup.closure_induction
    (p := fun y' _ => ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d (n + N • e0) ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y') ?_ ?_ ?_ ?_ hy'
  · rintro y' ⟨q, a', e, b', ha', hb', hq, rfl⟩
    obtain ⟨N₀, a, ha, ea⟩ := hlift q a' ha'
    have hb := fun j => hlift (e j) (b' j) (hb' j)
    choose Nb b hb eb using hb
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j, Nb j ≤ K :=
      ⟨Finset.univ.sup Nb, fun j => Finset.le_sup (Finset.mem_univ j)⟩
    let c : Fin d → S := fun j => x ^ (K - Nb j) * b j
    have hc : ∀ j, c j ∈ 𝒮 (e j + K • e0) := fun j => by
      have h1 := SetLike.mul_mem_graded (hxpow (K - Nb j)) (hb j)
      refine piece_cast' h1 ?_
      have h2 : K • e0 = (K - Nb j) • e0 + Nb j • e0 := by
        rw [← add_smul, Nat.sub_add_cancel (hK j)]
      rw [h2]; abel
    have ec : ∀ j, algebraMap S T (c j) = algebraMap S T x ^ K * b' j := fun j => by
      change algebraMap S T (x ^ (K - Nb j) * b j) = _
      rw [map_mul, eb, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK j)]
    set X : T := algebraMap S T x with hX
    let v : Fin d → Ω[S⁄k] := fun j => x • D k S (c j) + (-(K : ℤ) • c j) • D k S x
    have hv : ∀ j, ∃ u u' : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e j + (K + 1) • e0) u ∧
        IsElemForm (k := k) 𝒮 (e j + (K + 1) • e0) u' ∧ v j = u + u' := fun j =>
      ⟨_, _, ⟨x, c j, e0, e j + K • e0, hx, hc j, by rw [add_smul, one_smul]; abel, rfl⟩,
        ⟨-(K : ℤ) • c j, x, e j + K • e0, e0, zsmul_mem (hc j) _, hx,
          by rw [add_smul, one_smul]; abel, rfl⟩, rfl⟩
    have hmem := smul_ιMulti_elem_add_mem (k := k) ha (fun j => e j + (K + 1) • e0) v hv
    refine ⟨N₀ + d * (K + 1), _, piece_cast' hmem ?_, ?_⟩
    · have h5 : (N₀ + d * (K + 1)) • e0 = N₀ • e0 + d • ((K + 1) • e0) := by
        rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h5, ← hq]
      abel
    have ev : ∀ j, KaehlerDifferential.map k k S T (v j) = X ^ (K + 1) • D k T (b' j) := fun j => by
      change KaehlerDifferential.map k k S T
        (x • D k S (c j) + (-(K : ℤ) • c j) • D k S x) = _
      have e1 : ∀ (s : S) (ω : Ω[T⁄k]), s • ω = algebraMap S T s • ω := fun s ω =>
        (algebraMap_smul T s ω).symm
      rw [map_add, map_smul, map_smul, map_D, map_D, e1, e1, map_zsmul, ec, ← hX]
      exact smul_D_pow_mul k T X (b' j) K
    rw [topLoc_smul, topLoc_ιMulti_map, ea]
    have e3 : (fun j => KaehlerDifferential.map k k S T (v j)) =
        fun j => X ^ (K + 1) • D k T (b' j) := funext ev
    rw [e3, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_smul, smul_smul, ← pow_mul]
    congr 1
    ring
  · exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  · rintro a b _ _ ⟨N₁, y₁, hy₁, e₁⟩ ⟨N₂, y₂, hy₂, e₂⟩
    refine ⟨N₁ + N₂, x ^ N₂ • y₁ + x ^ N₁ • y₂,
      add_mem (piece_cast' (hpow N₂ hy₁) (by rw [add_smul]; abel))
        (piece_cast' (hpow N₁ hy₂) (by rw [add_smul]; abel)), ?_⟩
    rw [map_add, topLoc_smul, topLoc_smul, e₁, e₂, map_pow, map_pow, smul_add, smul_smul,
      smul_smul, pow_add, mul_comm]
  · rintro a _ ⟨N, y, hy, e₁⟩
    exact ⟨N, -y, neg_mem hy, by rw [map_neg, e₁, smul_neg]⟩

variable [SetLike.GradedMonoid 𝒯]

/-- The pieces correspond under `topLocIso`. -/
theorem topLocIso_mem_piece_iff {e0 : ι} (hx : x ∈ 𝒮 e0)
    (h𝒮 : ∀ n, ∀ a ∈ 𝒮 n, algebraMap S T a ∈ 𝒯 n)
    (hlift : ∀ n, ∀ b' ∈ 𝒯 n, ∃ (N : ℕ) (b : S), b ∈ 𝒮 (n + N • e0) ∧
      algebraMap S T b = algebraMap S T x ^ N * b')
    (u : T) (hu : u ∈ 𝒯 (-e0)) (hux : u * algebraMap S T x = 1) (n : ι)
    (z : LocalizedModule (Submonoid.powers x) (⋀[S]^d Ω[S⁄k])) :
    z ∈ AddSubgroup.closure {z | ∃ (j : ℕ) (η : ⋀[S]^d Ω[S⁄k]),
        η ∈ kaehlerTopPiece k 𝒮 d (n + j • e0) ∧
        x ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers x) (⋀[S]^d Ω[S⁄k]) η} ↔
      topLocIso k S T x d z ∈ kaehlerTopPiece k 𝒯 d n := by
  constructor
  · intro hz
    refine AddSubgroup.closure_induction
      (p := fun z _ => topLocIso k S T x d z ∈ kaehlerTopPiece k 𝒯 d n) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨j, η, hη, e⟩
      have h1 : algebraMap S T x ^ j • topLocIso k S T x d z = topLoc k S T x d η := by
        rw [← topLocIso_mk, ← e, ← map_pow, topLocIso_smul]
      have h2 : topLocIso k S T x d z = u ^ j • topLoc k S T x d η := by
        rw [← h1, smul_smul, ← mul_pow, hux, one_pow, one_smul]
      rw [h2]
      have h3 := RationalOmega2.kaehlerTopPieceSmul k T ι (AddSubgroup T) 𝒯 d (j • (-e0))
        (n + j • e0) (u ^ j) (SetLike.pow_mem_graded j hu) _
        (topLoc_mem_piece (x := x) h𝒮 hη)
      exact piece_cast' h3 (by rw [smul_neg]; abel)
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact add_mem ha hb
    · intro a _ ha
      rw [map_neg]; exact neg_mem ha
  · intro hz
    obtain ⟨N, y, hy, e⟩ := exists_topLoc_eq_deg hx hlift hz
    refine AddSubgroup.subset_closure ⟨N, y, hy, ?_⟩
    apply (topLocIso_bijective k S T x d).injective
    rw [topLocIso_mk, e, ← map_pow, topLocIso_smul]

end Graded

section Natural

variable (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S]
  (T : Type w) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  (T' : Type w) [CommRing T'] [Algebra k T'] [Algebra S T'] [IsScalarTower k S T']
  (x x' : S) [IsLocalization.Away x T] [IsLocalization.Away x' T'] (d : ℕ)

/-- Naturality of `topLocIso` for two localisations `T`, `T'` of `S` (away from `x`, `x'`) and a
map `f : T → T'` over `S`, with respect to a map `ρ` of the localised modules which is
`S`-linear and the identity on the images of `⋀^d Ω_{S/k}`. -/
theorem topLocIso_natural (f : T →ₐ[k] T') (hf : ∀ a : S, f (algebraMap S T a) = algebraMap S T' a)
    (ρ : LocalizedModule (Submonoid.powers x) (⋀[S]^d Ω[S⁄k]) →+
      LocalizedModule (Submonoid.powers x') (⋀[S]^d Ω[S⁄k]))
    (hρs : ∀ (a : S) z, ρ (a • z) = a • ρ z)
    (hρ : ∀ m, ρ (LocalizedModule.mkLinearMap (Submonoid.powers x) _ m) =
      LocalizedModule.mkLinearMap (Submonoid.powers x') _ m)
    (z : LocalizedModule (Submonoid.powers x) (⋀[S]^d Ω[S⁄k])) :
    formPull k f d (topLocIso k S T x d z) = topLocIso k S T' x' d (ρ z) := by
  have hmk : ∀ m : ⋀[S]^d Ω[S⁄k], formPull k f d (topLoc k S T x d m) = topLoc k S T' x' d m := by
    intro m
    refine top_induction k d
      (P := fun m => formPull k f d (topLoc k S T x d m) = topLoc k S T' x' d m) ?_ ?_ ?_ m
    · simp only [map_zero]
    · intro y y' hy hy'
      simp only [map_add, hy, hy']
    · intro a b
      rw [topLoc_smul_ιMulti, topLoc_smul_ιMulti, formPull_smul_ιMulti, hf]
      simp only [hf]
  induction z using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨_, j, rfl⟩ := s
    have hu : IsUnit (algebraMap S T x ^ j) :=
      (IsLocalization.Away.algebraMap_isUnit (S := T) x).pow j
    have e0 : (x ^ j) • LocalizedModule.mk m (⟨x ^ j, j, rfl⟩ : Submonoid.powers x) =
        LocalizedModule.mkLinearMap (Submonoid.powers x) _ m := by
      rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp only [one_smul]; rfl⟩
    have h1 : f (algebraMap S T x ^ j) • formPull k f d (topLocIso k S T x d
        (LocalizedModule.mk m (⟨x ^ j, j, rfl⟩ : Submonoid.powers x))) =
        f (algebraMap S T x ^ j) • topLocIso k S T' x' d (ρ (LocalizedModule.mk m
          (⟨x ^ j, j, rfl⟩ : Submonoid.powers x))) := by
      rw [← formPull_smul, ← map_pow, ← topLocIso_smul, e0, topLocIso_mk, hmk, hf,
        ← topLocIso_smul, ← hρs, e0, hρ, topLocIso_mk]
    exact ((hu.map f).smul_left_cancel).mp h1

end Natural

end

end QHKernels.RationalOmega5

end
