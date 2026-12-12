module

/-
TopForms/StepRoot/StepKTop.lean — top differentials and localisation at one element, for an abstract
localisation `T` of `S` away from `x` (not only `Localization.Away x`), as a semilinear additive
map `topLoc : ⋀^d Ω_{S/k} → ⋀^d Ω_{T/k}`, with its kernel and its effect on the graded pieces.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `topLoc_smul_ιMulti`, `topLoc_smul`: `a · db_1 ∧ … ∧ db_d ↦ a · db_1 ∧ … ∧ db_d`, semilinear.
* `topLoc_eq_zero`: the kernel is `x`-power torsion.
* `topLoc_mem_piece`: the pieces are preserved when `S → T` preserves the pieces of the rings.
* `exists_topLoc_eq`: for `x` of degree `0`, if every homogeneous element of `T` becomes the
  image of a homogeneous element of `S` of the same degree after multiplication by a power of
  `x`, the same holds for the pieces of the top differentials
  (`d(b / x^N) = x^{-N-1} (x db - N b dx)`).
-/
public import QHKernels.TopForms.ProjStart.StepAway
public import QHKernels.TopForms.StepRoot.StepKForms

@[expose] public section

namespace QHKernels.RationalOmega4

open TensorProduct KaehlerDifferential
open QHKernels.Spec QHKernels.RationalOmega3

universe u v w

section

variable (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S]
  (T : Type w) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  (x : S) [IsLocalization.Away x T] (d : ℕ)

/-- `T ⊗_S ⋀^d Ω_{S/k} ≃ ⋀^d Ω_{T/k}` for a localisation `T` of `S` away from `x`. -/
noncomputable def topLocEquiv : T ⊗[S] (⋀[S]^d Ω[S⁄k]) ≃ₗ[T] ⋀[T]^d Ω[T⁄k] :=
  haveI : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers x)
  (exteriorPower.baseChangeEquiv S Ω[S⁄k] T d).trans
    (extPowCongr d (tensorKaehlerEquivOfFormallyEtale k S T))

/-- `⋀^d Ω_{S/k} → ⋀^d Ω_{T/k}`, `a · db_1 ∧ … ∧ db_d ↦ a · db_1 ∧ … ∧ db_d`. -/
noncomputable def topLoc : ⋀[S]^d Ω[S⁄k] →+ ⋀[T]^d Ω[T⁄k] :=
  (topLocEquiv k S T x d).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1).toAddMonoidHom

theorem topLoc_apply (y : ⋀[S]^d Ω[S⁄k]) :
    topLoc k S T x d y = topLocEquiv k S T x d (1 ⊗ₜ[S] y) := rfl

theorem topLoc_smul (a : S) (y : ⋀[S]^d Ω[S⁄k]) :
    topLoc k S T x d (a • y) = algebraMap S T a • topLoc k S T x d y := by
  rw [topLoc_apply, topLoc_apply, ← map_smul, TensorProduct.tmul_smul, algebraMap_smul]

theorem topLoc_ιMulti_map (v : Fin d → Ω[S⁄k]) :
    topLoc k S T x d (exteriorPower.ιMulti S d v) =
      exteriorPower.ιMulti T d (fun j => KaehlerDifferential.map k k S T (v j)) := by
  have : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers x)
  rw [topLoc_apply, topLocEquiv, LinearEquiv.trans_apply,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, extPowCongr_ιMulti]
  congr 1
  funext j
  rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]

theorem topLoc_ιMulti (b : Fin d → S) :
    topLoc k S T x d (exteriorPower.ιMulti S d (fun j => D k S (b j))) =
      exteriorPower.ιMulti T d (fun j => D k T (algebraMap S T (b j))) := by
  rw [topLoc_ιMulti_map]
  congr 1
  funext j
  rw [map_D]

theorem topLoc_smul_ιMulti (a : S) (b : Fin d → S) :
    topLoc k S T x d (a • exteriorPower.ιMulti S d (fun j => D k S (b j))) =
      algebraMap S T a • exteriorPower.ιMulti T d (fun j => D k T (algebraMap S T (b j))) := by
  rw [topLoc_smul, topLoc_ιMulti]

omit [IsScalarTower k S T] [IsLocalization.Away x T] in
/-- `X d(X^K b) - K X^K b dX = X^{K+1} db`. -/
theorem smul_D_pow_mul (X b : T) (K : ℕ) :
    X • D k T (X ^ K * b) + (-(K : ℤ) • (X ^ K * b)) • D k T X = X ^ (K + 1) • D k T b := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, zsmul_eq_mul, Int.cast_neg, Int.cast_natCast,
    ← Nat.cast_smul_eq_nsmul T K (X ^ (K - 1) • D k T X)]
  cases K with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    module

/-- The kernel of `topLoc` is `x`-power torsion. -/
theorem topLoc_eq_zero {y : ⋀[S]^d Ω[S⁄k]} (hy : topLoc k S T x d y = 0) :
    ∃ N : ℕ, x ^ N • y = 0 := by
  rw [topLoc_apply, LinearEquiv.map_eq_zero_iff] at hy
  have h1 : TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1 y = 0 := hy
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1)).mp h1
  exact ⟨N, hN⟩

end

section Graded

variable {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S]
  {T : Type w} [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  {x : S} [IsLocalization.Away x T] {d : ℕ}
  {ι : Type*} [AddCommMonoid ι] {𝒮 : ι → AddSubgroup S} {𝒯 : ι → AddSubgroup T}

theorem topLoc_mem_piece (h𝒮 : ∀ n, ∀ a ∈ 𝒮 n, algebraMap S T a ∈ 𝒯 n) {n : ι}
    {y : ⋀[S]^d Ω[S⁄k]} (hy : y ∈ kaehlerTopPiece k 𝒮 d n) :
    topLoc k S T x d y ∈ kaehlerTopPiece k 𝒯 d n := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => topLoc k S T x d y ∈ kaehlerTopPiece k 𝒯 d n) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
    rw [topLoc_smul_ιMulti]
    exact AddSubgroup.subset_closure ⟨q, _, e, _, h𝒮 _ _ ha, fun j => h𝒮 _ _ (hb j), hq, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]; exact neg_mem ha

variable [SetLike.GradedMonoid 𝒮]

/-- Lifting of the pieces of the top differentials, up to a power of `x`; see the header. -/
theorem exists_topLoc_eq (hx : x ∈ 𝒮 0)
    (hlift : ∀ n, ∀ b' ∈ 𝒯 n, ∃ (N : ℕ) (b : S), b ∈ 𝒮 n ∧
      algebraMap S T b = algebraMap S T x ^ N * b')
    {n : ι} {y' : ⋀[T]^d Ω[T⁄k]} (hy' : y' ∈ kaehlerTopPiece k 𝒯 d n) :
    ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d n ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y' := by
  classical
  have hxpow : ∀ N : ℕ, x ^ N ∈ 𝒮 0 := fun N => by
    have := SetLike.pow_mem_graded N hx
    rwa [smul_zero] at this
  have hpow : ∀ (N : ℕ) {m : ι} {y : ⋀[S]^d Ω[S⁄k]}, y ∈ kaehlerTopPiece k 𝒮 d m →
      x ^ N • y ∈ kaehlerTopPiece k 𝒮 d m := fun N m y hy => by
    have := RationalOmega2.kaehlerTopPieceSmul k S ι (AddSubgroup S) 𝒮 d 0 m (x ^ N) (hxpow N) y hy
    rwa [zero_add] at this
  refine AddSubgroup.closure_induction
    (p := fun y' _ => ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d n ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y') ?_ ?_ ?_ ?_ hy'
  · rintro y' ⟨q, a', e, b', ha', hb', hq, rfl⟩
    -- a common exponent for `a'` and the `b' j`
    obtain ⟨N₀, a, ha, ea⟩ := hlift q a' ha'
    have hb := fun j => hlift (e j) (b' j) (hb' j)
    choose Nb b hb eb using hb
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j, Nb j ≤ K :=
      ⟨Finset.univ.sup Nb, fun j => Finset.le_sup (Finset.mem_univ j)⟩
    let c : Fin d → S := fun j => x ^ (K - Nb j) * b j
    have hc : ∀ j, c j ∈ 𝒮 (e j) := fun j => by
      have := SetLike.mul_mem_graded (hxpow (K - Nb j)) (hb j)
      rwa [zero_add] at this
    have ec : ∀ j, algebraMap S T (c j) = algebraMap S T x ^ K * b' j := fun j => by
      change algebraMap S T (x ^ (K - Nb j) * b j) = _
      rw [map_mul, eb, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK j)]
    set X : T := algebraMap S T x with hX
    -- the one-forms `x dc_j - K c_j dx`
    let v : Fin d → Ω[S⁄k] := fun j => x • D k S (c j) + (-(K : ℤ) • c j) • D k S x
    have hv : ∀ j, ∃ u u' : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e j) u ∧
        IsElemForm (k := k) 𝒮 (e j) u' ∧ v j = u + u' := fun j =>
      ⟨_, _, ⟨x, c j, 0, e j, hx, hc j, zero_add _, rfl⟩,
        ⟨-(K : ℤ) • c j, x, e j, 0, zsmul_mem (hc j) _, hx, add_zero _, rfl⟩, rfl⟩
    have hmem := smul_ιMulti_elem_add_mem (k := k) ha e v hv
    rw [hq] at hmem
    refine ⟨N₀ + d * (K + 1), _, hmem, ?_⟩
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
    refine ⟨N₁ + N₂, x ^ N₂ • y₁ + x ^ N₁ • y₂, add_mem (hpow N₂ hy₁) (hpow N₁ hy₂), ?_⟩
    rw [map_add, topLoc_smul, topLoc_smul, e₁, e₂, map_pow, map_pow, smul_add, smul_smul,
      smul_smul, pow_add, mul_comm]
  · rintro a _ ⟨N, y, hy, e₁⟩
    exact ⟨N, -y, neg_mem hy, by rw [map_neg, e₁, smul_neg]⟩

end Graded

end QHKernels.RationalOmega4

end
