module

/-
TopForms/StepFine/KOverTop.lean — lifting of the pieces of the top differentials along a
localisation `S → T = S[1/x]` when `x` is homogeneous of a non-zero degree: the generalisation
of `exists_topLoc_eq` of TopForms/StepRoot/StepKTop.lean (there `x` has degree `0`).  For
`stepKOver` (KOverMain.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `exists_topLoc_eq_shift`: `𝒮 : ι → AddSubgroup S` a graded monoid, `x ∈ 𝒮 ex`,
  `𝒯 : ι' → AddSubgroup T`, `f : ι →+ ι'` injective; if every non-zero `b' ∈ 𝒯 n'` satisfies
  `x^N b' = image of b`, `b ∈ 𝒮 (n + N • ex)`, `f n = n'`, then every `y'` of the piece of
  degree `f n` of `⋀^d Ω_{T/k}` satisfies `x^N y' = topLoc y`, `y` in the piece of degree
  `n + N • ex` of `⋀^d Ω_{S/k}`.
-/
public import QHKernels.TopForms.StepRoot.StepKTop

@[expose] public section

namespace QHKernels.RationalOmega5

open TensorProduct KaehlerDifferential
open QHKernels.Spec QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u v w

variable {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S]
  {T : Type w} [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  {x : S} [IsLocalization.Away x T] {d : ℕ}
  {ι : Type*} [AddCommGroup ι] {ι' : Type*} [AddCommGroup ι']
  {𝒮 : ι → AddSubgroup S} {𝒯 : ι' → AddSubgroup T} [SetLike.GradedMonoid 𝒮]

/-- Lifting of the pieces of the top differentials, up to a power of `x`; see the header. -/
theorem exists_topLoc_eq_shift (f : ι →+ ι') (hf : Function.Injective f) {ex : ι}
    (hx : x ∈ 𝒮 ex)
    (hlift : ∀ n', ∀ b' ∈ 𝒯 n', b' ≠ 0 → ∃ (n : ι) (N : ℕ) (b : S), f n = n' ∧
      b ∈ 𝒮 (n + N • ex) ∧ algebraMap S T b = algebraMap S T x ^ N * b')
    {n : ι} {y' : ⋀[T]^d Ω[T⁄k]} (hy' : y' ∈ kaehlerTopPiece k 𝒯 d (f n)) :
    ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d (n + N • ex) ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y' := by
  classical
  have hxpow : ∀ N : ℕ, x ^ N ∈ 𝒮 (N • ex) := fun N => SetLike.pow_mem_graded N hx
  have hpow : ∀ (N : ℕ) {m : ι} {y : ⋀[S]^d Ω[S⁄k]}, y ∈ kaehlerTopPiece k 𝒮 d m →
      x ^ N • y ∈ kaehlerTopPiece k 𝒮 d (N • ex + m) := fun N m y hy =>
    RationalOmega2.kaehlerTopPieceSmul k S ι (AddSubgroup S) 𝒮 d (N • ex) m (x ^ N) (hxpow N) y hy
  refine AddSubgroup.closure_induction
    (p := fun y' _ => ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), y ∈ kaehlerTopPiece k 𝒮 d (n + N • ex) ∧
      topLoc k S T x d y = algebraMap S T x ^ N • y') ?_ ?_ ?_ ?_ hy'
  · rintro y' ⟨q, a', e, b', ha', hb', hq, rfl⟩
    by_cases hzero : a' = 0 ∨ ∃ j, b' j = 0
    · refine ⟨0, 0, zero_mem _, ?_⟩
      rw [map_zero]
      rcases hzero with h | ⟨j, hj⟩
      · rw [h, zero_smul, smul_zero]
      · rw [AlternatingMap.map_coord_zero _ j (by rw [hj, map_zero]), smul_zero, smul_zero]
    have ha0 : a' ≠ 0 := fun h => hzero (Or.inl h)
    have hb0 : ∀ j, b' j ≠ 0 := fun j h => hzero (Or.inr ⟨j, h⟩)
    -- a common exponent for `a'` and the `b' j`
    obtain ⟨q₀, N₀, a, hq₀, ha, ea⟩ := hlift q a' ha' ha0
    have hb := fun j => hlift (e j) (b' j) (hb' j) (hb0 j)
    choose e₀ Nb b he₀ hb eb using hb
    have hn : q₀ + ∑ j, e₀ j = n := hf (by
      rw [map_add, map_sum, hq₀, ← hq]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => he₀ j))
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j, Nb j ≤ K :=
      ⟨Finset.univ.sup Nb, fun j => Finset.le_sup (Finset.mem_univ j)⟩
    let c : Fin d → S := fun j => x ^ (K - Nb j) * b j
    have hc : ∀ j, c j ∈ 𝒮 (e₀ j + K • ex) := fun j => by
      have h1 := SetLike.mul_mem_graded (hxpow (K - Nb j)) (hb j)
      have h2 : (K - Nb j) • ex + (e₀ j + Nb j • ex) = e₀ j + K • ex := by
        obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (hK j)
        rw [hD, Nat.add_sub_cancel_left]
        module
      rwa [h2] at h1
    have ec : ∀ j, algebraMap S T (c j) = algebraMap S T x ^ K * b' j := fun j => by
      change algebraMap S T (x ^ (K - Nb j) * b j) = _
      rw [map_mul, eb, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK j)]
    set X : T := algebraMap S T x with hX
    -- the one-forms `x dc_j - K c_j dx`
    let v : Fin d → Ω[S⁄k] := fun j => x • D k S (c j) + (-(K : ℤ) • c j) • D k S x
    have hv : ∀ j, ∃ u u' : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e₀ j + (K + 1) • ex) u ∧
        IsElemForm (k := k) 𝒮 (e₀ j + (K + 1) • ex) u' ∧ v j = u + u' := fun j =>
      ⟨_, _, ⟨x, c j, ex, e₀ j + K • ex, hx, hc j, by module, rfl⟩,
        ⟨-(K : ℤ) • c j, x, e₀ j + K • ex, ex, zsmul_mem (hc j) _, hx, by module, rfl⟩, rfl⟩
    have hmem := smul_ιMulti_elem_add_mem (k := k) ha (fun j => e₀ j + (K + 1) • ex) v hv
    have hdeg : q₀ + N₀ • ex + ∑ j : Fin d, (e₀ j + (K + 1) • ex) =
        n + (N₀ + d * (K + 1)) • ex := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hn,
        smul_smul]
      module
    rw [hdeg] at hmem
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
    refine ⟨N₁ + N₂, x ^ N₂ • y₁ + x ^ N₁ • y₂, add_mem ?_ ?_, ?_⟩
    · have := hpow N₂ hy₁
      rwa [show N₂ • ex + (n + N₁ • ex) = n + (N₁ + N₂) • ex by module] at this
    · have := hpow N₁ hy₂
      rwa [show N₁ • ex + (n + N₂ • ex) = n + (N₁ + N₂) • ex by module] at this
    · rw [map_add, topLoc_smul, topLoc_smul, e₁, e₂, map_pow, map_pow, smul_add, smul_smul,
        smul_smul, pow_add, mul_comm]
  · rintro a _ ⟨N, y, hy, e₁⟩
    exact ⟨N, -y, neg_mem hy, by rw [map_neg, e₁, smul_neg]⟩

end QHKernels.RationalOmega5

end
