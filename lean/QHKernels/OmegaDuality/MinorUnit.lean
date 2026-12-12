module

/-
OmegaDuality/MinorUnit.lean — if a `c × n` matrix `V` over a commutative ring has a right inverse
(`V C = 1`), then the bordered minors `det (V ; e_{φ 0}, …, e_{φ (D-1)})`, `n ≃ Fin c ⊕ Fin D`,
generate the unit ideal.  Proof: modulo a maximal ideal the rows of `V` are linearly independent
and are completed to a basis by a basis of the kernel of `u ↦ u C`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.Minor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace QHKernels.OmegaDuality

/-- Over a field: rows with a right inverse are completed to an invertible matrix. -/
theorem exists_detSum_ne_zero {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {c D : ℕ} (e : Fin c ⊕ Fin D ≃ n) (V : Fin c → n → K) (C : n → Fin c → K)
    (hVC : ∀ j j', ∑ i, V j i * C i j' = if j = j' then 1 else 0) :
    ∃ W : Fin D → n → K, detSum e V W ≠ 0 := by
  classical
  let Γ : (n → K) →ₗ[K] (Fin c → K) :=
    { toFun := fun u j' => ∑ i, u i * C i j'
      map_add' := by
        intro u u'
        ext j'
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        ext j'
        simp [Finset.mul_sum, mul_assoc] }
  have hΓV : ∀ j, Γ (V j) = Pi.single j 1 := by
    intro j
    ext j'
    change ∑ i, V j i * C i j' = _
    rw [hVC, Pi.single_apply]
    simp [eq_comm]
  have hsurj : Function.Surjective Γ := fun b => ⟨∑ j, b j • V j, by
    rw [map_sum]
    simp only [map_smul, hΓV]
    ext j'
    simp [Pi.single_apply]⟩
  have hfin : Module.finrank K (LinearMap.ker Γ) = D := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Γ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, ← Fintype.card_congr e, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at h1
    omega
  let B := Module.finBasisOfFinrankEq K (LinearMap.ker Γ) hfin
  refine ⟨fun j => (B j : n → K), ?_⟩
  have hli : LinearIndependent K (Sum.elim V fun j => (B j : n → K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have hΓ := congrArg Γ hg
    rw [map_add, map_sum, map_sum, map_zero] at hΓ
    simp only [map_smul, hΓV, LinearMap.mem_ker.mp (B _).2, smul_zero, Finset.sum_const_zero,
      add_zero] at hΓ
    have hl : ∀ j, g (Sum.inl j) = 0 := fun j => by
      simpa [Pi.single_apply] using congrFun hΓ j
    simp only [hl, zero_smul, Finset.sum_const_zero, zero_add] at hg
    have hB : ∑ j, g (Sum.inr j) • B j = 0 := Subtype.ext (by simpa using hg)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => g (Sum.inr j)) hB
    rintro (j | j)
    · exact hl j
    · exact hr j
  have hrow : LinearIndependent K
      (Matrix.of fun i : n => Sum.elim V (fun j => (B j : n → K)) (e.symm i)).row :=
    hli.comp e.symm e.symm.injective
  rw [detSum_apply, detAlt_apply]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

section

variable {S : Type*} [CommRing S] {n : Type*} [Fintype n] [DecidableEq n] {c D : ℕ}
  (e : Fin c ⊕ Fin D ≃ n) (V : Fin c → n → S)

/-- Every value of `w ↦ det (V ; w)` lies in the ideal of the bordered minors. -/
theorem detSum_mem_span_bminor (w : Fin D → n → S) :
    detSum e V w ∈ Ideal.span (Set.range (bminor e V)) := by
  classical
  have hw : w = fun j => ∑ l, w j l • (Pi.single l 1 : n → S) := by
    ext j l'
    simp [Pi.single_apply]
  rw [hw, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine sum_mem fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ _ (Ideal.subset_span ⟨r, rfl⟩)

/-- The bordered minors of a matrix with a right inverse generate the unit ideal. -/
theorem span_bminor_eq_top (C : n → Fin c → S)
    (hVC : ∀ j j', ∑ i, V j i * C i j' = if j = j' then 1 else 0) :
    Ideal.span (Set.range (bminor e V)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ := Ideal.Quotient.field 𝔪
  obtain ⟨W', hW'⟩ := exists_detSum_ne_zero e (fun j i => Ideal.Quotient.mk 𝔪 (V j i))
    (fun i j => Ideal.Quotient.mk 𝔪 (C i j)) (fun j j' => by
      simp only [← map_mul, ← map_sum, hVC]
      split_ifs <;> simp)
  choose W hW using fun j i => Ideal.Quotient.mk_surjective (W' j i)
  apply hW'
  have h1 : detSum e (fun j i => Ideal.Quotient.mk 𝔪 (V j i)) W' =
      Ideal.Quotient.mk 𝔪 (detSum e V W) := by
    rw [detSum_apply, detAlt_apply, detSum_apply, detAlt_apply, RingHom.map_det]
    refine congrArg Matrix.det ?_
    ext r l
    change Sum.elim (fun j i => Ideal.Quotient.mk 𝔪 (V j i)) W' (e.symm r) l =
      Ideal.Quotient.mk 𝔪 (Sum.elim V W (e.symm r) l)
    rcases e.symm r with j | j
    · rfl
    · exact (hW j l).symm
  rw [h1, Ideal.Quotient.eq_zero_iff_mem]
  exact hle (detSum_mem_span_bminor e V W)

end

end QHKernels.OmegaDuality

end
