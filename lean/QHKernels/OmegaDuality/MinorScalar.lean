module

/-
OmegaDuality/MinorScalar.lean — a determinant-free way to check the Jacobian condition: if a
`c × n` matrix `V` over a commutative ring satisfies `V C = g · 1` for some `n × c` matrix `C`,
then a power of `g` lies in the ideal of the bordered minors of `V` (invert `g` and use
OmegaDuality/MinorUnit.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.MinorUnit
public import QHKernels.RationalOmega.Jacobian

@[expose] public section

namespace QHKernels.OmegaDuality

variable {S : Type*} [CommRing S] {n : Type*} [Fintype n] [DecidableEq n] {c D : ℕ}
  (e : Fin c ⊕ Fin D ≃ n)

/-- Bordered minors commute with ring homomorphisms. -/
theorem map_bminor {T : Type*} [CommRing T] (ψ : S →+* T) (V : Fin c → n → S) (φ : Fin D → n) :
    ψ (bminor e V φ) = bminor e (fun j i => ψ (V j i)) φ := by
  rw [bminor, bminor, detSum_apply, detAlt_apply, detSum_apply, detAlt_apply, RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext r l
  change ψ (Sum.elim V (fun j => Pi.single (φ j) (1 : S)) (e.symm r) l) =
    Sum.elim (fun j i => ψ (V j i)) (fun j => Pi.single (φ j) (1 : T)) (e.symm r) l
  rcases e.symm r with j | j
  · rfl
  · simp only [Sum.elim_inr, Pi.single_apply]
    split_ifs <;> simp

/-- If `V C = g · 1`, a power of `g` lies in the ideal of the bordered minors of `V`. -/
theorem exists_pow_mem_span_bminor (V : Fin c → n → S) (C : n → Fin c → S) (g : S)
    (hVC : ∀ j j', ∑ i, V j i * C i j' = if j = j' then g else 0) :
    ∃ m : ℕ, g ^ m ∈ Ideal.span (Set.range (bminor e V)) := by
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
  have htop := span_bminor_eq_top e
    (fun j i => algebraMap S (Localization.Away g) (V j i))
    (fun i j => algebraMap S (Localization.Away g) (C i j) * ↑u⁻¹) (fun j j' => by
      simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, hVC]
      split_ifs
      · rw [← hu, Units.mul_inv]
      · rw [map_zero, zero_mul])
  refine RationalOmega.exists_pow_mem_of_one_mem_map_away (S := Localization.Away g) _ _ ?_
  rw [Ideal.map_span, ← Set.range_comp]
  have hb : (algebraMap S (Localization.Away g)) ∘ bminor e V =
      bminor e (fun j i => algebraMap S (Localization.Away g) (V j i)) :=
    funext fun φ => map_bminor e _ V φ
  rw [hb, htop]
  trivial

end QHKernels.OmegaDuality

end
