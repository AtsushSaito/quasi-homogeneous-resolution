module

/-
Bridge/Bridge.lean — `Spec.OmegaCechDuality` (the bridge (A) of Spec/OmegaDuality.lean):
for a graded ring `R` and `ρ : ⋀^D Ω_{R/k} → R` of shift `a` that is an isomorphism after inverting
each `f j`, the degree-`n` Čech complex of `⋀^D Ω_{R/k}` is exact at a position `p ≥ 2` iff the
degree-`(n + a)` Čech complex of `R` is.  Proof: `locCechTwistIff` (TopForms/Hypersurface/Twist.lean); the
homogeneous preimages it needs are components of arbitrary preimages (`kaehlerTopPieceSpan`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.OmegaDuality
public import QHKernels.TopForms.Hypersurface.Twist
public import QHKernels.TopForms.Chain.TopPiece

@[expose] public section

namespace QHKernels.OmegaDuality

open QHKernels.Spec QHKernels.RationalO QHKernels.RationalOmega

universe u v

section

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (D : ℕ)

omit [GradedAlgebra 𝒜] in
theorem mem_kaehlerTopPieceInt_natCast {m : ℕ} {y : ⋀[R]^D Ω[R⁄k]} :
    y ∈ kaehlerTopPieceInt k 𝒜 D (m : ℤ) ↔ y ∈ kaehlerTopPiece k 𝒜 D m := by
  simp [kaehlerTopPieceInt]

/-- `R_e · (⋀^D Ω)_n ⊆ (⋀^D Ω)_{n + e}` for the ℤ-indexed pieces. -/
theorem kaehlerTopPieceInt_smul {x : R} {e : ℕ} (hx : x ∈ 𝒜 e) (n : ℤ) (y : ⋀[R]^D Ω[R⁄k])
    (hy : y ∈ kaehlerTopPieceInt k 𝒜 D n) : x • y ∈ kaehlerTopPieceInt k 𝒜 D (n + e) := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : y = 0 := by
      simpa [kaehlerTopPieceInt, not_le.mpr hn] using hy
    rw [h0, smul_zero]
    exact zero_mem _
  · lift n to ℕ using hn
    rw [mem_kaehlerTopPieceInt_natCast] at hy
    have h := RationalOmega2.kaehlerTopPieceSmul k R ℕ (Submodule k R) 𝒜 D e n x hx y hy
    have e1 : ((n : ℤ) + e) = ((e + n : ℕ) : ℤ) := by push_cast; ring
    rw [e1, mem_kaehlerTopPieceInt_natCast]
    exact h

variable {D} {a : ℤ} (ρ : ⋀[R]^D Ω[R⁄k] →ₗ[R] R)

/-- The component of degree `i + a` of `ρ y` is `ρ` of an element of degree `i`. -/
theorem exists_piece_preimage
    (hdeg : ∀ n : ℤ, ∀ y ∈ kaehlerTopPieceInt k 𝒜 D n, ρ y ∈ natPieceInt 𝒜 (n + a))
    (y : ⋀[R]^D Ω[R⁄k]) (i : ℤ) (t : ℕ) (ht : i + a = t) :
    ∃ y' ∈ kaehlerTopPieceInt k 𝒜 D i, ρ y' = GradedRing.proj 𝒜 t (ρ y) := by
  classical
  have hy : y ∈ ⨆ m, kaehlerTopPiece k 𝒜 D m := by
    rw [RationalOmega2.kaehlerTopPieceSpan k R ℕ (Submodule k R) 𝒜 D]
    trivial
  refine AddSubgroup.iSup_induction (C := fun y => ∃ y' ∈ kaehlerTopPieceInt k 𝒜 D i,
    ρ y' = GradedRing.proj 𝒜 t (ρ y)) _ hy ?_ ?_ ?_
  · intro m y hy
    have hy' : y ∈ kaehlerTopPieceInt k 𝒜 D (m : ℤ) :=
      (mem_kaehlerTopPieceInt_natCast 𝒜 D).mpr hy
    have h1 := hdeg m y hy'
    by_cases hm : (m : ℤ) = i
    · subst hm
      rw [ht, mem_natPieceInt_natCast] at h1
      refine ⟨y, hy', ?_⟩
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 h1]
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      rcases lt_or_ge ((m : ℤ) + a) 0 with hneg | hpos
      · rw [eq_zero_of_mem_natPieceInt_neg 𝒜 hneg h1, map_zero]
      · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hpos
        rw [hs, mem_natPieceInt_natCast] at h1
        have hst : s ≠ t := by omega
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 h1 hst]
  · exact ⟨0, zero_mem _, by simp⟩
  · rintro y₁ y₂ ⟨z₁, hz₁, e₁⟩ ⟨z₂, hz₂, e₂⟩
    exact ⟨z₁ + z₂, add_mem hz₁ hz₂, by rw [map_add, map_add, map_add, e₁, e₂]⟩

end

theorem omegaCechDuality : OmegaCechDuality.{u, v} := by
  intro k _ R _ _ 𝒜 _ D a ρ J _ f deg hf hdeg hker hcok n p hp
  refine locCechTwistIff R J f (⋀[R]^D Ω[R⁄k]) ρ (kaehlerTopPieceInt k 𝒜 D) (natPieceInt 𝒜)
    (fun j => (deg j : ℤ)) a (fun j n y hy => kaehlerTopPieceInt_smul 𝒜 D (hf j) n y hy) hker hdeg
    ?_ n p hp
  intro j n r hr
  rcases lt_or_ge (n + a) 0 with hneg | hpos
  · refine ⟨0, 0, zero_mem _, ?_⟩
    rw [eq_zero_of_mem_natPieceInt_neg 𝒜 hneg hr, map_zero, mul_zero]
  · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hpos
    rw [hs, mem_natPieceInt_natCast] at hr
    obtain ⟨m, y, hy⟩ := hcok j r
    have hmem : f j ^ m * r ∈ 𝒜 (m • deg j + s) :=
      SetLike.mul_mem_graded (SetLike.pow_mem_graded m (hf j)) hr
    obtain ⟨y', hy', e'⟩ := exists_piece_preimage 𝒜 ρ hdeg y (n + m * deg j) (m • deg j + s)
      (by rw [smul_eq_mul]; push_cast; linarith)
    refine ⟨m, y', hy', ?_⟩
    rw [e', hy, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]

end QHKernels.OmegaDuality

end
