module

/-
TopForms/StepFine/GBridge.lean — comparison of the `ℤ`-indexed pieces `Spec.locCechPiece` with the
pieces `Spec.locCechPieceG` indexed by a commutative group.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `locCechPiece_eq_locCechPieceG`: for the index group `ℤ` the two definitions agree.
* `locCechPiece_ray_eq_locCechPieceG`: for a family `𝒢 : ι → AddSubgroup M`, `χ : ι` and
  `m : J → ℕ`, the degree-`n` piece along the ray (`n : ℤ`) is the piece of degree `n • χ`.
* `locCechPiece_ray_zero_eq_locCechPieceG`: the case `n = 0`.
-/
public import QHKernels.Spec.RationalOmega5Step

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec

universe u v w

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]

/-- For the index group `ℤ` the pieces `locCechPiece` and `locCechPieceG` agree. -/
theorem locCechPiece_eq_locCechPieceG (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ) (n : ℤ)
    (σ : Finset J) : locCechPiece x M 𝒢 e n σ = locCechPieceG x M 𝒢 e n σ := by
  unfold locCechPiece locCechPieceG
  simp only [nsmul_eq_mul]

/-- The pieces along a ray: the degree-`n` piece for the family `n ↦ 𝒢 (n • χ)` and the integer
degrees `m j` is the piece of degree `n • χ` for `𝒢` and the degrees `m j • χ`. -/
theorem locCechPiece_ray_eq_locCechPieceG {ι : Type w} [AddCommGroup ι] (𝒢 : ι → AddSubgroup M)
    (χ : ι) (m : J → ℕ) (n : ℤ) (σ : Finset J) :
    locCechPiece x M (fun n : ℤ => 𝒢 (n • χ)) (fun j => (m j : ℤ)) n σ =
      locCechPieceG x M 𝒢 (fun j => m j • χ) (n • χ) σ := by
  have key : ∀ k : ℕ, (n + (k : ℤ) * ∑ i ∈ σ, (m i : ℤ)) • χ = n • χ + k • ∑ i ∈ σ, m i • χ := by
    intro k
    rw [add_smul, mul_smul, Finset.sum_smul, natCast_zsmul]
    simp only [natCast_zsmul]
  unfold locCechPiece locCechPieceG
  simp only [key]

/-- The case `n = 0` of `locCechPiece_ray_eq_locCechPieceG`. -/
theorem locCechPiece_ray_zero_eq_locCechPieceG {ι : Type w} [AddCommGroup ι]
    (𝒢 : ι → AddSubgroup M) (χ : ι) (m : J → ℕ) (σ : Finset J) :
    locCechPiece x M (fun n : ℤ => 𝒢 (n • χ)) (fun j => (m j : ℤ)) 0 σ =
      locCechPieceG x M 𝒢 (fun j => m j • χ) 0 σ := by
  rw [locCechPiece_ray_eq_locCechPieceG, zero_smul]

end QHKernels.RationalOmega5

end
