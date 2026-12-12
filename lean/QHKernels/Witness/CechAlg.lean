module

/-
Witness/CechAlg.lean — non-vacuity witnesses for the statements of Spec/ProjCohAlg.lean.
Instances: `ℚ[x, y]` with the standard grading and the Čech complex on `x, y` (the projective
line); the embedding `ℚ[x, y] → ℚ[x, y, z]`; `ℚ[x, y]` bigraded by `ℤ × ℤ` with the ray
`χ = (1, 1)` (ray subring `ℚ[x y]`, from `RouteC.raySubringExists`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.ProjCohAlg
public import QHKernels.Resolution.Ray

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-- The weights `(1, 1)` of the standard grading of `ℚ[x, y]`. -/
def cechW2 : Fin 2 → ℕ := fun _ => 1

/-- The standard grading of `ℚ[x, y]`. -/
noncomputable abbrev cechP2Piece : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ cechW2

theorem cechP2X_mem (j : Fin 2) :
    (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) ∈ cechP2Piece ((fun _ => 1 : Fin 2 → ℕ) j) :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ cechW2 _ _).mpr
    (MvPolynomial.isWeightedHomogeneous_X ℚ cechW2 j)

/-- Witness for `Spec.AwayCechIffLocCech`: `ℚ[x, y]` with the standard grading, `F = (x, y)`,
position `p = 2` (the top position: `H^1(ℙ¹, O)`). -/
theorem awayCechIffLocCech :
    Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type) (_ : SetLike τ S)
      (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (J : Type) (_ : LinearOrder J)
      (F : J → S) (m : J → ℕ) (_ : ∀ j, F j ∈ ℬ (m j)) (_ : ℕ), True) :=
  ⟨⟨MvPolynomial (Fin 2) ℚ, inferInstance, Submodule ℚ (MvPolynomial (Fin 2) ℚ), inferInstance,
    inferInstance, cechP2Piece, MvPolynomial.weightedGradedAlgebra ℚ cechW2, Fin 2, inferInstance,
    MvPolynomial.X, fun _ => 1, cechP2X_mem, 2, trivial⟩⟩

/-- The embedding `ℚ[x, y] → ℚ[x, y, z]`. -/
noncomputable def cechEmb : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ)

/-- The images in `ℚ[x, y, z]` of the pieces of `ℚ[x, y]` (zero in negative degrees). -/
noncomputable def cechEmbPiece (d : ℤ) : AddSubgroup (MvPolynomial (Fin 3) ℚ) :=
  (natPieceInt cechP2Piece d).map cechEmb.toAddMonoidHom

theorem cechEmb_injective : Function.Injective cechEmb :=
  MvPolynomial.rename_injective _ (Fin.castSucc_injective 2)

theorem cechEmbPiece_iff (j : ℕ) (a : MvPolynomial (Fin 3) ℚ) :
    a ∈ cechEmbPiece (j : ℤ) ↔ ∃ b ∈ cechP2Piece j, cechEmb b = a := by
  unfold cechEmbPiece natPieceInt
  rw [ite_eq_left (Int.natCast_nonneg j), AddSubgroup.mem_map, Int.toNat_natCast]
  exact Iff.rfl

/-- Witness for `Spec.AwayCechIffLocCechOfEmbedding`: `S = ℚ[x, y]` with the standard grading,
`F = (x, y)`, `φ : ℚ[x, y] → ℚ[x, y, z]` the inclusion, `𝒜' j = φ (S_j)`, position `p = 2`. -/
theorem awayCechIffLocCechOfEmbedding :
    Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type) (_ : SetLike τ S)
      (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (J : Type) (_ : LinearOrder J)
      (F : J → S) (m : J → ℕ) (_ : ∀ j, F j ∈ ℬ (m j)) (A : Type) (_ : CommRing A) (φ : S →+* A)
      (𝒜' : ℤ → AddSubgroup A) (_ : Function.Injective φ)
      (_ : ∀ (j : ℕ) (a : A), a ∈ 𝒜' (j : ℤ) ↔ ∃ b ∈ ℬ j, φ b = a) (_ : ℕ), True) :=
  ⟨⟨MvPolynomial (Fin 2) ℚ, inferInstance, Submodule ℚ (MvPolynomial (Fin 2) ℚ), inferInstance,
    inferInstance, cechP2Piece, MvPolynomial.weightedGradedAlgebra ℚ cechW2, Fin 2, inferInstance,
    MvPolynomial.X, fun _ => 1, cechP2X_mem, MvPolynomial (Fin 3) ℚ, inferInstance, cechEmb,
    cechEmbPiece, cechEmb_injective, cechEmbPiece_iff, 2, trivial⟩⟩

/-- The bidegrees `deg x = (1, 0)`, `deg y = (0, 1)`. -/
def cechBiW : Fin 2 → ℤ × ℤ := ![(1, 0), (0, 1)]

theorem cechRay_injective : Function.Injective (fun j : ℕ => j • ((1, 1) : ℤ × ℤ)) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  simpa using h1

theorem cechXY_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈
    MvPolynomial.weightedHomogeneousSubmodule ℚ cechBiW (1 • ((1, 1) : ℤ × ℤ)) := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have h := (MvPolynomial.isWeightedHomogeneous_X ℚ cechBiW 0).mul
    (MvPolynomial.isWeightedHomogeneous_X ℚ cechBiW 1)
  have e : cechBiW 0 + cechBiW 1 = 1 • ((1, 1) : ℤ × ℤ) := by simp [cechBiW]
  rwa [e] at h

/-- Witness for `Spec.RayCechIffMultigraded`: `A = ℚ[x, y]` with the bigrading by `ℤ × ℤ`
(`deg x = (1, 0)`, `deg y = (0, 1)`), the ray `χ = (1, 1)`, `(S, ℬ, φ)` the ray subring given by
`RouteC.raySubringExists` (it is `ℚ[x y]`), `J` one point, `F` the element of `ℬ 1` with image
`x y`, position `p = 1`. -/
theorem rayCechIffMultigraded :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι) (𝒜 : ι → Submodule k A)
      (_ : GradedAlgebra 𝒜) (χ : ι) (S : Type) (_ : CommRing S) (_ : Algebra k S)
      (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] A)
      (_ : IsRaySubring 𝒜 χ ℬ (φ : S →+* A)) (J : Type) (_ : LinearOrder J) (F : J → S)
      (m : J → ℕ) (_ : ∀ j, F j ∈ ℬ (m j)) (_ : ℕ), True) := by
  let : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ cechBiW) :=
    MvPolynomial.weightedGradedAlgebra ℚ cechBiW
  obtain ⟨S, iS, aS, ℬ, gℬ, φ, hray⟩ := RouteC.raySubringExists ℚ (MvPolynomial (Fin 2) ℚ)
    (ℤ × ℤ) (MvPolynomial.weightedHomogeneousSubmodule ℚ cechBiW) (1, 1) cechRay_injective
  obtain ⟨b, hb, -⟩ := (hray.2 1 _).mpr cechXY_mem
  exact ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, ℤ × ℤ,
    inferInstance, inferInstance, MvPolynomial.weightedHomogeneousSubmodule ℚ cechBiW,
    MvPolynomial.weightedGradedAlgebra ℚ cechBiW, (1, 1), S, iS, aS, ℬ, gℬ, φ, hray, Fin 1,
    inferInstance, fun _ => b, fun _ => 1, fun _ => hb, 1, trivial⟩⟩

end QHKernels.Witness

end
