module

/-
RationalOmega5/HIffChart.lean — the two localisation isomorphisms of one chart of
Proposition 5.5 of docs/notes-ja/rationality-route-c-2026-12-10.md, with their graded pieces.
For `h ∈ 𝒜 mh`, `ω mh = 0`, `hB ∈ ℬ δ` with `φ hB = C h`, `δ = (mh, 0)`:
* `leftIso : (⋀^n Ω_{B/k})[1/hB] → ⋀^n Ω_{(A_h)″/k}` (bijective), and the multidegree-`0` piece
  (format of `locCechPieceG`) corresponds to the piece of degree `(0, 0)` (`leftIso_mem_iff`);
* `topLocIso k A (Localization.Away h) h n : (⋀^n Ω_{A/k})[1/h] → ⋀^n Ω_{A_h/k}`, and the
  degree-`0` piece corresponds to the piece of degree `0` for `awayPiece` (`rightIso_mem_iff`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.RationalOmega5.HIffRees
public import QHKernels.RationalOmega5.HIffLoc

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4 QHKernels.RationalOmega5.HIffAway

universe u v

noncomputable section

section Right

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)

theorem invSelf_mem_awayPiece :
    IsLocalization.Away.invSelf (S := Localization.Away h) h ∈ awayPiece 𝒜 hh (-mh) :=
  (mem_awayPiece 𝒜 hh).mpr ⟨1, 1, by
    rw [one_smul, neg_add_cancel]; exact SetLike.GradedOne.one_mem, by
    rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩

/-- The degree-`0` pieces on the side of `A`. -/
theorem rightIso_mem_iff (n : ℕ)
    (z : LocalizedModule (Submonoid.powers h) (⋀[A]^n Ω[A⁄k])) :
    z ∈ AddSubgroup.closure {z | ∃ (j : ℕ) (η : ⋀[A]^n Ω[A⁄k]),
        η ∈ kaehlerTopPiece k 𝒜 n (0 + j • mh) ∧
        h ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers h) (⋀[A]^n Ω[A⁄k]) η} ↔
      topLocIso k A (Localization.Away h) h n z ∈ kaehlerTopPiece k (awayPiece 𝒜 hh) n 0 := by
  let 𝒮 : ι → AddSubgroup A := fun m => (𝒜 m).toAddSubgroup
  let 𝒯 : ι → AddSubgroup (Localization.Away h) := fun m => (awayPiece 𝒜 hh m).toAddSubgroup
  have h1 : SetLike.GradedMonoid 𝒮 :=
    { one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have h2 : SetLike.GradedMonoid 𝒯 :=
    { one_mem := SetLike.GradedOne.one_mem (A := awayPiece 𝒜 hh)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := awayPiece 𝒜 hh) ha hb }
  exact topLocIso_mem_piece_iff (k := k) (S := A) (T := Localization.Away h) (x := h) (d := n)
    (𝒮 := 𝒮) (𝒯 := 𝒯) (e0 := mh) hh (fun m a ha => algebraMap_mem_awayPiece 𝒜 hh ha)
    (fun m b' hb' => by
      obtain ⟨N, a, ha, e⟩ := (mem_awayPiece 𝒜 hh).mp hb'
      exact ⟨N, a, ha, by rw [← e, mul_comm]⟩)
    (IsLocalization.Away.invSelf (S := Localization.Away h) h) (invSelf_mem_awayPiece 𝒜 hh)
    (by rw [mul_comm, IsLocalization.Away.mul_invSelf]) 0 z

end Right

section Left

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)
  {B : Type u} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)
  (hω : ω mh = 0) {hB : B} (hhB : φ hB = C h)

/-- `(⋀^n Ω_{B/k})[1/hB] → ⋀^n Ω_{(A_h)″/k}`. -/
def leftIso (n : ℕ) : LocalizedModule (Submonoid.powers hB) (⋀[B]^n Ω[B⁄k]) →+
    ⋀[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r]^n
      Ω[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r⁄k] :=
  letI : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  haveI : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  haveI : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  topLocIso k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB n

theorem leftIso_bijective (n : ℕ) : Function.Bijective (leftIso 𝒜 ω hh hstep hω hhB n) := by
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  exact topLocIso_bijective k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB n

theorem leftIso_smul (n : ℕ) (b : B)
    (z : LocalizedModule (Submonoid.powers hB) (⋀[B]^n Ω[B⁄k])) :
    leftIso 𝒜 ω hh hstep hω hhB n (b • z) =
      stepAwayHom 𝒜 ω hh hstep b • leftIso 𝒜 ω hh hstep hω hhB n z := by
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  exact topLocIso_smul k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB n b z

theorem leftIso_mk_gen (n : ℕ) (a : B) (b : Fin n → B) :
    leftIso 𝒜 ω hh hstep hω hhB n (LocalizedModule.mkLinearMap (Submonoid.powers hB) _
      (a • exteriorPower.ιMulti B n (fun j => D k B (b j)))) =
    stepAwayHom 𝒜 ω hh hstep a •
      exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) n
        (fun j => D k (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r)
          (stepAwayHom 𝒜 ω hh hstep (b j))) := by
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  exact (topLocIso_mk k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB n _).trans
    (topLoc_smul_ιMulti k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB n a b)

/-- The multidegree-`0` pieces on the side of `B = A″`. -/
theorem leftIso_mem_iff {δ : stepLattice ω} (hδ : (δ : ι × ℤ) = (mh, 0)) (hBδ : hB ∈ ℬ δ)
    (n : ℕ) (z : LocalizedModule (Submonoid.powers hB) (⋀[B]^n Ω[B⁄k])) :
    z ∈ AddSubgroup.closure {z | ∃ (j : ℕ) (η : ⋀[B]^n Ω[B⁄k]),
        η ∈ kaehlerTopPiece k ℬ n (0 + j • δ) ∧
        hB ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers hB) (⋀[B]^n Ω[B⁄k]) η} ↔
      leftIso 𝒜 ω hh hstep hω hhB n z ∈
        kaehlerTopPiece k (reesFinePiece (awayPiece 𝒜 hh) ω r) n (0, 0) := by
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  let 𝒮 : stepLattice ω → AddSubgroup B := fun p => (ℬ p).toAddSubgroup
  have h1 : SetLike.GradedMonoid 𝒮 :=
    { one_mem := SetLike.GradedOne.one_mem (A := ℬ)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := ℬ) ha hb }
  have h2 : SetLike.GradedMonoid (latticePiece (awayPiece 𝒜 hh) ω) :=
    latticePiece_gradedMonoid (awayPiece 𝒜 hh) ω
  have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈
      stepCoarse (awayPiece 𝒜 hh) ω 0 :=
    mem_stepCoarse_of_mem (awayPiece 𝒜 hh) ω (m := -mh) (by rw [map_neg, hω, neg_zero])
      (invSelf_mem_awayPiece 𝒜 hh)
  have hneg : ((-δ : stepLattice ω) : ι × ℤ) = (-mh, 0) := by
    rw [AddSubgroup.coe_neg, hδ]; simp
  have key := topLocIso_mem_piece_iff (k := k) (S := B)
    (T := weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) (x := hB) (d := n)
    (𝒮 := 𝒮) (𝒯 := latticePiece (awayPiece 𝒜 hh) ω) (e0 := δ) hBδ
    (fun p a ha => stepAwayHom_mem_piece 𝒜 ω hh hstep ha)
    (fun p b' hb' => by
      obtain ⟨N, hN, b, hb, e⟩ := exists_stepAwayHom_eq' 𝒜 ω hh hstep hω hhB p.2 hb'
      refine ⟨N, b, ?_, e⟩
      have e1 : (⟨(p : ι × ℤ) + N • (mh, (0 : ℤ)), hN⟩ : stepLattice ω) = p + N • δ :=
        Subtype.ext (by rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, hδ])
      rw [← e1]; exact hb)
    ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h), C_zero_mem_rees _ r hinv⟩
    (by
      change _ ∈ reesFinePiece (awayPiece 𝒜 hh) ω r ((-δ : stepLattice ω) : ι × ℤ)
      rw [hneg]
      exact (mem_reesFinePiece (awayPiece 𝒜 hh) ω r).mpr
        ⟨_, invSelf_mem_awayPiece 𝒜 hh, by rw [T_zero, mul_one]⟩)
    (Subtype.ext (by
      change C (IsLocalization.Away.invSelf (S := Localization.Away h) h) *
        laurentAway k h (φ hB) = 1
      rw [hhB, laurentAway_C, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]))
    0 z
  rw [kaehlerTopPiece_lattice] at key
  exact key

end Left

end

end QHKernels.RationalOmega5

end
