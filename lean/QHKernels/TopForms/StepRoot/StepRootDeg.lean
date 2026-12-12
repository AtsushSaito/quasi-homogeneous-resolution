module

/-
TopForms/StepRoot/StepRootDeg.lean — Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md
for the weighted Rees algebras `A″ = weightedReesAdjoin 𝒜 r ⊆ A′ = weightedReesAdjoin 𝒜 1`:
a homogeneous derivation `∂″` of `A″` with `∂″ τ″ = 1`, and the map `Ψ` preserves the degrees
in `ZMod r × ℤ`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `reesIncAlgebra`: `A′` as an `A″`-algebra (a local instance).
* `exists_homDer`: a derivation of `weightedReesAdjoin 𝒜 s` of degree `(0, s)` with value `1` at
  `T^{-s}`, from formal smoothness over `k[T^{-s}]`.
* `rootPsi_mem_piece`: `Ψ` maps the part of degree `p` into the part of degree `p`.
-/
public import QHKernels.TopForms.StepRoot.StepRootPsi
public import QHKernels.TopForms.StepRoot.StepRootGraded

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- `A″ → A′`. -/
def reesInc : weightedReesAdjoin 𝒜 r →ₐ[k] weightedReesAdjoin 𝒜 1 :=
  Subalgebra.inclusion (rees_r_le_one 𝒜)

/-- `A′` as an `A″`-algebra. -/
abbrev reesIncAlgebra : Algebra (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) :=
  (reesInc 𝒜).toRingHom.toAlgebra

attribute [local instance] reesIncAlgebra

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesInc_tower : IsScalarTower k (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) :=
  IsScalarTower.of_algebraMap_eq fun c => ((reesInc 𝒜).commutes c).symm

attribute [local instance] reesInc_tower

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem algebraMap_rees_coe (z : weightedReesAdjoin 𝒜 r) :
    ((algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) z :
      weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = z := rfl

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesTau_pow_coe (m : ℕ) :
    ((reesTau 𝒜 ^ m : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = T (-(m : ℤ)) := by
  rw [Subalgebra.coe_pow]
  change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ m = _
  rw [T_pow]
  simp

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem algebraMap_reesTauR :
    algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) (reesTauR 𝒜) = reesTau 𝒜 ^ r :=
  Subtype.ext (by rw [reesTau_pow_coe]; rfl)

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem algebraMap_mem_piece {g : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 r}
    (hz : z ∈ reesBiPiece 𝒜 r g) :
    algebraMap (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 1) z ∈ reesBiPiece 𝒜 1 g := by
  obtain ⟨a, ha, e⟩ := (mem_reesBiPiece 𝒜 r).mp hz
  exact (mem_reesBiPiece 𝒜 1).mpr ⟨a, ha, e⟩

omit [NeZero r] in
theorem reesTau_pow_mem (m : ℕ) : reesTau 𝒜 ^ m ∈ reesBiPiece 𝒜 1 (0, -(m : ℤ)) :=
  (mem_reesBiPiece 𝒜 1).mpr ⟨1, SetLike.GradedOne.one_mem, by
    rw [reesTau_pow_coe, map_one, one_mul]⟩

omit [NeZero r] in
theorem one_mem_piece (s : ℕ) : (1 : weightedReesAdjoin 𝒜 s) ∈ reesBiPiece 𝒜 s (0, 0) :=
  (mem_reesBiPiece 𝒜 s).mpr ⟨1, SetLike.GradedOne.one_mem, by
    rw [map_one, one_mul, T_zero]; rfl⟩

/-- A derivation of `weightedReesAdjoin 𝒜 s` of degree `(0, s)` with value `1` at `T^{-s}`. -/
theorem exists_homDer (s : ℕ) (τs : weightedReesAdjoin 𝒜 s) (hτ : (τs : A[T;T⁻¹]) = T (-(s : ℤ)))
    (hsm : (Polynomial.aeval τs : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 s).toRingHom.FormallySmooth) :
    ∃ dd : Derivation k (weightedReesAdjoin 𝒜 s) (weightedReesAdjoin 𝒜 s), dd τs = 1 ∧
      ∀ (g : ZMod r × ℤ) (z : weightedReesAdjoin 𝒜 s), z ∈ reesBiPiece 𝒜 s g →
        dd z ∈ reesBiPiece 𝒜 s (g + (0, (s : ℤ))) := by
  obtain ⟨s₀, hs₀⟩ := exists_form_of_formallySmooth τs hsm
  let dd₀ : Derivation k (weightedReesAdjoin 𝒜 s) (weightedReesAdjoin 𝒜 s) :=
    s₀.compDer (D k (weightedReesAdjoin 𝒜 s))
  have hτm : τs ∈ reesBiPiece 𝒜 s (0, -(s : ℤ)) :=
    (mem_reesBiPiece 𝒜 s).mpr ⟨1, SetLike.GradedOne.one_mem, by rw [hτ, map_one, one_mul]⟩
  refine ⟨homDer 𝒜 s dd₀ (0, (s : ℤ)), ?_, fun g z hz => homDer_mem 𝒜 s dd₀ _ hz⟩
  rw [homDer_of_mem 𝒜 s dd₀ _ hτm]
  have e : dd₀ τs = 1 := hs₀
  rw [e, compS_of_mem 𝒜 s (one_mem_piece 𝒜 s)]
  simp

/-- `Ψ` preserves the degrees. -/
theorem rootPsi_mem_piece
    (dd : Derivation k (weightedReesAdjoin 𝒜 r) (weightedReesAdjoin 𝒜 r))
    (hdd : ∀ (g : ZMod r × ℤ) (z : weightedReesAdjoin 𝒜 r), z ∈ reesBiPiece 𝒜 r g →
      dd z ∈ reesBiPiece 𝒜 r (g + (0, (r : ℤ))))
    (d : ℕ) (p : ZMod r × ℤ) (η : ⋀[weightedReesAdjoin 𝒜 r]^(d + 1) Ω[weightedReesAdjoin 𝒜 r⁄k])
    (hη : η ∈ kaehlerTopPiece k (reesBiPiece 𝒜 r) (d + 1) p) :
    rootPsi k dd.liftKaehlerDifferential (reesTau 𝒜) r d η ∈
      kaehlerTopPiece k (reesBiPiece 𝒜 1) (d + 1) p := by
  refine AddSubgroup.closure_induction (p := fun η _ =>
    rootPsi k dd.liftKaehlerDifferential (reesTau 𝒜) r d η ∈
      kaehlerTopPiece k (reesBiPiece 𝒜 1) (d + 1) p) ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨q, a, e, b, ha, hb, hsum, rfl⟩
    rw [rootPsi_smul, rootPsi_apply, psi0_ιMulti_D, Finset.smul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_comm (reesTau 𝒜 ^ (r - 1)), smul_comm _ ((-1 : ℤ) ^ (i : ℕ))]
    refine zsmul_mem ?_ _
    rw [Derivation.liftKaehlerDifferential_comp_D, smul_smul, smul_smul]
    refine AddSubgroup.subset_closure ⟨q + (0, -((r - 1 : ℕ) : ℤ)) + (e i + (0, (r : ℤ))),
      algebraMap _ _ a * reesTau 𝒜 ^ (r - 1) * algebraMap _ _ (dd (b i)),
      Fin.cons (0, -1) (fun l => e (i.succAbove l)),
      Fin.cons (reesTau 𝒜) (fun l => algebraMap _ _ (b (i.succAbove l))), ?_, ?_, ?_, ?_⟩
    · exact mul_mem_reesBiPiece 𝒜 1 (mul_mem_reesBiPiece 𝒜 1 (algebraMap_mem_piece 𝒜 ha)
        (reesTau_pow_mem 𝒜 (r - 1))) (algebraMap_mem_piece 𝒜 (hdd _ _ (hb i)))
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using reesTau_pow_mem 𝒜 1
      · simpa using algebraMap_mem_piece 𝒜 (hb (i.succAbove l))
    · rw [Fin.sum_univ_succ, ← hsum, Fin.sum_univ_succAbove e i]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]
      rw [h1]
      ext
      · simp
        abel
      · simp
        ring
    · congr 2
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp
      · simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]
    exact neg_mem hx

end

end QHKernels.RationalOmega4

end
