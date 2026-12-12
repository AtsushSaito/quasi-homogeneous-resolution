module

/-
Witness/RatScheme.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
scheme-level statements of Spec/RationalOmega.lean and Spec/Omega.lean.

Instances used.
* The conic `X = Proj (ℚ[x, y, z] / (x y − z²))` (standard grading; `X ≅ ℙ¹`) over `Spec ℚ`, with
  the cover `D₊(x), D₊(y), D₊(z)`: the statements about `ω = ⋀^D Ω_{X/k}` (`D = 1`).
* `Spec ℚ[X]` with the module `(ℚ[X])^~` and the cover `D(X), D(1 − X)`: the two statements about
  quasi-coherent modules (Mathlib has the instance `IsQuasicoherent` only for `tilde`).
* `ℚ[X₀, X₁]` over `ℚ`, `D = 2`: `OmegaCanonicalStandardSmoothTrivial`.

STATUS: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Witness.RatA1
public import QHKernels.TopForms.Hypersurface.Canonical
public import QHKernels.StructureSheaf.HypTop

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples AlgebraicGeometry CategoryTheory

/-- A finite non-empty intersection of affine opens of an affine scheme is affine. -/
theorem Rat.isAffineOpen_iInf {X : Scheme.{0}} [IsAffine X] {ι : Type} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) :
    ∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ j, U (s j)) := by
  intro p
  induction p with
  | zero =>
    intro s
    have h : (⨅ j, U (s j)) = U (s 0) :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => Fin.cases le_rfl (fun i => i.elim0) j)
    rw [h]
    exact hU _
  | succ p ih =>
    intro s
    have h : (⨅ j, U (s j)) = U (s 0) ⊓ ⨅ j : Fin (p + 1), U (s j.succ) := by
      refine le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
        (le_iInf fun j => ?_)
      refine Fin.cases inf_le_left (fun i => inf_le_right.trans (iInf_le _ i)) j
    rw [h]
    exact (hU _).inf (ih fun j => s j.succ)

/-- The cover `D(X), D(1 − X)` of `Spec ℚ[X]`. -/
noncomputable def Rat.lineCover (i : Fin 2) : (Spec (CommRingCat.of (Polynomial ℚ))).Opens :=
  PrimeSpectrum.basicOpen ((![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ) i)

theorem Rat.lineCover_iSup : (⨆ i, Rat.lineCover i) = ⊤ := by
  refine (PrimeSpectrum.iSup_basicOpen_eq_top_iff
    (f := (![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ))).mpr ?_
  refine (Ideal.eq_top_iff_one _).mpr ?_
  have h : (Polynomial.X : Polynomial ℚ) + (1 - Polynomial.X) ∈
      Ideal.span (Set.range (![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ)) :=
    add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  rwa [show (Polynomial.X : Polynomial ℚ) + (1 - Polynomial.X) = 1 by ring] at h

theorem Rat.lineCover_isAffineOpen (i : Fin 2) : IsAffineOpen (Rat.lineCover i) :=
  IsAffineOpen.Spec_basicOpen _

theorem quasicoherentSectionsExtend :
    Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules) (_ : M.IsQuasicoherent), True) :=
  ⟨⟨Spec (CommRingCat.of (Polynomial ℚ)), tilde (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ)),
    inferInstance, trivial⟩⟩

theorem quasicoherentCechVanishingIff :
    Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules) (_ : M.IsQuasicoherent) (ι : Type)
      (_ : Finite ι) (U : ι → X.Opens) (_ : (⨆ i, U i) = ⊤)
      (_ : ∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ j, U (s j))) (_ : ℕ), True) :=
  ⟨⟨Spec (CommRingCat.of (Polynomial ℚ)), tilde (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ)),
    inferInstance, Fin 2, inferInstance, Rat.lineCover, Rat.lineCover_iSup,
    Rat.isAffineOpen_iInf _ Rat.lineCover_isAffineOpen, 0, trivial⟩⟩

/-- The conic `Proj (ℚ[x, y, z] / (x y − z²))` over `ℚ`: the grading, and the classes of the
variables generate the irrelevant ideal up to radical. -/
theorem Rat.conic :
    ∃ (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) (_ : GradedAlgebra 𝒜),
      (∀ i, a1Gen ℚ i ∈ 𝒜 ((![1, 1, 1] : Fin 3 → ℕ) i)) ∧
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range (a1Gen ℚ))).radical := by
  obtain ⟨𝒜, i, hx, -⟩ := Rat.a1Hypersurface
  exact ⟨𝒜, i, hx,
    (RationalO.irrelevant_le_span_classes ℚ 3 ![1, 1, 1] (a1Eq ℚ) 𝒜 hx).trans Ideal.le_radical⟩

/-- The structure morphism of the conic to `Spec ℚ`. -/
noncomputable def Rat.conicMap (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) [GradedAlgebra 𝒜] :
    Proj 𝒜 ⟶ Spec (CommRingCat.of ℚ) :=
  rayProjMap 𝒜 (algebraMap ℚ (𝒜 0))

theorem Rat.conic_iSup (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) [GradedAlgebra 𝒜]
    (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (Ideal.span (Set.range (a1Gen ℚ))).radical) :
    (⨆ j, Proj.basicOpen 𝒜 (a1Gen ℚ j)) = ⊤ :=
  ProjCoh.iSup_basicOpen_eq_top_of_radical 𝒜 (a1Gen ℚ) hirr

theorem Rat.conic_isAffineOpen (𝒜 : ℕ → Submodule ℚ (A1Cone ℚ)) [GradedAlgebra 𝒜]
    (hx : ∀ i, a1Gen ℚ i ∈ 𝒜 ((![1, 1, 1] : Fin 3 → ℕ) i)) (p : ℕ) (s : Fin (p + 1) → Fin 3) :
    IsAffineOpen (⨅ j, Proj.basicOpen 𝒜 (a1Gen ℚ (s j))) := by
  change IsAffineOpen (SchemeCoh.cechOpen (fun j => Proj.basicOpen 𝒜 (a1Gen ℚ j)) s)
  rw [ProjCoh.cechOpen_basicOpen 𝒜 (a1Gen ℚ) s]
  exact Proj.isAffineOpen_basicOpen 𝒜 _
    (SetLike.prod_mem_graded 𝒜 ![1, 1, 1] (a1Gen ℚ) fun i _ => hx i)
    (Finset.sum_pos (fun i _ => Rat.a1Weights_pos i) (Finset.univ_nonempty.image s))

theorem omegaCanonicalAffineVanishing :
    Nonempty (Σ' (k : CommRingCat.{0}) (X : Scheme.{0}) (_ : X ⟶ Spec k) (_ : ℕ) (U : X.Opens)
      (_ : IsAffineOpen U) (i : ℕ) (_ : 0 < i), True) := by
  obtain ⟨𝒜, _, hx, -⟩ := Rat.conic
  exact ⟨⟨CommRingCat.of ℚ, Proj 𝒜, Rat.conicMap 𝒜, 1, Proj.basicOpen 𝒜 (a1Gen ℚ 0),
    Proj.isAffineOpen_basicOpen 𝒜 _ (hx 0) one_pos, 1, one_pos, trivial⟩⟩

theorem omegaCanonicalCechVanishingIff :
    Nonempty (Σ' (k : CommRingCat.{0}) (X : Scheme.{0}) (_ : X ⟶ Spec k) (_ : ℕ) (ι : Type)
      (_ : Finite ι) (U : ι → X.Opens) (_ : (⨆ i, U i) = ⊤)
      (_ : ∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ j, U (s j))) (_ : ℕ), True) := by
  obtain ⟨𝒜, _, hx, hirr⟩ := Rat.conic
  exact ⟨⟨CommRingCat.of ℚ, Proj 𝒜, Rat.conicMap 𝒜, 1, Fin 3, inferInstance,
    fun j => Proj.basicOpen 𝒜 (a1Gen ℚ j), Rat.conic_iSup 𝒜 hirr, Rat.conic_isAffineOpen 𝒜 hx,
    0, trivial⟩⟩

theorem omegaCanonicalCechVanishingIffKaehler :
    Nonempty (Σ' (k : CommRingCat.{0}) (X : Scheme.{0}) (_ : X ⟶ Spec k) (_ : ℕ) (ι : Type)
      (_ : Finite ι) (U : ι → X.Opens) (_ : (⨆ i, U i) = ⊤)
      (_ : ∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ j, U (s j))) (_ : ℕ), True) :=
  omegaCanonicalCechVanishingIff

theorem projOmegaCechVanishingIff :
    Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type) (_ : SetLike τ S)
      (_ : AddSubgroupClass τ S) (𝒜 : ℕ → τ) (_ : GradedRing 𝒜) (J : Type) (_ : LinearOrder J)
      (_ : Finite J) (f : J → S) (m : J → ℕ) (_ : ∀ j, f j ∈ 𝒜 (m j)) (_ : ∀ j, 0 < m j)
      (_ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical)
      (k : CommRingCat.{0}) (_ : Proj 𝒜 ⟶ Spec k) (_ : ℕ) (_ : ℕ), True) := by
  obtain ⟨𝒜, _, hx, hirr⟩ := Rat.conic
  exact ⟨⟨A1Cone ℚ, inferInstance, Submodule ℚ (A1Cone ℚ), inferInstance, inferInstance, 𝒜,
    inferInstance, Fin 3, inferInstance, inferInstance, a1Gen ℚ, ![1, 1, 1], hx,
    Rat.a1Weights_pos, hirr, CommRingCat.of ℚ, Rat.conicMap 𝒜, 1, 0, trivial⟩⟩

theorem omegaCanonicalStandardSmoothTrivial :
    Nonempty (Σ' (k A : Type) (_ : CommRing k) (_ : CommRing A) (_ : Algebra k A) (D : ℕ)
      (_ : Nontrivial A) (_ : Algebra.IsStandardSmoothOfRelativeDimension D k A), True) :=
  ⟨⟨ℚ, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, inferInstance, 2, inferInstance,
    inferInstance, trivial⟩⟩

theorem omegaAffineOpenSections :
    Nonempty (Σ' (k : CommRingCat.{0}) (X : Scheme.{0}) (_ : X ⟶ Spec k) (U : X.Opens)
      (_ : IsAffineOpen U), True) := by
  obtain ⟨𝒜, _, hx, -⟩ := Rat.conic
  exact ⟨⟨CommRingCat.of ℚ, Proj 𝒜, Rat.conicMap 𝒜, Proj.basicOpen 𝒜 (a1Gen ℚ 0),
    Proj.isAffineOpen_basicOpen 𝒜 _ (hx 0) one_pos, trivial⟩⟩

theorem omegaCanonicalAffineOpenSections :
    Nonempty (Σ' (k : CommRingCat.{0}) (X : Scheme.{0}) (_ : X ⟶ Spec k) (_ : ℕ) (U : X.Opens)
      (_ : IsAffineOpen U), True) := by
  obtain ⟨𝒜, _, hx, -⟩ := Rat.conic
  exact ⟨⟨CommRingCat.of ℚ, Proj 𝒜, Rat.conicMap 𝒜, 1, Proj.basicOpen 𝒜 (a1Gen ℚ 0),
    Proj.isAffineOpen_basicOpen 𝒜 _ (hx 0) one_pos, trivial⟩⟩

end QHKernels.Witness

end
