module

/-
OmegaDuality/CIResidue.lean — `Spec.CompleteIntersectionResidueMap` and
`Spec.CompleteIntersectionTopTorsion`: the presentation `Rᴺ → Ω_{R/k}`, `e_l ↦ dx_l`, of
`R = k[x_1..x_N]/I`, `I = (f_1..f_c)`, with kernel spanned by the gradients of the `f_j`, and the
residue map `⋀^{N-c} Ω_{R/k} → R` obtained from it by OmegaDuality/Minor.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.OmegaDualityCI
public import QHKernels.OmegaDuality.Minor
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace QHKernels.OmegaDuality

open MvPolynomial QHKernels.Spec

universe u

section Presentation

variable {k : Type u} [CommRing k] {N c : ℕ} (I : Ideal (MvPolynomial (Fin N) k))
  (f : Fin c → MvPolynomial (Fin N) k)

/-- The gradient of a polynomial, read modulo `I`. -/
noncomputable def gradI (p : MvPolynomial (Fin N) k) : Fin N → MvPolynomial (Fin N) k ⧸ I :=
  fun l => Ideal.Quotient.mk I (pderiv l p)

theorem gradI_add (p q : MvPolynomial (Fin N) k) : gradI I (p + q) = gradI I p + gradI I q := by
  ext l
  simp [gradI]

theorem gradI_sub (p q : MvPolynomial (Fin N) k) : gradI I (p - q) = gradI I p - gradI I q := by
  ext l
  simp [gradI]

theorem gradI_zero : gradI I 0 = 0 := by
  ext l
  simp [gradI]

theorem gradI_smul (a : k) (p : MvPolynomial (Fin N) k) : gradI I (a • p) = a • gradI I p := by
  ext l
  rw [Pi.smul_apply, gradI, gradI, Derivation.map_smul]
  exact map_smul (Ideal.Quotient.mkₐ k I) a _

theorem gradI_mul (p q : MvPolynomial (Fin N) k) :
    gradI I (p * q) = Ideal.Quotient.mk I p • gradI I q + Ideal.Quotient.mk I q • gradI I p := by
  ext l
  simp [gradI, Derivation.leibniz]

theorem gradI_one : gradI I 1 = 0 := by
  ext l
  simp [gradI]

theorem gradI_C (a : k) : gradI I (C a) = 0 := by
  ext l
  simp [gradI]

theorem gradI_X (l : Fin N) : gradI I (X l) = Pi.single l 1 := by
  ext l'
  rw [gradI, pderiv_X, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The submodule of `Rᴺ` spanned by the gradients of the `f j`. -/
noncomputable abbrev relSpan : Submodule (MvPolynomial (Fin N) k ⧸ I)
    (Fin N → MvPolynomial (Fin N) k ⧸ I) :=
  Submodule.span (MvPolynomial (Fin N) k ⧸ I) (Set.range fun j => gradI I (f j))

variable {I f}

theorem gradI_mem_of_mem (hI : I = Ideal.span (Set.range f)) {g : MvPolynomial (Fin N) k}
    (hg : g ∈ I) : gradI I g ∈ relSpan I f := by
  suffices key : ∀ g ∈ Ideal.span (Set.range f), gradI I g ∈ relSpan I f from key g (hI ▸ hg)
  clear hg
  intro g hg'
  induction hg' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    rw [gradI_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [gradI_add]
    exact add_mem ha hb
  | smul a g hg ih =>
    have hgI : Ideal.Quotient.mk I g = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hI ▸ hg)
    have h0 : (0 : MvPolynomial (Fin N) k ⧸ I) • gradI I a = 0 :=
      zero_smul (MvPolynomial (Fin N) k ⧸ I) (gradI I a)
    rw [smul_eq_mul, gradI_mul, hgI, h0, add_zero]
    exact Submodule.smul_mem _ _ ih

theorem mk_gradI_congr (hI : I = Ideal.span (Set.range f)) (p q : MvPolynomial (Fin N) k)
    (h : Ideal.Quotient.mk I p = Ideal.Quotient.mk I q) :
    (Submodule.Quotient.mk (gradI I p) : (Fin N → MvPolynomial (Fin N) k ⧸ I) ⧸ relSpan I f) =
      Submodule.Quotient.mk (gradI I q) := by
  rw [Submodule.Quotient.eq, ← gradI_sub]
  exact gradI_mem_of_mem hI (Ideal.Quotient.eq.mp h)

variable (I f)

/-- The gradient as a function on the quotient ring with values in `Rᴺ ⧸ Σ R·∇f_j`. -/
noncomputable def gradFunI (r : MvPolynomial (Fin N) k ⧸ I) :
    (Fin N → MvPolynomial (Fin N) k ⧸ I) ⧸ relSpan I f :=
  Submodule.Quotient.mk (gradI I (Function.surjInv Ideal.Quotient.mk_surjective r))

variable {I f}

theorem gradFunI_mk (hI : I = Ideal.span (Set.range f)) (p : MvPolynomial (Fin N) k) :
    gradFunI I f (Ideal.Quotient.mk I p) = Submodule.Quotient.mk (gradI I p) :=
  mk_gradI_congr hI _ _ (Function.surjInv_eq Ideal.Quotient.mk_surjective _)

/-- The gradient as a derivation of the quotient ring with values in `Rᴺ ⧸ Σ R·∇f_j`. -/
noncomputable def gradDerI (hI : I = Ideal.span (Set.range f)) :
    Derivation k (MvPolynomial (Fin N) k ⧸ I)
      ((Fin N → MvPolynomial (Fin N) k ⧸ I) ⧸ relSpan I f) where
  toFun := gradFunI I f
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, gradFunI_mk hI, gradFunI_mk hI, gradFunI_mk hI, gradI_add,
      Submodule.Quotient.mk_add]
  map_smul' a x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : a • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (a • p) :=
      (map_smul (Ideal.Quotient.mkₐ k I) a p).symm
    rw [h, gradFunI_mk hI, gradFunI_mk hI, gradI_smul, Submodule.Quotient.mk_smul,
      RingHom.id_apply]
  map_one_eq_zero' := by
    have h : (1 : MvPolynomial (Fin N) k ⧸ I) = Ideal.Quotient.mk I 1 := rfl
    change gradFunI I f 1 = 0
    rw [h, gradFunI_mk hI, gradI_one, Submodule.Quotient.mk_zero]
  leibniz' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    change gradFunI I f _ = _ • gradFunI I f _ + _ • gradFunI I f _
    rw [← map_mul, gradFunI_mk hI, gradFunI_mk hI, gradFunI_mk hI, gradI_mul,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

theorem gradDerI_mk (hI : I = Ideal.span (Set.range f)) (p : MvPolynomial (Fin N) k) :
    gradDerI hI (Ideal.Quotient.mk I p) = Submodule.Quotient.mk (gradI I p) :=
  gradFunI_mk hI p

variable (I)

/-- The presentation `Rᴺ → Ω_{R/k}`, `e_l ↦ d x_l`. -/
noncomputable def dxMapI : (Fin N → MvPolynomial (Fin N) k ⧸ I) →ₗ[MvPolynomial (Fin N) k ⧸ I]
    Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k] :=
  Fintype.linearCombination (MvPolynomial (Fin N) k ⧸ I) fun l =>
    KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I) (Ideal.Quotient.mk I (X l))

theorem dxMapI_single (l : Fin N) :
    dxMapI I (Pi.single l 1) = KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I)
      (Ideal.Quotient.mk I (X l)) := by
  rw [dxMapI, Fintype.linearCombination_apply_single, one_smul]

theorem D_mkI (p : MvPolynomial (Fin N) k) :
    KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I) (Ideal.Quotient.mk I p) =
      dxMapI I (gradI I p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : Ideal.Quotient.mk I (C a) = algebraMap k (MvPolynomial (Fin N) k ⧸ I) a := rfl
    rw [h, Derivation.map_algebraMap, gradI_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, gradI_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, gradI_mul, map_add, map_smul, map_smul, gradI_X,
      dxMapI_single]

theorem dxMapI_surjective : Function.Surjective (dxMapI I) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← KaehlerDifferential.span_range_derivation,
    Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨gradI I p, (D_mkI I p).symm⟩

variable {I}

theorem dxMapI_gradI_of_mem {g : MvPolynomial (Fin N) k} (hg : g ∈ I) :
    dxMapI I (gradI I g) = 0 := by
  rw [← D_mkI, Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero]

theorem lift_comp_dxMapI (hI : I = Ideal.span (Set.range f)) :
    (gradDerI hI).liftKaehlerDifferential ∘ₗ dxMapI I = Submodule.mkQ _ := by
  refine LinearMap.pi_ext fun l x => ?_
  have h : (Pi.single l x : Fin N → MvPolynomial (Fin N) k ⧸ I) = x • Pi.single l 1 := by
    ext l'
    simp [Pi.single_apply]
  rw [h, map_smul, map_smul, LinearMap.comp_apply, dxMapI_single,
    Derivation.liftKaehlerDifferential_comp_D, gradDerI_mk, gradI_X, Submodule.mkQ_apply]

theorem mem_relSpan_of_dxMapI_eq_zero (hI : I = Ideal.span (Set.range f))
    (u : Fin N → MvPolynomial (Fin N) k ⧸ I) (h : dxMapI I u = 0) : u ∈ relSpan I f := by
  have h1 := congr($(lift_comp_dxMapI hI) u)
  rw [LinearMap.comp_apply, h, map_zero, Submodule.mkQ_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

theorem mem_of_span (hI : I = Ideal.span (Set.range f)) (j : Fin c) : f j ∈ I :=
  hI ▸ Ideal.subset_span ⟨j, rfl⟩

theorem ciMinor_eq_bminor (h : c ≤ N) (φ : Fin (N - c) → Fin N) :
    ciMinor h I f φ = bminor (ciRowEquiv h) (fun j => gradI I (f j)) φ :=
  rfl

/-- The residue map with all the properties used later. -/
theorem exists_ciResidue (h : c ≤ N) (hI : I = Ideal.span (Set.range f)) :
    ∃ ρ : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k] →ₗ[
        MvPolynomial (Fin N) k ⧸ I] (MvPolynomial (Fin N) k ⧸ I),
      (∀ g : Fin (N - c) → MvPolynomial (Fin N) k,
        ρ (exteriorPower.ιMulti (MvPolynomial (Fin N) k ⧸ I) (N - c)
          (fun j => KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I)
            (Ideal.Quotient.mk I (g j)))) =
          detSum (ciRowEquiv h) (fun j => gradI I (f j)) (fun j => gradI I (g j))) ∧
      (∀ (φ : Fin (N - c) → Fin N)
        (y : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k]),
        ρ y = 0 → ciMinor h I f φ ^ (N - c + 1) • y = 0) := by
  obtain ⟨ρ, h1, h2⟩ := exists_residue_sum (ciRowEquiv h) (dxMapI I) (dxMapI_surjective I)
    (fun j => gradI I (f j)) (fun j => dxMapI_gradI_of_mem (mem_of_span hI j))
    (mem_relSpan_of_dxMapI_eq_zero hI)
  refine ⟨ρ, fun g => ?_, h2⟩
  rw [← h1]
  simp only [D_mkI]

end Presentation

theorem completeIntersectionResidueMap : CompleteIntersectionResidueMap.{u} := by
  intro k _ N c h f I hI
  obtain ⟨ρ, h1, h2⟩ := exists_ciResidue h hI
  refine ⟨ρ, fun φ => ?_, h2⟩
  rw [h1 fun j => X (φ j), ciMinor_eq_bminor]
  simp only [gradI_X]
  rfl

theorem completeIntersectionTopTorsion : CompleteIntersectionTopTorsion.{u} := by
  intro k _ N c h f I hI φ y
  exact bminor_pow_smul_top (ciRowEquiv h) (dxMapI I) (dxMapI_surjective I)
    (fun j => gradI I (f j)) (fun j => dxMapI_gradI_of_mem (mem_of_span hI j)) φ y

end QHKernels.OmegaDuality

end
