module

/-
TopForms/ProjStart/StepLocalPsi.lean — the étale local model of Lemma K-ω
(docs/notes-ja/rationality-route-c-2026-12-10.md §5.3), position `0`: target
`reesOmegaLocalDegreeZero` (Spec/RationalOmega3Step.lean).  The top forms of `t`-degree `0` of
`B′` are the `g · ψ(df_1 ∧ … ∧ df_N)`, `g ∈ B`, `ψ = (·) ∧ dτ/τ`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`df_1 ∧ … ∧ df_N ∧ dτ = τ^{Σω} · dY ∧ dτ`: the Jacobian determinant is the image of that of the
monomial model (`kOmegaMonoPsi`).
-/
public import QHKernels.TopForms.ProjStart.StepLocalModel
public import QHKernels.TopForms.Chain.MonoPsi

@[expose] public section

namespace QHKernels.RationalOmega3

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

universe u

/-- The Jacobian determinant of `(Y_i τ^{ω_i}, τ)` in `k[Y, τ]` (`τ` the last variable). -/
theorem det_pderiv_mono (k : Type u) [CommRing k] (N : ℕ) (ω : Fin N → ℕ) :
    (Matrix.of fun i j => MvPolynomial.pderiv i
      (Fin.lastCases (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) k)
        (fun i => MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last N) ^ ω i) j)).det =
      MvPolynomial.X (Fin.last N) ^ (∑ i, ω i) := by
  have h := congrArg (QHKernels.RationalOmega2.topCoeff k (N + 1))
    (QHKernels.RationalOmega2.kOmegaMonoPsi k N ω)
  rw [QHKernels.RationalOmega2.topCoeff_ιMulti_D, map_smul] at h
  rw [h]
  have h1 := QHKernels.RationalOmega2.topCoeff_topForm k (N + 1)
  rw [QHKernels.RationalOmega2.topForm] at h1
  rw [h1, smul_eq_mul, mul_one]

theorem reesOmegaLocalDegreeZero : ReesOmegaLocalDegreeZero.{u} := by
  intro k _ B _ _ r _ ℬ _ N w _ _ hf hI hE τ c hτ hc y
  obtain ⟨ψ, hψτ, hψY, -⟩ := weightedReesEtaleOverMonomial k B r ℬ (Fin N) w hf hI hE
  obtain ⟨b, hbj, hbr, hD⟩ := exists_rees_basis ℬ w hf hI hE ψ hψτ hψY
  have hττ : τ = ψ (MvPolynomial.X none) := Subtype.ext (by rw [hτ, hψτ])
  have hX : ∀ o, ψ (MvPolynomial.X o) ∈ reesTPiece ℬ 1 (wtO w o) := fun o =>
    psi_mem_reesTPiece ℬ w ψ hψτ hψY (MvPolynomial.isWeightedHomogeneous_X k (wtO w) o)
  set S : ℕ := ∑ i, (w i).val with hS
  have hSδ : ∑ i, ((w i).val : ℤ) - 1 = (S : ℤ) - 1 := by rw [hS]; push_cast; rfl
  -- the form `df ∧ dτ`
  let ψ' : MvPolynomial (Fin (N + 1)) k →ₐ[k] weightedReesAdjoin ℬ 1 :=
    ψ.comp (MvPolynomial.rename finSuccEquivLast)
  let q : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k :=
    Fin.lastCases (MvPolynomial.X (Fin.last N))
      (fun i => MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last N) ^ (w i).val)
  have hlast : ψ' (MvPolynomial.X (Fin.last N)) = τ := by
    change ψ (MvPolynomial.rename finSuccEquivLast (MvPolynomial.X (Fin.last N))) = τ
    rw [MvPolynomial.rename_X, finSuccEquivLast_last, hττ]
  have hv : ∀ j, Fin.lastCases τ c j = ψ' (q j) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      have hq : q (Fin.last N) = MvPolynomial.X (Fin.last N) := Fin.lastCases_last
      rw [Fin.lastCases_last, hq, hlast]
    | cast i =>
      have hq : q i.castSucc =
          MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last N) ^ (w i).val :=
        Fin.lastCases_castSucc i
      rw [Fin.lastCases_castSucc, hq, map_mul, map_pow, hlast]
      change c i = ψ (MvPolynomial.rename finSuccEquivLast (MvPolynomial.X i.castSucc)) * τ ^ _
      rw [MvPolynomial.rename_X, finSuccEquivLast_castSucc]
      apply Subtype.ext
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hc, hψY, hτ, T_pow, mul_assoc, ← T_add]
      simp
  have hΞ : topCoeff b (exteriorPower.ιMulti (weightedReesAdjoin ℬ 1) (N + 1)
      (fun j => D k (weightedReesAdjoin ℬ 1) (Fin.lastCases τ c j))) = τ ^ S := by
    rw [topCoeff_ιMulti, Module.Basis.det_apply]
    have hM : b.toMatrix (fun j => D k (weightedReesAdjoin ℬ 1) (Fin.lastCases τ c j)) =
        (ψ' : MvPolynomial (Fin (N + 1)) k →+* weightedReesAdjoin ℬ 1).mapMatrix
          (Matrix.of fun i j => MvPolynomial.pderiv i (q j)) := by
      refine Matrix.ext fun i j => ?_
      rw [Module.Basis.toMatrix_apply, hv, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply]
      change b.repr (D k _ (ψ (MvPolynomial.rename finSuccEquivLast (q j)))) i =
        ψ (MvPolynomial.rename finSuccEquivLast (MvPolynomial.pderiv i (q j)))
      rw [hbr, MvPolynomial.pderiv_rename finSuccEquivLast.injective]
    rw [hM, ← RingHom.map_det, det_pderiv_mono k N fun i => (w i).val]
    change ψ' (MvPolynomial.X (Fin.last N) ^ S) = τ ^ S
    rw [map_pow, hlast]
  have hΞ' : exteriorPower.ιMulti (weightedReesAdjoin ℬ 1) (N + 1)
      (fun j => D k (weightedReesAdjoin ℬ 1) (Fin.lastCases τ c j)) = τ ^ S • topForm b := by
    rw [← hΞ]
    exact eq_topCoeff_smul b _
  constructor
  · intro hy
    have h1 := topCoeff_mem_of_mem_piece (reesTPiece ℬ 1) b
      (fun j => wtO w (finSuccEquivLast j)) (one_mem_reesTPiece ℬ) (mul_mem_reesTPiece ℬ) hD 0 hy
    rw [sum_wtO w, hSδ] at h1
    obtain ⟨a, ha⟩ := (mem_reesTPiece ℬ).mp h1
    refine ⟨reesC ℬ a, ⟨a, rfl⟩, ?_⟩
    rw [hΞ', smul_smul]
    conv_lhs => rw [eq_topCoeff_smul b y, smul_smul]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ha, hτ, reesC_coe,
      T_pow, mul_left_comm, ← T_add]
    congr 2
    ring
  · rintro ⟨g, ⟨a, hga⟩, hEq⟩
    have h1 := congrArg (topCoeff b) hEq
    rw [map_smul, map_smul, hΞ, smul_eq_mul, smul_eq_mul] at h1
    have h2 : ((topCoeff b y : weightedReesAdjoin ℬ 1) : B[T;T⁻¹]) =
        C a * T (0 - ((S : ℤ) - 1)) := by
      have h3 := congrArg (fun z : weightedReesAdjoin ℬ 1 => T 1 * (z : B[T;T⁻¹])) h1
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hτ, hga, T_pow] at h3
      rw [← mul_assoc, ← T_add, show (1 : ℤ) + -1 = 0 by ring, T_zero, one_mul] at h3
      rw [h3, mul_left_comm, ← T_add]
      congr 2
      ring
    have h4 : topCoeff b y ∈ reesTPiece ℬ 1 (0 - ∑ j, wtO w (finSuccEquivLast j)) := by
      rw [sum_wtO w, hSδ]
      exact (mem_reesTPiece ℬ).mpr ⟨a, h2⟩
    rw [eq_topCoeff_smul b y]
    exact smul_topForm_mem_piece (reesTPiece ℬ 1) b (fun j => wtO w (finSuccEquivLast j))
      (fun j => ψ (MvPolynomial.X (finSuccEquivLast j))) hbj (fun j => hX _) 0 h4

end QHKernels.RationalOmega3

end
