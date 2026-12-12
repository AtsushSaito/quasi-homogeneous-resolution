module

/-
TopForms/ProjStart/StepLocalModel.lean — the étale local model of Lemma K-ω
(docs/notes-ja/rationality-route-c-2026-12-10.md §5.3) with the `t`-grading: targets
`etaleKaehlerBasis`, `reesEtaleTopFormEquiv`, `reesOmegaCechLocalModel`
(Spec/RationalOmega3Step.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`⋀^{N+1} Ω_{B′/k}` is free on `θ = dY ∧ dτ` (StepEtaleBasis.lean, StepTopBasis.lean); the
isomorphism shifts the `t`-degree by `δ = Σ ω_i - 1` (StepReesDiff.lean); the exactness is
`reesCechLocalModel` in the degree `n - δ`, transported by `locCechExactOfLinearEquiv`.
-/
public import QHKernels.Spec.RationalOmega3Step
public import QHKernels.TopForms.ProjStart.StepReesDiff
public import QHKernels.TopForms.Chain.Transfer
public import QHKernels.Foundations.CechRees.ReesLocalModel

@[expose] public section

namespace QHKernels.RationalOmega3

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega2

universe u v w

theorem etaleKaehlerBasis : EtaleKaehlerBasis.{u, v, w} := by
  intro k _ κ S _ _ _ _ hE
  exact ⟨etaleBasis k κ S, etaleBasis_apply k κ S, etaleBasis_repr_D k κ S⟩

theorem sum_wtO {r N : ℕ} (w : Fin N → ZMod r) :
    ∑ j : Fin (N + 1), wtO w (finSuccEquivLast j) = ∑ i, ((w i).val : ℤ) - 1 := by
  rw [Equiv.sum_comp finSuccEquivLast (wtO w), Fintype.sum_option]
  simp only [wtO, Option.elim]
  ring

/-- The basis `dY_1, …, dY_N, dτ` of `Ω_{B′/k}` in the étale local model, with the coordinates of
`d(ψ p)` and the `t`-degrees of the coordinates of the differential of a homogeneous element. -/
theorem exists_rees_basis {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]
    {r : ℕ} [NeZero r] (ℬ : ZMod r → Submodule k B) [GradedAlgebra ℬ] {N : ℕ}
    (w : Fin N → ZMod r)
    [Algebra (MvPolynomial (Fin N) k) B] [IsScalarTower k (MvPolynomial (Fin N) k) B]
    (hf : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
    (hI : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
    (hE : Algebra.Etale (MvPolynomial (Fin N) k) B)
    (ψ : MvPolynomial (Option (Fin N)) k →ₐ[k] weightedReesAdjoin ℬ 1)
    (hψτ : (ψ (MvPolynomial.X none) : B[T;T⁻¹]) = T (-1))
    (hψY : ∀ i, (ψ (MvPolynomial.X (some i)) : B[T;T⁻¹]) =
      C (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)) * T ((w i).val : ℤ)) :
    ∃ b : Module.Basis (Fin (N + 1)) (weightedReesAdjoin ℬ 1) Ω[weightedReesAdjoin ℬ 1⁄k],
      (∀ j, b j = D k (weightedReesAdjoin ℬ 1) (ψ (MvPolynomial.X (finSuccEquivLast j)))) ∧
      (∀ (p : MvPolynomial (Option (Fin N)) k) (j : Fin (N + 1)),
        b.repr (D k (weightedReesAdjoin ℬ 1) (ψ p)) j =
          ψ (MvPolynomial.pderiv (finSuccEquivLast j) p)) ∧
      ∀ (e : ℤ), ∀ x ∈ reesTPiece ℬ 1 e, ∀ j,
        b.repr (D k (weightedReesAdjoin ℬ 1) x) j ∈
          reesTPiece ℬ 1 (e - wtO w (finSuccEquivLast j)) := by
  obtain ⟨ψ', hψ'τ, hψ'Y, hEt⟩ := weightedReesEtaleOverMonomial k B r ℬ (Fin N) w hf hI hE
  have hψ : ψ = ψ' := by
    refine MvPolynomial.algHom_ext fun o => Subtype.ext ?_
    cases o with
    | none => rw [hψτ, hψ'τ]
    | some i => rw [hψY, hψ'Y]
  subst hψ
  let _ : Algebra (MvPolynomial (Option (Fin N)) k) (weightedReesAdjoin ℬ 1) :=
    ψ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Option (Fin N)) k) (weightedReesAdjoin ℬ 1) :=
    IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have hEt' : Algebra.Etale (MvPolynomial (Option (Fin N)) k) (weightedReesAdjoin ℬ 1) := hEt
  let b0 := etaleBasis k (Option (Fin N)) (weightedReesAdjoin ℬ 1)
  have hb0 : ∀ (p : MvPolynomial (Option (Fin N)) k) (i : Option (Fin N)),
      b0.repr (D k (weightedReesAdjoin ℬ 1) (ψ p)) i = ψ (MvPolynomial.pderiv i p) :=
    fun p i => etaleBasis_repr_D k (Option (Fin N)) (weightedReesAdjoin ℬ 1) p i
  refine ⟨b0.reindex finSuccEquivLast.symm, fun j => ?_, fun p j => ?_, fun e x hx j => ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact etaleBasis_apply k (Option (Fin N)) (weightedReesAdjoin ℬ 1) _
  · rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    exact hb0 p _
  · rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    exact rees_hom_diff ℬ w ψ b0 hf hI hψτ hψY hb0 e x hx _

theorem reesEtaleTopFormEquiv : ReesEtaleTopFormEquiv.{u} := by
  intro k _ B _ _ r _ ℬ _ N w _ _ hf hI hE ψ hψτ hψY
  obtain ⟨b, hbj, -, hD⟩ := exists_rees_basis ℬ w hf hI hE ψ hψτ hψY
  have hX : ∀ o, ψ (MvPolynomial.X o) ∈ reesTPiece ℬ 1 (wtO w o) := fun o =>
    psi_mem_reesTPiece ℬ w ψ hψτ hψY (MvPolynomial.isWeightedHomogeneous_X k (wtO w) o)
  refine ⟨topEquiv b, ?_, ?_, ?_⟩
  · rw [topEquiv_apply, ← funext hbj]
    exact topCoeff_topForm b
  · intro m y hy
    rw [topEquiv_apply, ← sum_wtO w]
    exact topCoeff_mem_of_mem_piece (reesTPiece ℬ 1) b (fun j => wtO w (finSuccEquivLast j))
      (one_mem_reesTPiece ℬ) (mul_mem_reesTPiece ℬ) hD m hy
  · intro m g hg
    rw [topEquiv_symm_apply]
    rw [← sum_wtO w] at hg
    exact smul_topForm_mem_piece (reesTPiece ℬ 1) b (fun j => wtO w (finSuccEquivLast j))
      (fun j => ψ (MvPolynomial.X (finSuccEquivLast j))) hbj (fun j => hX _) m hg

theorem reesOmegaCechLocalModel : ReesOmegaCechLocalModel.{u} := by
  intro k _ B _ _ r _ ℬ _ N w _ _ hf hI hE y hy n hn p
  obtain ⟨ψ, hψτ, hψY, -⟩ := weightedReesEtaleOverMonomial k B r ℬ (Fin N) w hf hI hE
  obtain ⟨Φ, -, h1, h2⟩ := reesEtaleTopFormEquiv k B r ℬ N w hf hI hE ψ hψτ hψY
  set δ : ℤ := ∑ i, ((w i).val : ℤ) - 1 with hδ
  rw [locCechExactOfLinearEquiv (weightedReesAdjoin ℬ 1) {i : Fin N // w i ≠ 0} y _ _ Φ
    (kaehlerTopPiece k (reesTPiece ℬ 1) (N + 1)) (fun m' => reesTPiece ℬ 1 (m' - δ))
    (fun i => ((w i.1).val : ℤ)) (fun m' y hy => h1 m' y hy) (fun m' g hg => h2 m' g hg) n p]
  have heq : locCechPiece y (weightedReesAdjoin ℬ 1) (fun m' => reesTPiece ℬ 1 (m' - δ))
      (fun i => ((w i.1).val : ℤ)) n =
    locCechPiece y (weightedReesAdjoin ℬ 1) (reesTPiece ℬ 1)
      (fun i => ((w i.1).val : ℤ)) (n - δ) := by
    funext σ
    unfold locCechPiece
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, q, hq, h⟩
      refine ⟨c, q, ?_, h⟩
      rwa [show n - δ + c * ∑ i ∈ σ, ((w i.1).val : ℤ) =
        n + c * ∑ i ∈ σ, ((w i.1).val : ℤ) - δ from by ring]
    · rintro ⟨c, q, hq, h⟩
      refine ⟨c, q, ?_, h⟩
      rwa [show n - δ + c * ∑ i ∈ σ, ((w i.1).val : ℤ) =
        n + c * ∑ i ∈ σ, ((w i.1).val : ℤ) - δ from by ring] at hq
  rw [heq]
  refine reesCechLocalModel k B r ℬ N w hf hI hE y hy (n - δ) ?_ p
  have hsum : ∑ i : {i : Fin N // w i ≠ 0}, ((w i.1).val : ℤ) = ∑ i, ((w i).val : ℤ) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => w i ≠ 0) (fun x => by simp)
      (fun i => ((w i).val : ℤ))]
    refine Finset.sum_filter_of_ne fun i _ hi h0 => hi ?_
    rw [h0]
    simp
  rw [hsum, hδ]
  linarith

end QHKernels.RationalOmega3

end
