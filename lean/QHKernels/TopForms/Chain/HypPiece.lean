module

/-
TopForms/Chain/HypPiece.lean — `Spec.HypOmegaPieceEqKaehlerTopPiece`: for a hypersurface
`R = k[x_0..x_M]/(f)` the subgroup `hypOmegaPiece 𝒜 w n` (generators
`a · dx_0 ∧ … (omit i) … ∧ dx_M`) is the degree-`n` part `kaehlerTopPieceInt k 𝒜 M n` of
`⋀^M Ω_{R/k}`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import QHKernels.TopForms.Hypersurface.HypOmega

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec QHKernels.RationalOmega MvPolynomial

universe u

section

variable {k : Type u} [Field k] {M : ℕ} (w : Fin (M + 1) → ℕ) {f : MvPolynomial (Fin (M + 1)) k}
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
  (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (X i) ∈ 𝒜 (w i))

include hx in
/-- A homogeneous element of degree `e` is the class of a weighted homogeneous polynomial of
degree `e`. -/
theorem exists_homogeneous_lift {e : ℕ} {b : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}}
    (hb : b ∈ 𝒜 e) :
    ∃ g : MvPolynomial (Fin (M + 1)) k, IsWeightedHomogeneous w g e ∧
      Ideal.Quotient.mk (Ideal.span {f}) g = b := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨∑ c ∈ p.support.filter (fun c => Finsupp.weight w c = e), monomial c (p.coeff c),
    ?_, ?_⟩
  · refine (mem_weightedHomogeneousSubmodule k w e _).1 (sum_mem fun c hc => ?_)
    exact (mem_weightedHomogeneousSubmodule k w e _).2
      (isWeightedHomogeneous_monomial w c _ (Finset.mem_filter.1 hc).2)
  · have h1 : GradedRing.proj 𝒜 e (Ideal.Quotient.mk (Ideal.span {f}) p) =
        Ideal.Quotient.mk (Ideal.span {f}) p := by
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same 𝒜 hb
    rw [← h1]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc := mk_mem_of_isWeightedHomogeneous w 𝒜 hx
      (isWeightedHomogeneous_monomial w c (p.coeff c) rfl)
    split_ifs with h
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (h ▸ hc)]
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hc h]

include hx in
theorem mk_pderiv_zero_or_mem {g : MvPolynomial (Fin (M + 1)) k} {e : ℕ}
    (hg : IsWeightedHomogeneous w g e) (l : Fin (M + 1)) :
    Ideal.Quotient.mk (Ideal.span {f}) (pderiv l g) = 0 ∨
      (w l ≤ e ∧ Ideal.Quotient.mk (Ideal.span {f}) (pderiv l g) ∈ 𝒜 (e - w l)) := by
  rcases lt_or_ge e (w l) with hi | hi
  · left
    rw [pderiv_eq_zero_of_lt w hg l hi, map_zero]
  · exact Or.inr ⟨hi, mk_mem_of_isWeightedHomogeneous w 𝒜 hx
      (IsWeightedHomogeneous.pderiv hg (Nat.sub_add_cancel hi))⟩

omit [GradedAlgebra 𝒜] in
/-- `a · dx_{φ 1} ∧ … ∧ dx_{φ M}` lies in `hypOmegaPiece`. -/
theorem smul_ιMulti_dx_mem {q : ℕ} {a : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}}
    (ha : a ∈ 𝒜 q) (φ : Fin M → Fin (M + 1)) (n : ℤ)
    (hn : (q : ℤ) + ∑ j, (w (φ j) : ℤ) = n) :
    a • exteriorPower.ιMulti (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) M
        (fun j : Fin M => KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
          (Ideal.Quotient.mk (Ideal.span {f}) (X (φ j)))) ∈ hypOmegaPiece 𝒜 w n := by
  by_cases hφ : Function.Injective φ
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range φ := by
      by_contra hcon
      push Not at hcon
      have h1 := Fintype.card_le_of_surjective φ hcon
      simp at h1
    have hex : ∀ j, ∃ z, i.succAbove z = φ j := fun j =>
      Fin.exists_succAbove_eq (fun h => hi ⟨j, h⟩)
    choose g hg using hex
    have ginj : Function.Injective g := fun j j' h => hφ (by rw [← hg j, ← hg j', h])
    let π : Equiv.Perm (Fin M) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj)
    have hπ : ∀ j, π j = g j := fun j => rfl
    have h1 : (fun j : Fin M => KaehlerDifferential.D k
          (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
          (Ideal.Quotient.mk (Ideal.span {f}) (X (φ j)))) =
        (fun j : Fin M => KaehlerDifferential.D k
          (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
          (Ideal.Quotient.mk (Ideal.span {f}) (X (i.succAbove j)))) ∘ π := by
      funext j
      rw [Function.comp_apply, hπ, hg]
    have h2 : ∑ j, (w (φ j) : ℤ) = ∑ j, (w (i.succAbove j) : ℤ) := by
      rw [← Equiv.sum_comp π (fun j => (w (i.succAbove j) : ℤ))]
      exact Finset.sum_congr rfl fun j _ => by rw [hπ, hg]
    have h3 := Fin.sum_univ_succAbove (fun l => (w l : ℤ)) i
    have hgen : a • hypOmegaGen k M f i ∈ hypOmegaPiece 𝒜 w n :=
      AddSubgroup.subset_closure ⟨i, q, a, ha, by rw [h3, ← h2]; omega, rfl⟩
    rw [h1, AlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]
      exact hgen
    · rw [hs, Units.neg_smul, one_smul, smul_neg]
      exact neg_mem hgen
  · rw [Function.Injective] at hφ
    push Not at hφ
    obtain ⟨j, j', hjj, hne⟩ := hφ
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hjj]) hne, smul_zero]
    exact zero_mem _

end

theorem hypOmegaPieceEqKaehlerTopPiece : QHKernels.Spec.HypOmegaPieceEqKaehlerTopPiece.{u} := by
  intro k _ M w f 𝒜 _ hx n
  classical
  apply le_antisymm
  · rw [hypOmegaPiece, AddSubgroup.closure_le]
    rintro y ⟨i, q, a, ha, hq, rfl⟩
    have h3 := Fin.sum_univ_succAbove (fun l => (w l : ℤ)) i
    have hn : 0 ≤ n := by
      have : (0 : ℤ) ≤ ∑ j, (w (i.succAbove j) : ℤ) := Finset.sum_nonneg fun j _ => by positivity
      omega
    have hk : kaehlerTopPieceInt k 𝒜 M n = kaehlerTopPiece k 𝒜 M n.toNat := by
      simp [kaehlerTopPieceInt, hn]
    rw [hk]
    refine AddSubgroup.subset_closure ⟨q, a, fun j => w (i.succAbove j),
      fun j => Ideal.Quotient.mk (Ideal.span {f}) (X (i.succAbove j)), ha, fun j => hx _, ?_, rfl⟩
    have h4 : ((q + ∑ j, w (i.succAbove j) : ℕ) : ℤ) = n := by
      push_cast
      omega
    change q + ∑ j, w (i.succAbove j) = n.toNat
    omega
  · rw [kaehlerTopPieceInt]
    split_ifs with hn
    · rw [kaehlerTopPiece, AddSubgroup.closure_le]
      rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
      have hex := fun j => exists_homogeneous_lift w 𝒜 hx (hb j)
      choose g hg hgb using hex
      have hD : (fun j => KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
          (b j)) = fun j => ∑ l, Ideal.Quotient.mk (Ideal.span {f}) (pderiv l (g j)) •
            KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
              (Ideal.Quotient.mk (Ideal.span {f}) (X l)) := by
        funext j
        rw [← hgb j, D_mk, dxMap, Fintype.linearCombination_apply]
        rfl
      rw [hD, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum, Finset.smul_sum]
      refine sum_mem fun r _ => ?_
      by_cases hz : ∃ j, Ideal.Quotient.mk (Ideal.span {f}) (pderiv (r j) (g j)) = 0
      · obtain ⟨j, hj⟩ := hz
        have hv0 : Ideal.Quotient.mk (Ideal.span {f}) (pderiv (r j) (g j)) •
            KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
              (Ideal.Quotient.mk (Ideal.span {f}) (X (r j))) = 0 := by
          have h := sub_smul (0 : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) 0
            (KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
              (Ideal.Quotient.mk (Ideal.span {f}) (X (r j))))
          rw [sub_self, sub_self] at h
          rw [hj]
          exact h
        rw [MultilinearMap.map_coord_zero _ j hv0, smul_zero]
        exact zero_mem _
      · push Not at hz
        rw [MultilinearMap.map_smul_univ, smul_smul]
        simp only [RingHom.id_apply]
        have hc : ∀ j, w (r j) ≤ e j ∧
            Ideal.Quotient.mk (Ideal.span {f}) (pderiv (r j) (g j)) ∈ 𝒜 (e j - w (r j)) :=
          fun j => (mk_pderiv_zero_or_mem w 𝒜 hx (hg j) (r j)).resolve_left (hz j)
        have hp := SetLike.prod_mem_graded 𝒜 (fun j => e j - w (r j))
          (fun j => Ideal.Quotient.mk (Ideal.span {f}) (pderiv (r j) (g j)))
          (F := Finset.univ) (fun j _ => (hc j).2)
        refine smul_ιMulti_dx_mem w 𝒜 (SetLike.mul_mem_graded ha hp) r n ?_
        have h5 : ∑ j, (e j - w (r j)) + ∑ j, w (r j) = ∑ j, e j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hc j).1
        have h6 : ((q + ∑ j, (e j - w (r j)) + ∑ j, w (r j) : ℕ) : ℤ) = n := by
          rw [add_assoc, h5, hq]
          exact Int.toNat_of_nonneg hn
        push_cast at h6 ⊢
        exact h6
    · exact bot_le

end QHKernels.RationalOmega2

end
