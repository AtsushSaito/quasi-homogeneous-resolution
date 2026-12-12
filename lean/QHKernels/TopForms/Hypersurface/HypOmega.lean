module

/-
TopForms/Hypersurface/HypOmega.lean — (W-d, ring level) `Spec.HypersurfaceOmegaCechIff` and
`Spec.HypersurfacePuncturedOmegaCech`: on the punctured cone of a hypersurface the Čech complex
of `⋀^M Ω_{R/k}` in degree `n` is the Čech complex of `R` in degree `n + d - Σw` (residue map,
Jacobian condition), and it has no cohomology in positive degrees at the positions `≥ 2`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.Hypersurface.Twist
public import QHKernels.TopForms.Hypersurface.Residue
public import QHKernels.TopForms.Hypersurface.Jacobian
public import QHKernels.StructureSheaf.HypCech
public import QHKernels.Resolution.M2Proj
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

namespace QHKernels.RationalOmega

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalO

universe u

section

variable {k : Type u} [Field k] {N : ℕ} (w : Fin N → ℕ) {d : ℕ} {f : MvPolynomial (Fin N) k}
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
  (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))

include hx in
/-- The class of a weighted homogeneous polynomial of degree `e` lies in `𝒜 e`. -/
theorem mk_mem_of_isWeightedHomogeneous {p : MvPolynomial (Fin N) k} {e : ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous w p e) :
    Ideal.Quotient.mk (Ideal.span {f}) p ∈ 𝒜 e := by
  rw [p.as_sum, map_sum]
  refine sum_mem fun b hb => ?_
  have h1 := map_monomial_mem w 𝒜 (Ideal.Quotient.mkₐ k (Ideal.span {f})) hx b (p.coeff b)
  rw [hp (MvPolynomial.mem_support_iff.mp hb)] at h1
  exact h1

omit [GradedAlgebra 𝒜] in
theorem pderiv_eq_zero_of_lt (hf : MvPolynomial.IsWeightedHomogeneous w f d) (i : Fin N)
    (hi : d < w i) : MvPolynomial.pderiv i f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hwb : Finsupp.weight w b = d := hf (MvPolynomial.mem_support_iff.mp hb)
  have hbi : b i = 0 := by
    by_contra h0
    have h1 : b i * w i ≤ Finsupp.weight w b := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.single_le_sum (f := fun j => b j • w j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : w i ≤ b i * w i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
    omega
  rw [MvPolynomial.pderiv_monomial, hbi, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero]

include hx in
theorem mk_pderiv_mem (hf : MvPolynomial.IsWeightedHomogeneous w f d) (i : Fin N) :
    Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv i f) ∈
      natPieceInt 𝒜 ((d : ℤ) - w i) := by
  rcases lt_or_ge d (w i) with hi | hi
  · rw [pderiv_eq_zero_of_lt w hf i hi, map_zero]
    exact zero_mem _
  · exact mem_natPieceInt_of 𝒜 (e := d - w i) (h := by omega)
      (mk_mem_of_isWeightedHomogeneous w 𝒜 hx
        (MvPolynomial.IsWeightedHomogeneous.pderiv hf (Nat.sub_add_cancel hi)))

end

theorem neg_one_pow_mul_self {A : Type*} [CommRing A] (l : ℕ) (a : A) :
    a = (-1) ^ l * ((-1) ^ l * a) := by
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem hypersurfaceOmegaCechIff : HypersurfaceOmegaCechIff.{u} := by
  intro k _ M w d f hf 𝒜 _ hx hjac n p hp
  obtain ⟨ρ, hρ, hker⟩ := hypersurfaceResidueMap k M f
  let v : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} := fun i =>
    (-1) ^ (i : ℕ) * Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv i f)
  have hv : ∀ i, v i ∈ natPieceInt 𝒜 ((d : ℤ) - w i) := fun i => by
    have h := mk_pderiv_mem w 𝒜 hx hf i
    rcases neg_one_pow_eq_or (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) (i : ℕ) with h1 | h1
    · simp only [v, h1, one_mul]; exact h
    · simp only [v, h1, neg_one_mul]; exact neg_mem h
  have hker' : ∀ (i : Fin (M + 1)) (y : ⋀[MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}]^M
      Ω[(MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})⁄k]), ρ y = 0 → v i • y = 0 :=
    fun i y hy => by
      simp only [v]
      rw [mul_smul, hker i y hy, smul_zero]
  have hjac' : ∀ j : Fin (M + 1), ∃ m : ℕ,
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X j) ^ m ∈ Ideal.span (Set.range v) := by
    intro j
    obtain ⟨m, hm⟩ := hjac j
    refine ⟨m, (Ideal.span_le.mpr ?_) hm⟩
    rintro _ ⟨l, rfl⟩
    have e1 : Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f) =
        (-1) ^ (l : ℕ) * v l := by
      exact neg_one_pow_mul_self (l : ℕ) _
    change Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f) ∈
      Ideal.span (Set.range v)
    rw [e1]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  exact locCechExactAt_genPiece_iff 𝒜
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) v (hypOmegaGen k M f) w
    (∑ l, (w l : ℤ)) d ρ hx hv hρ hker' hjac' n p hp

/-- The Čech complex of a hypersurface ring `R = k[x]/(f)` on the classes of the variables is
exact in every degree `n > d - Σw` at every position `p ≥ 2`. -/
theorem hypLocCechExactAt_of_gt (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
    (f : MvPolynomial (Fin N) k) (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0)
    (hd : 0 < d) (hN : 3 ≤ N) (hw : ∀ i, 0 < w i)
    [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
    (hx0 : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
    (n : ℤ) (hn : (d : ℤ) - ∑ i, (w i : ℤ) < n) (p : ℕ) (hp : 2 ≤ p) :
    LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
      (MvPolynomial (Fin N) k ⧸ Ideal.span {f})
      (locCechPiece (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
        (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) (natPieceInt 𝒜)
        (fun i => (w i : ℤ)) n) p := by
  classical
  obtain ⟨hlow, htop, -⟩ := QHKernels.GradedCech.hypersurfaceLocalCohomology k N w d f hf hf0 hd
    (by omega) 𝒜 hx hx0
  have hB := fun (q : ℕ) =>
    localCohPieceIffLocCech (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) _ 𝒜 (Fin N)
      (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hx0 q n
  rcases lt_trichotomy p N with hlt | rfl | hgt
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    refine (hB q).mp ?_
    by_cases hq : q + 3 < N
    · exact hlow (q + 1) (by omega) n
    · have h1 := htop n hn
      have e1 : N - 2 = q + 1 := by omega
      rwa [e1] at h1
  · have h4 := locCechExactAt_iff_amb
      (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
      (algebraMap (MvPolynomial (Fin p) k ⧸ Ideal.span {f})
        (FractionRing (MvPolynomial (Fin p) k ⧸ Ideal.span {f})))
      (IsFractionRing.injective _ _) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n p
    rw [Finset.filter_true_of_mem fun j _ => hx0 j] at h4
    exact h4.mpr (hypAmbCechExactTop k p w d f hf hf0 hw 𝒜 hx hx0 n)
  · exact locCechExactAt_of_card_lt _ _ _ p (by rw [Fintype.card_fin]; exact hgt)

theorem hypersurfacePuncturedOmegaCech : HypersurfacePuncturedOmegaCech.{u} := by
  intro k _ M w d f hf hf0 hd hM hw _ 𝒜 _ hx hx0 hQ n hn p hp
  have hjac : ∀ i : Fin (M + 1), ∃ m : ℕ,
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range fun l : Fin (M + 1) =>
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f)) := fun i =>
    hypersurfaceJacobianOfSmooth k (M + 1) f hf0 _
      (RouteC.puncturedSmoothAway k _ 𝒜 hQ _
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (hw i) (hx i)))
  rw [hypersurfaceOmegaCechIff k M w d f hf 𝒜 hx hjac n p hp]
  exact hypLocCechExactAt_of_gt k (M + 1) w d f hf hf0 hd (by omega) hw 𝒜 hx hx0 _ (by omega) p hp

end QHKernels.RationalOmega

end
