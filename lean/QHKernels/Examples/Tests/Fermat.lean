module

/-
Examples/Tests/Fermat.lean — tests T1 of Spec/Tests.lean: Fermat-type hypersurfaces with AT MOST ONE
exponent zero in `k` (domain, classes of the variables, `QHSetting`), and
`HypersurfaceRationalBoth` for them.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Argument.  Primality: as in Examples/Rational/Domain.lean (Eisenstein in the variable `x_0`), but
the prime `p` with `p ∣ g`, `p² ∤ g` is found with the derivative in a variable `x_j`, `j ≥ 1`,
whose exponent is non-zero in `k`; among the indices `1, 2` there is one.  Smoothness: the
punctured cone is covered by the charts `D(x_i)` with `a_i ≠ 0` in `k`.
-/
public import QHKernels.Spec.Tests
public import QHKernels.Examples.Rational.Main
public import QHKernels.TopForms.StepFine.FinalMain

@[expose] public section

namespace QHKernels.Tests

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational AlgebraicGeometry
  CategoryTheory

universe u

variable (k : Type u) [Field k]

/-- A prime `p` with `p ∣ g`, `p² ∤ g` for `g = ∑ X i ^ a i`, given ONE index `j0` with
`a j0 ≠ 0` in `k` and another index. -/
theorem exists_prime_dvd_fermatEq' {n : ℕ} (a : Fin n → ℕ) (ha' : ∀ i, a i ≠ 0)
    {j0 j1 : Fin n} (h01 : j0 ≠ j1) (hj0 : (a j0 : k) ≠ 0) :
    ∃ p : MvPolynomial (Fin n) k, Prime p ∧ p ∣ fermatEq k a ∧ ¬ p ^ 2 ∣ fermatEq k a := by
  obtain ⟨p, hpirr, hpg⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_fermatEq k a ha')
    (fermatEq_ne_zero k a ha' j0)
  have hp : Prime p := hpirr.prime
  refine ⟨p, hp, hpg, ?_⟩
  rintro ⟨h, hh⟩
  have hd : p ∣ MvPolynomial.pderiv j0 (fermatEq k a) := by
    rw [hh, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
    refine ⟨2 * MvPolynomial.pderiv j0 p * h + p * MvPolynomial.pderiv j0 h, ?_⟩
    push_cast
    ring
  rw [pderiv_fermatEq, IsUnit.dvd_mul_left
    ((isUnit_iff_ne_zero.mpr hj0).map MvPolynomial.C)] at hd
  have hX : p ∣ MvPolynomial.X j0 := hp.dvd_of_dvd_pow hd
  have hass : Associated p (MvPolynomial.X j0) :=
    hpirr.associated_of_dvd (MvPolynomial.prime_X (R := k) (i := j0)).irreducible hX
  exact not_X_dvd_fermatEq k a ha' h01 (hass.symm.dvd.trans hpg)

theorem prime_fermatEq_succ' {n : ℕ} (a : Fin (n + 1) → ℕ) (ha' : ∀ i, a i ≠ 0)
    {j0 j1 : Fin n} (h01 : j0 ≠ j1) (hj0 : (a j0.succ : k) ≠ 0) : Prime (fermatEq k a) := by
  obtain ⟨p, hp, hpg, hp2⟩ := exists_prime_dvd_fermatEq' k (fun i : Fin n => a i.succ)
    (fun i => ha' i.succ) h01 hj0
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmonic := Polynomial.monic_X_pow_add_C (fermatEq k fun i : Fin n => a i.succ) (ha' 0)
  have hirr : Irreducible (MvPolynomial.finSuccEquiv k n (fermatEq k a)) := by
    rw [finSuccEquiv_fermatEq]
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact (Ideal.ne_top_iff_one _).mp hP.ne_top
    · intro m hm
      rw [Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero (ha' 0))] at hm
      have hm' : m ≠ a 0 := (Nat.cast_lt.mp hm).ne
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm', zero_add,
        Polynomial.coeff_C]
      split_ifs
      · exact Ideal.mem_span_singleton.mpr hpg
      · exact zero_mem _
    · rw [Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero (ha' 0))]
      exact_mod_cast Nat.pos_of_ne_zero (ha' 0)
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ha' 0).symm, zero_add,
        Polynomial.coeff_C_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hp2
  exact (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv k n)).mp hirr.prime

/-- `∑ X i ^ a i` is prime when `N ≥ 3`, all `a i ≥ 1` and at most one `a i` is zero in `k`. -/
theorem prime_fermatEq_almost {N : ℕ} (hN : 3 ≤ N) (a : Fin N → ℕ) (ha' : ∀ i, a i ≠ 0)
    (ha : ∀ i j, i ≠ j → (a i : k) ≠ 0 ∨ (a j : k) ≠ 0) : Prime (fermatEq k a) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [j0, j1])
  have hs : j0.succ ≠ j1.succ := fun h => h01 (Fin.succ_injective _ h)
  rcases ha _ _ hs with h | h
  · exact prime_fermatEq_succ' k a ha' h01 h
  · exact prime_fermatEq_succ' k a ha' h01.symm h

/-- Target for `Spec.FermatAlmostIsDomain`. -/
theorem fermatAlmostIsDomain : Spec.FermatAlmostIsDomain.{u} := by
  intro k _ N a hN ha' ha
  have hp := prime_fermatEq_almost k hN a ha' ha
  have : (Ideal.span {fermatEq k a}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine ⟨Ideal.Quotient.isDomain _, fun i h => ?_⟩
  have hdvd : fermatEq k a ∣ MvPolynomial.X i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hass : Associated (fermatEq k a) (MvPolynomial.X i) :=
    hp.irreducible.associated_of_dvd (MvPolynomial.prime_X (R := k) (i := i)).irreducible hdvd
  obtain ⟨j, hj⟩ : ∃ j : Fin N, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h'; exact absurd (congrArg Fin.val h') (by simp)⟩
    · exact ⟨_, h0⟩
  exact not_X_dvd_fermatEq k a ha' hj hass.symm.dvd

section Cover

variable {k} {N : ℕ} (I : Ideal (MvPolynomial (Fin N) k))
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜] {w : Fin N → ℕ}
  (hw : ∀ i, 0 < w i) (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))

include hw hx

/-- `QHSetting` from smooth charts `D(x_i)`, `i ∈ T`, when the `x_i`, `i ∈ T`, generate the ideal
of the variables up to radical. -/
theorem qhSetting_of_smooth_charts_of_radical (T : Set (Fin N))
    (hT : ∀ j, Ideal.Quotient.mk I (MvPolynomial.X j) ∈
      (Ideal.span ((fun i => Ideal.Quotient.mk I (MvPolynomial.X i)) '' T)).radical)
    (hs : ∀ i ∈ T, Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk I (MvPolynomial.X i)))) :
    QHSetting k (MvPolynomial (Fin N) k ⧸ I) 𝒜 := by
  refine ⟨inferInstance, degree_zero_eq I 𝒜 hw hx, ?_⟩
  have hcov : puncturedSpec 𝒜 = ⨆ i : T,
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (MvPolynomial.X (i : Fin N))) :
        (Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I))).Opens) := by
    rw [puncturedSpec_eq_iSup I 𝒜 hw hx]
    apply le_antisymm
    · refine iSup_le fun j p hp => ?_
      have hp' : Ideal.Quotient.mk I (MvPolynomial.X j) ∉ p.asIdeal := hp
      have hex : ∃ i ∈ T, Ideal.Quotient.mk I (MvPolynomial.X i) ∉ p.asIdeal := by
        by_contra hall
        push Not at hall
        have hle : Ideal.span ((fun i => Ideal.Quotient.mk I (MvPolynomial.X i)) '' T) ≤
            p.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hall i hi)
        exact hp' (p.isPrime.radical_le_iff.mpr hle (hT j))
      obtain ⟨i, hi, hip⟩ := hex
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hip⟩
    · exact iSup_le fun i => le_iSup (fun j : Fin N => (PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk I (MvPolynomial.X j)) :
          (Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ I))).Opens)) (i : Fin N)
  rw [hcov]
  exact smooth_ι_iSup _ _ fun i => smooth_basicOpen_ι _ (hs i i.2)

end Cover

/-- The class of `x_j` is nilpotent modulo the classes of the `x_i`, `i ∈ T`, if every index
other than `j` lies in `T`. -/
theorem fermatGen_mem_radical {N : ℕ} (a : Fin N → ℕ) (ha' : ∀ i, a i ≠ 0) (T : Set (Fin N))
    (j : Fin N) (hT : ∀ i, i ≠ j → i ∈ T) :
    Ideal.Quotient.mk (Ideal.span {fermatEq k a}) (MvPolynomial.X j) ∈
      (Ideal.span ((fun i => Ideal.Quotient.mk (Ideal.span {fermatEq k a})
        (MvPolynomial.X i)) '' T)).radical := by
  refine ⟨a j, ?_⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {fermatEq k a}) (fermatEq k a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h2 : Ideal.Quotient.mk (Ideal.span {fermatEq k a}) (∑ i, MvPolynomial.X i ^ a i) =
      ∑ i, Ideal.Quotient.mk (Ideal.span {fermatEq k a}) (MvPolynomial.X i) ^ a i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _
  have h0 := h2.symm.trans h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
  rw [eq_neg_of_add_eq_zero_left h0]
  refine neg_mem (Ideal.sum_mem _ fun i hi => ?_)
  rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (ha' i)), pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hT i (Finset.ne_of_mem_erase hi), rfl⟩)

/-- Target for `Spec.FermatAlmostQHSetting`. -/
theorem fermatAlmostQHSetting : Spec.FermatAlmostQHSetting.{u} := by
  intro k _ N a ha' ha 𝒜 _ w hw hx
  refine qhSetting_of_smooth_charts_of_radical _ 𝒜 hw hx {i | (a i : k) ≠ 0} (fun j => ?_)
    fun i hi => smooth_away_fermatGen k a i hi
  by_cases hj : (a j : k) ≠ 0
  · exact Ideal.le_radical (Ideal.subset_span ⟨j, hj, rfl⟩)
  · exact fermatGen_mem_radical k a ha' _ j fun i hij => (ha i j hij).resolve_right hj

/-- Target for `Spec.FermatAlmostBoth`. -/
theorem fermatAlmostBoth : Spec.FermatAlmostBoth.{u} := by
  intro k _ N a w d hN ha hd h 𝒜 _ hx
  have hw : ∀ i, 0 < w i := by
    intro i
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := h i
    rw [h0, mul_zero] at this
    omega
  have ha' : ∀ i, a i ≠ 0 := by
    intro i h0
    have := h i
    rw [h0, zero_mul] at this
    omega
  obtain ⟨hdom, hne⟩ := fermatAlmostIsDomain k N a hN ha' ha
  exact RationalOmega5.hypersurfaceRationalBoth k N w d (fermatEq k a)
    (isWeightedHomogeneous_fermatEq k a w d h) (prime_fermatEq_almost k hN a ha' ha).ne_zero hd hN
    hw 𝒜 hx hne (fermatAlmostQHSetting k N a ha' ha 𝒜 w hw hx)

end QHKernels.Tests

end
