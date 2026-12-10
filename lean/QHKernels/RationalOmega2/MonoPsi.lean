module

/-
RationalOmega2/MonoPsi.lean — the monomial model of Lemma K-ω, the map `ψ`:
`Spec.KOmegaMonoPsi` (`dX ∧ dτ = τ^{Σω} dY ∧ dτ` for `X_i = Y_i τ^{ω_i}`) and
`Spec.KOmegaMonoDegreeZero` (the top forms of `t`-degree `0` are the `g · ψ(dX)`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/

public import QHKernels.RationalOmega2.PolyTop
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec MvPolynomial

universe u

theorem kOmegaMonoPsi : KOmegaMonoPsi.{u} := by
  intro k _ N ω
  have h := eq_topCoeff_smul k (N + 1) (exteriorPower.ιMulti (MvPolynomial (Fin (N + 1)) k) (N + 1)
      (fun j => KaehlerDifferential.D k (MvPolynomial (Fin (N + 1)) k)
        (Fin.lastCases (MvPolynomial.X (Fin.last N))
          (fun i => MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last N) ^ ω i) j)))
  rw [topCoeff_ιMulti_D] at h
  rw [h]
  congr 1
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_castSucc, ← Finset.prod_pow_eq_pow_sum]
    simp [Derivation.leibniz, Derivation.leibniz_pow]
  · intro i j hij
    have hij' : i < j := hij
    induction j using Fin.lastCases with
    | last =>
      simp [pderiv_X_of_ne (ne_of_gt hij')]
    | cast j =>
      have h1 : i ≠ Fin.last N := ne_of_lt (lt_of_lt_of_le hij' (Fin.le_last _))
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne (ne_of_gt hij'),
        pderiv_X_of_ne h1.symm]

section DegreeZero

variable (k : Type u) [CommRing k] (N : ℕ) (ω : Fin N → ℕ)

/-- The weight of a monomial for the weights `ω_i` (`i < N`) and `-1` (the last variable). -/
theorem weight_lastCases (m : Fin (N + 1) →₀ ℕ) :
    Finsupp.weight (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) m =
      ∑ i : Fin N, (m i.castSucc : ℤ) * ω i - m (Fin.last N) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fin.sum_univ_castSucc]
  simp
  ring

theorem sum_lastCases :
    ∑ i, (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) i =
      (∑ i, ω i : ℕ) - 1 := by
  rw [Fin.sum_univ_castSucc]
  simp
  ring

/-- A polynomial of weight `-δ` is `τ^δ` times a polynomial of weight `0`. -/
theorem exists_eq_pow_mul (δ : ℕ) (p : MvPolynomial (Fin (N + 1)) k)
    (hp : IsWeightedHomogeneous
      (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) p (-(δ : ℤ))) :
    ∃ g, IsWeightedHomogeneous
        (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) g 0 ∧
      p = X (Fin.last N) ^ δ * g := by
  classical
  set s : Fin (N + 1) →₀ ℕ := Finsupp.single (Fin.last N) δ with hs
  have hws : Finsupp.weight (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) s
      = -(δ : ℤ) := by
    rw [weight_lastCases]
    simp [hs]
  have hmod : modMonomial p s = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    change _ = (0 : k)
    by_cases hle : s ≤ m
    · exact coeff_modMonomial_of_le p hle
    · rw [coeff_modMonomial_of_not_le p hle]
      by_contra hne
      have hw := hp hne
      rw [weight_lastCases] at hw
      apply hle
      intro i
      by_cases hi : i = Fin.last N
      · subst hi
        have h0 : (0 : ℤ) ≤ ∑ i : Fin N, (m i.castSucc : ℤ) * ω i :=
          Finset.sum_nonneg fun i _ => by positivity
        simp only [hs, Finsupp.single_eq_same]
        omega
      · simp [hs, Finsupp.single_eq_of_ne hi]
  refine ⟨divMonomial p s, ?_, ?_⟩
  · intro m hm
    rw [coeff_divMonomial] at hm
    have hw := hp hm
    rw [map_add, hws] at hw
    linarith
  · have h := divMonomial_add_modMonomial p s
    rw [hmod, add_zero] at h
    rw [X_pow_eq_monomial]
    exact h.symm

end DegreeZero

theorem kOmegaMonoDegreeZero : KOmegaMonoDegreeZero.{u} := by
  intro k _ N ω hω y
  obtain ⟨Φ, hΦ, h1, h2⟩ := polyTopFormEquiv k (N + 1)
    (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ)
  have hS : 1 ≤ ∑ i, ω i := by
    obtain ⟨i, hi⟩ := hω
    exact le_trans (Nat.one_le_iff_ne_zero.mpr hi)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, ∑ i, ω i = δ + 1 := ⟨∑ i, ω i - 1, by omega⟩
  have hsum : (0 : ℤ) - ∑ i, (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) i =
      -(δ : ℤ) := by
    rw [sum_lastCases, hδ]
    push_cast
    ring
  have hy : ∀ y, y = Φ y • exteriorPower.ιMulti (MvPolynomial (Fin (N + 1)) k) (N + 1)
      (fun j => KaehlerDifferential.D k (MvPolynomial (Fin (N + 1)) k) (MvPolynomial.X j)) := by
    intro y
    apply Φ.injective
    rw [map_smul, hΦ, smul_eq_mul, mul_one]
  rw [kOmegaMonoPsi k N ω, hδ]
  constructor
  · intro hmem
    have hp := h1 0 y hmem
    rw [hsum] at hp
    obtain ⟨g, hg, hpg⟩ := exists_eq_pow_mul k N ω δ (Φ y) hp
    refine ⟨g, hg, ?_⟩
    conv_lhs => rw [hy y, hpg]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · rintro ⟨g, hg, h⟩
    have h' := congrArg Φ h
    rw [map_smul, map_smul, map_smul, hΦ, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      pow_succ', ← mul_assoc, mul_comm g, mul_assoc] at h'
    have h'' := congrArg (fun q => divMonomial q (Finsupp.single (Fin.last N) 1)) h'
    simp only [X_mul_divMonomial] at h''
    have hmem : Φ y ∈ weightedHomogeneousSubmodule k
        (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ)
        (0 - ∑ i, (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) i) := by
      rw [hsum, h'']
      have hX := (isWeightedHomogeneous_X k
        (Fin.lastCases (-1 : ℤ) (fun i => (ω i : ℤ)) : Fin (N + 1) → ℤ) (Fin.last N)).pow δ
      have := IsWeightedHomogeneous.mul hg hX
      simpa using this
    have := h2 0 (Φ y) hmem
    rwa [Φ.symm_apply_apply] at this

end QHKernels.RationalOmega2

end
