module

/-
Foundations/GradedCech/Polynomial.lean — package G3 of PLAN-rationality.md: local cohomology of the
polynomial ring in Čech form.

STATUS: drafted by an AI assistant; compiles locally (draft).

* `monPiece_coboundary`: a cocycle of the Laurent model with no coefficient at an exponent vector
  with all entries negative is a coboundary.
* `cechExact_monPiece_of_lt`, `cechExact_monPiece_top_iff`: exactness below the top, and in the
  top place iff no monomial with all exponents negative has the given degree.
* `polynomialLocalCohomology : Spec.PolynomialLocalCohomology`.
-/
public import QHKernels.Foundations.GradedCech.Bridge

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

universe u

section LaurentExact

variable {k : Type*} [Field k] {N : ℕ}

open Classical in
/-- An index at which the exponent vector is non-negative, if there is one. -/
noncomputable def nonnegIndex (hN : 0 < N) (a : Fin N →₀ ℤ) : Fin N :=
  if h : ∃ i, 0 ≤ a i then h.choose else ⟨0, hN⟩

theorem nonnegIndex_spec (hN : 0 < N) {a : Fin N →₀ ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (nonnegIndex hN a) := by
  have : nonnegIndex hN a = h.choose := by simp [nonnegIndex, h]
  rw [this]
  exact h.choose_spec

theorem sum_filt_nonnegIndex (hN : 0 < N) (u : Laurent k N) :
    ∑ j, filt (fun a => nonnegIndex hN a = j) u = u := by
  ext a
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [filt_coeff]
  rw [Finset.sum_eq_single (nonnegIndex hN a) (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- In the Laurent polynomial model, a cocycle none of whose coefficients sits at an exponent
vector with all entries negative is a coboundary (contracting homotopy "prepend an index at which
the exponent is non-negative"). -/
theorem monPiece_coboundary (hN : 0 < N) (w : Fin N → ℕ) (n : ℤ) {p : ℕ}
    (c : (Fin (p + 1) → Fin N) → Laurent k N) (hc : ∀ s, c s ∈ monPiece k w n (p + 1) s)
    (hneg : ∀ s a, (c s).coeff a ≠ 0 → ∃ i, 0 ≤ a i) (hd : cechD c = 0) :
    ∃ b : (Fin p → Fin N) → Laurent k N, (∀ s, b s ∈ monPiece k w n p s) ∧ cechD b = c := by
  refine ⟨hC (fun j => filt (fun a => nonnegIndex hN a = j)) c, fun s => ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ fun j _ => ?_
    intro a ha
    have hj : nonnegIndex hN a = j := filt_mem _ _ a ha
    have ha' : (c (Fin.cons j s)).coeff a ≠ 0 := fun h => ha (by simp [filt_coeff, h])
    obtain ⟨h1, h2⟩ := hc _ a ha'
    refine ⟨fun i hi => ?_, h2⟩
    by_cases hij : i = j
    · rw [hij, ← hj]
      exact nonnegIndex_spec hN (hneg _ a ha')
    · refine h1 i ?_
      rintro ⟨l, hl⟩
      refine Fin.cases (fun hl => hij ?_) (fun l' hl => hi ⟨l', ?_⟩) l hl
      · simpa using hl.symm
      · simpa using hl
  · have := cechD_hC_add (fun j => filt (fun a => nonnegIndex hN a = j))
      (sum_filt_nonnegIndex hN) c
    rw [hd, hC_zero, add_zero] at this
    exact this

theorem exists_notMem_range {p : ℕ} (h : p < N) (s : Fin p → Fin N) : ∃ i, i ∉ Set.range s := by
  by_contra hcon
  push Not at hcon
  have : Function.Surjective s := hcon
  have := Fintype.card_le_of_surjective s this
  simp at this
  omega

theorem cechExact_monPiece_of_lt (w : Fin N → ℕ) (n : ℤ) {p : ℕ} (hp : p + 1 < N) :
    CechExact (monPiece k w n) p := by
  intro c hc hd
  refine monPiece_coboundary (by omega) w n c hc (fun s a ha => ?_) hd
  obtain ⟨i, hi⟩ := exists_notMem_range hp s
  exact ⟨i, (hc s a ha).1 i hi⟩

/-- The alternating cochain with value the monomial `x^α` at the identity lies in the pieces of
degree `wdeg w α`. -/
theorem tupleDet_smul_mem {M : ℕ} (w : Fin (M + 1) → ℕ) {n : ℤ} {α : Fin (M + 1) →₀ ℤ}
    (hdeg : wdeg w α = n) (t : Fin (M + 1) → Fin (M + 1)) :
    tupleDet (M + 1) t • (AddMonoidAlgebra.single α (1 : k) : Laurent k (M + 1)) ∈
      monPiece k w n (M + 1) t := by
  by_cases ht : ∃ i, i ∉ Set.range t
  · obtain ⟨i, hi⟩ := ht
    rw [tupleDet_eq_zero hi, zero_smul]
    exact AddSubgroup.zero_mem _
  · push Not at ht
    exact AddSubgroup.zsmul_mem _
      (single_mem_suppSub (1 : k) ⟨fun i hi => absurd (ht i) hi, hdeg⟩) _

/-- For `α` with all entries negative, the alternating cochain with value `x^α` at the identity
is not a coboundary: this is the class of `x^α` in `H^N_m(k[x])`. -/
theorem tupleDet_smul_not_coboundary {M : ℕ} (w : Fin (M + 1) → ℕ) (n : ℤ)
    {α : Fin (M + 1) →₀ ℤ} (hα : ∀ i, α i < 0) (b : (Fin M → Fin (M + 1)) → Laurent k (M + 1))
    (hb : ∀ s, b s ∈ monPiece k w n M s)
    (hdb : cechD b = fun t => tupleDet (M + 1) t • AddMonoidAlgebra.single α (1 : k)) :
    False := by
  have h1 : cechD b id ∈ suppSub k fun a : Fin (M + 1) →₀ ℤ => ∃ i, 0 ≤ a i := by
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    intro a ha
    refine ⟨i, (hb _ a ha).1 i ?_⟩
    rintro ⟨l, hl⟩
    exact Fin.succAbove_ne i l hl
  rw [hdb] at h1
  simp only [tupleDet_id, one_smul] at h1
  obtain ⟨i, hi⟩ := h1 α (by simp)
  have := hα i
  omega

theorem cechExact_monPiece_top_iff {M : ℕ} (w : Fin (M + 1) → ℕ) (n : ℤ) :
    CechExact (monPiece k w n) M ↔
      ¬ ∃ a : Fin (M + 1) → ℕ, (∀ i, 0 < a i) ∧ n = -∑ i, (w i : ℤ) * (a i : ℤ) := by
  constructor
  · rintro hex ⟨a', ha', hn⟩
    set α : Fin (M + 1) →₀ ℤ := -castZ (Finsupp.equivFunOnFinite.symm a') with hα
    have hαi : ∀ i, α i = -(a' i : ℤ) := fun i => by simp [hα]
    have hdeg : wdeg w α = n := by
      rw [hn, wdeg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hαi]; ring
    obtain ⟨b, hb, hdb⟩ := hex
      (fun t => tupleDet (M + 1) t • (AddMonoidAlgebra.single α (1 : k) : Laurent k (M + 1)))
      (tupleDet_smul_mem w hdeg) (cechD_tupleDet_smul _)
    refine tupleDet_smul_not_coboundary w n (fun i => ?_) b hb hdb
    rw [hαi]
    have := ha' i
    omega
  · intro hno c hc hd
    refine monPiece_coboundary (Nat.succ_pos M) w n c hc (fun s a ha => ?_) hd
    by_contra hcon
    push Not at hcon
    refine hno ⟨fun i => (-a i).toNat, fun i => ?_, ?_⟩
    · have := hcon i
      zify
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    · rw [← (hc s a ha).2, wdeg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hcon i
      rw [Int.toNat_of_nonneg (by omega)]
      ring

end LaurentExact

section Poly

variable {k : Type u} [Field k] {N : ℕ} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (φ : MvPolynomial (Fin N) k →ₐ[k] R) (w : Fin N → ℕ)

/-- For a polynomial ring (`φ` bijective) the Spec predicate is exactness of the Laurent
model. -/
theorem localCohPieceVanishes_iff_of_bijective (hφ : Function.Bijective φ)
    (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i)) (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0)
    (p : ℕ) (n : ℤ) :
    LocalCohPieceVanishes 𝒜 (fun i => φ (MvPolynomial.X i)) w p n ↔
      CechExact (monPiece k w n) p :=
  cechExact_map_iff (π := (piL φ hx0).toAddMonoidHom)
    (B := fun _ s => cechPiece 𝒜 (fun i => φ (MvPolynomial.X i)) w n s)
    (piL_injective φ hφ.1 hx0) (fun q s => cechPiece_eq_map 𝒜 φ w hφ.2 hx hx0 n q s) p

end Poly

/-- Draft proof of `Spec.PolynomialLocalCohomology`. -/
theorem polynomialLocalCohomology : PolynomialLocalCohomology.{u} := by
  intro k _ N w hN 𝒜 _ hx
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hx0 : ∀ i : Fin (M + 1),
      (AlgHom.id k (MvPolynomial (Fin (M + 1)) k)) (MvPolynomial.X i) ≠ 0 :=
    fun i => MvPolynomial.X_ne_zero i
  have key := localCohPieceVanishes_iff_of_bijective 𝒜 (AlgHom.id k _) w
    Function.bijective_id hx hx0
  refine ⟨fun p hp n => (key p n).mpr (cechExact_monPiece_of_lt w n hp), fun n => ?_⟩
  rw [Nat.add_sub_cancel]
  exact (key M n).trans (cechExact_monPiece_top_iff w n)

end QHKernels.GradedCech
