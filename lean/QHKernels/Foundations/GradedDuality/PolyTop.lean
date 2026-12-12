module

/-
Foundations/GradedDuality/PolyTop.lean — the top local cohomology of the weighted polynomial ring in the
Laurent model: monomial basis, dimension, residue pairing.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.GradedDuality.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace QHKernels.GradedDuality

open QHKernels.Spec

universe u

variable {k : Type u} [CommRing k] {N : ℕ}

theorem sum_single_eq (c : (Fin N → ℤ) →₀ k) :
    c.sum (fun a r => (AddMonoidAlgebra.single a r : Laurent k N)) = AddMonoidAlgebra.ofCoeff c :=
  AddMonoidAlgebra.sum_coeff_single (AddMonoidAlgebra.ofCoeff c)

theorem single_mem_laurentPiece {w : Fin N → ℕ} {S : Set (Fin N)} {n : ℤ} {a : Fin N → ℤ}
    (h1 : ∀ i, i ∉ S → 0 ≤ a i) (h2 : laurentDeg w a = n) (r : k) :
    (AddMonoidAlgebra.single a r : Laurent k N) ∈ laurentPiece k w S n := by
  classical
  rw [mem_laurentPiece]
  intro b hb
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hb
  by_cases h : a = b
  · subst h; exact ⟨h1, h2⟩
  · simp [h] at hb

theorem neg_one_sub_up_inj {a b : Fin N →₀ ℕ}
    (h : ((fun _ => -1) - up a : Fin N → ℤ) = (fun _ => -1) - up b) : a = b :=
  up_injective (sub_right_injective h)

theorem laurentDeg_neg_one_sub_up (w : Fin N → ℕ) (a : Fin N →₀ ℕ) :
    laurentDeg w ((fun _ => -1) - up a) = -(∑ i, (w i : ℤ)) - (Finsupp.weight w a : ℕ) := by
  rw [laurentDeg_sub, laurentDeg_up, laurentDeg_const_neg_one]

/-- Every exponent `b` with all `b i ≤ -1` is `-1 - a` for an exponent `a` of a monomial. -/
theorem exists_up_eq {b : Fin N → ℤ} (hb : ∀ i, b i ≤ -1) :
    ∃ a : Fin N →₀ ℕ, (fun _ => -1) - up a = b := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (-1 - b i).toNat, ?_⟩
  ext i
  have := hb i
  simp only [Pi.sub_apply, up_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

theorem polyTopLocalCohBasis : PolyTopLocalCohBasis.{u} := by
  intro k _ N w n z hz
  classical
  rw [mem_laurentPiece] at hz
  refine ⟨z.coeff.filter (fun a => ∀ i, a i ≤ -1), ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.filter_apply] at ha
    split_ifs at ha with h
    · exact ⟨h, (hz a ha).2⟩
    · exact absurd rfl ha
  · rw [sum_single_eq, mem_topBoundary]
    intro a ha
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sub_apply,
      Finsupp.filter_apply] at ha
    split_ifs at ha with h
    · simp at ha
    · rw [sub_zero] at ha
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨⟨i, by omega⟩, (hz a ha).2⟩
  · rintro c ⟨hc1, hc2⟩
    rw [sum_single_eq, mem_topBoundary] at hc2
    ext a
    rw [Finsupp.filter_apply]
    split_ifs with h
    · by_contra hne
      have h1 : (z - AddMonoidAlgebra.ofCoeff c).coeff a ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sub_apply]
        intro h0
        exact hne (sub_eq_zero.1 h0).symm
      obtain ⟨⟨i, hi⟩, -⟩ := hc2 a h1
      have := h i
      omega
    · by_contra hne
      exact h (hc1 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne))).1

theorem negExponents_finite {w : Fin N → ℕ} (hw : ∀ i, 0 < w i) (n : ℤ) :
    (negExponents w n).Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun _ : Fin N => Set.finite_Icc n (-1)) ?_
  rintro a ⟨h1, h2⟩ i -
  refine ⟨?_, h1 i⟩
  have h3 : ∑ j, (w j : ℤ) * a j ≤ (w i : ℤ) * a i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, (w j : ℤ) * a j ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by have := h1 j; omega)
    omega
  have h4 : (w i : ℤ) * a i ≤ a i := by
    have h5 : (1 : ℤ) ≤ w i := by exact_mod_cast hw i
    have h6 := h1 i
    nlinarith
  rw [laurentDeg] at h2
  omega

theorem polyTopLocalCohFinrank : PolyTopLocalCohFinrank.{u} := by
  intro k _ N w hw n
  classical
  have hfin := negExponents_finite hw n
  refine ⟨hfin, ?_⟩
  have : Fintype ↥(negExponents w n) := hfin.fintype
  let T : ↥(laurentPiece k w Set.univ n) →ₗ[k] (↥(negExponents w n) → k) :=
    { toFun := fun z a => z.1.coeff a.1
      map_add' := fun x y => by ext a; simp
      map_smul' := fun c x => by ext a; simp }
  have hker : LinearMap.ker T =
      Submodule.comap (laurentPiece k w Set.univ n).subtype (topBoundary k w n) := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_topBoundary]
    rw [mem_laurentPiece] at hz
    constructor
    · intro h a ha
      refine ⟨?_, (hz a ha).2⟩
      by_contra hneg
      push Not at hneg
      have ha' : a ∈ negExponents w n := ⟨fun i => by have := hneg i; omega, (hz a ha).2⟩
      exact ha (congrFun h ⟨a, ha'⟩)
    · intro h
      ext ⟨a, ha⟩
      by_contra hne
      obtain ⟨⟨i, hi⟩, -⟩ := h a hne
      have := ha.1 i
      omega
  have hsurj : Function.Surjective T := by
    intro v
    refine ⟨⟨∑ a : ↥(negExponents w n), AddMonoidAlgebra.single a.1 (v a), ?_⟩, ?_⟩
    · exact Submodule.sum_mem _ fun a _ => single_mem_laurentPiece (fun i hi => absurd trivial hi) a.2.2 _
    · ext b
      change (∑ a : ↥(negExponents w n), (AddMonoidAlgebra.single a.1 (v a) : Laurent k N)).coeff b.1
        = v b
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (Subtype.ext h) hab
        · rfl
      · intro h; exact absurd (Finset.mem_univ b) h
  let E := (Submodule.quotEquivOfEq _ _ hker.symm).trans (T.quotKerEquivOfSurjective hsurj)
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

section Duality

variable {K : Type u} [Field K] {w : Fin N → ℕ}

/-- `Q` is the space of the weighted homogeneous polynomials of degree `j ∈ ℤ` (zero for
`j < 0`), described by coefficients. -/
def IsPolyPiece (w : Fin N → ℕ) (Q : Submodule K (MvPolynomial (Fin N) K)) (j : ℤ) : Prop :=
  ∀ p, p ∈ Q ↔ ∀ a, p.coeff a ≠ 0 → ((Finsupp.weight w a : ℕ) : ℤ) = j

theorem isPolyPiece_weightedHomogeneousSubmodule (w : Fin N → ℕ) (e : ℕ) :
    IsPolyPiece w (MvPolynomial.weightedHomogeneousSubmodule K w e) e := by
  intro p
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  constructor
  · intro h a ha
    exact_mod_cast h ha
  · intro h a ha
    exact_mod_cast h a ha

variable {Q : Submodule K (MvPolynomial (Fin N) K)} {j : ℤ}

theorem monomial_mem_of_isPolyPiece (hQ : IsPolyPiece w Q j) {a : Fin N →₀ ℕ}
    (h : ((Finsupp.weight w a : ℕ) : ℤ) = j) (r : K) : MvPolynomial.monomial a r ∈ Q := by
  classical
  rw [hQ]
  intro b hb
  rw [MvPolynomial.coeff_monomial] at hb
  by_cases hab : a = b
  · exact hab ▸ h
  · simp [hab] at hb

/-- The monomial `x^a` as an element of `Q` (zero if its weight is not `j`). -/
noncomputable def monoPiece (hQ : IsPolyPiece w Q j) (a : Fin N →₀ ℕ) : ↥Q :=
  open Classical in
  if h : ((Finsupp.weight w a : ℕ) : ℤ) = j then
    ⟨MvPolynomial.monomial a 1, monomial_mem_of_isPolyPiece hQ h 1⟩
  else 0

theorem eq_sum_monoPiece (hQ : IsPolyPiece w Q j) (p : ↥Q) :
    p = ∑ a ∈ p.1.support, p.1.coeff a • monoPiece hQ a := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  conv_lhs => rw [p.1.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [monoPiece]
  split_ifs with h
  · simp [MvPolynomial.smul_monomial]
  · exact absurd ((hQ _).1 p.2 a (MvPolynomial.mem_support_iff.1 ha)) h

theorem residue_monomial_mul (a : Fin N →₀ ℕ) (z : Laurent K N) :
    laurentResidue (polyToLaurent K N (MvPolynomial.monomial a 1) * z) =
      z.coeff ((fun _ => -1) - up a) := by
  rw [polyToLaurent_monomial, laurentResidue, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    neg_add_eq_sub]

theorem residue_mul_single (p : MvPolynomial (Fin N) K) (a : Fin N →₀ ℕ) :
    laurentResidue (polyToLaurent K N p * AddMonoidAlgebra.single ((fun _ => -1) - up a) 1) =
      p.coeff a := by
  rw [laurentResidue, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← polyToLaurent_coeff_up]
  congr 1
  ext i
  simp

/-- The residue of `p * z` vanishes for every polynomial `p` and every `z` in `topBoundary`. -/
theorem residue_mul_eq_zero_of_mem_topBoundary (p : MvPolynomial (Fin N) K) {m : ℤ}
    {z : Laurent K N} (hz : z ∈ topBoundary K w m) :
    laurentResidue (polyToLaurent K N p * z) = 0 := by
  rw [residue_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mem_topBoundary] at hz
  by_contra h
  obtain ⟨⟨i, hi⟩, -⟩ := hz _ (right_ne_zero_of_mul h)
  simp only [Pi.sub_apply, up_apply] at hi
  omega

/-- Surjectivity of `z ↦ Res (· * z)` onto the dual of the polynomials of degree `j`, from the
Laurent polynomials of degree `m = -σ - j`. -/
theorem duality_surjective (hw : ∀ i, 0 < w i) (hQ : IsPolyPiece w Q j) {m : ℤ}
    (hm : m + j = -∑ i, (w i : ℤ)) (φ : Module.Dual K ↥Q) :
    ∃ z ∈ laurentPiece K w Set.univ m, ∀ p, φ p = laurentResidue (polyToLaurent K N p.1 * z) := by
  classical
  have Afin : {a : Fin N →₀ ℕ | ((Finsupp.weight w a : ℕ) : ℤ) = j}.Finite :=
    Set.Finite.subset (Finsupp.finite_of_nat_weight_le w (fun i => (hw i).ne') j.toNat)
      fun a (ha : ((Finsupp.weight w a : ℕ) : ℤ) = j) => by
        change Finsupp.weight w a ≤ j.toNat
        omega
  let z : Laurent K N := ∑ a ∈ Afin.toFinset,
    AddMonoidAlgebra.single ((fun _ => -1) - up a) (φ (monoPiece hQ a))
  have hz : ∀ a, ((Finsupp.weight w a : ℕ) : ℤ) = j →
      z.coeff ((fun _ => -1) - up a) = φ (monoPiece hQ a) := by
    intro a ha
    change (∑ b ∈ Afin.toFinset, (AddMonoidAlgebra.single ((fun _ => -1) - up b)
      (φ (monoPiece hQ b)) : Laurent K N)).coeff ((fun _ => -1) - up a) = _
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · exact absurd (neg_one_sub_up_inj h) hba
      · rfl
    · intro h
      exact absurd ((Set.Finite.mem_toFinset _).2 ha) h
  refine ⟨z, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha =>
      single_mem_laurentPiece (fun i hi => absurd trivial hi) ?_ _
    have := (Set.Finite.mem_toFinset _).1 ha
    change ((Finsupp.weight w a : ℕ) : ℤ) = j at this
    rw [laurentDeg_neg_one_sub_up]
    omega
  · intro p
    conv_lhs => rw [eq_sum_monoPiece hQ p]
    rw [map_sum, residue_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, smul_eq_mul, hz a ((hQ _).1 p.2 a (MvPolynomial.mem_support_iff.1 ha))]

/-- The kernel of `z ↦ Res (· * z)` on the Laurent polynomials of degree `m = -σ - j` is
`topBoundary`. -/
theorem mem_topBoundary_of_residue_eq_zero (hQ : IsPolyPiece w Q j) {m : ℤ}
    (hm : m + j = -∑ i, (w i : ℤ)) {z : Laurent K N} (hz : z ∈ laurentPiece K w Set.univ m)
    (h : ∀ p ∈ Q, laurentResidue (polyToLaurent K N p * z) = 0) : z ∈ topBoundary K w m := by
  rw [mem_topBoundary]
  rw [mem_laurentPiece] at hz
  intro b hb
  refine ⟨?_, (hz b hb).2⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨a, rfl⟩ := exists_up_eq (b := b) fun i => by have := hneg i; omega
  have h2 := (hz _ hb).2
  rw [laurentDeg_neg_one_sub_up] at h2
  have h3 : ((Finsupp.weight w a : ℕ) : ℤ) = j := by omega
  have := h (MvPolynomial.monomial a 1) (monomial_mem_of_isPolyPiece hQ h3 1)
  rw [residue_monomial_mul] at this
  exact hb this

theorem polyTopLocalDuality : PolyTopLocalDuality.{u} := by
  intro k _ N w hw
  classical
  refine ⟨⟨fun m z hz => residue_eq_zero_of_mem_topBoundary hz,
    fun m e p hp z hz => mul_mem_topBoundary hp hz⟩, fun e => ⟨?_, ?_, ?_⟩⟩
  · intro φ
    exact duality_surjective hw (isPolyPiece_weightedHomogeneousSubmodule w e) (by omega) φ
  · intro z hz
    exact ⟨fun h => mem_topBoundary_of_residue_eq_zero
      (isPolyPiece_weightedHomogeneousSubmodule w e) (by omega) hz h,
      fun h p _ => residue_mul_eq_zero_of_mem_topBoundary p h⟩
  · intro p hp h
    apply MvPolynomial.ext
    intro a
    change p.coeff a = 0
    by_contra hne
    have h1 := h (AddMonoidAlgebra.single ((fun _ => -1) - up a) 1)
      (single_mem_laurentPiece (fun i hi => absurd trivial hi)
        (by rw [laurentDeg_neg_one_sub_up, weight_of_mem hp hne]) _)
    rw [residue_mul_single] at h1
    exact hne h1

end Duality

end QHKernels.GradedDuality
