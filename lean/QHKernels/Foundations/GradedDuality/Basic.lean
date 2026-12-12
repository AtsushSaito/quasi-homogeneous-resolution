module

/-
Foundations/GradedDuality/Basic.lean — the Laurent model: coefficients of `polyToLaurent p * z`, membership
in the pieces `laurentPiece` and in `topBoundary`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.GradedDuality
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public section

namespace QHKernels.GradedDuality

open QHKernels.Spec

universe u

variable {k : Type u} [CommRing k] {N : ℕ}

/-- The exponent of a monomial of `k[x]` as an exponent of a Laurent monomial. -/
def up : (Fin N →₀ ℕ) →+ (Fin N → ℤ) where
  toFun a i := (a i : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp] theorem up_apply (a : Fin N →₀ ℕ) (i : Fin N) : up a i = (a i : ℤ) := rfl

theorem up_injective : Function.Injective (up : (Fin N →₀ ℕ) → (Fin N → ℤ)) := by
  intro a b h
  ext i
  have := congrFun h i
  simpa using this

theorem polyToLaurent_eq :
    polyToLaurent k N = AddMonoidAlgebra.mapDomainAlgHom k k (up : (Fin N →₀ ℕ) →+ (Fin N → ℤ)) := by
  apply MvPolynomial.algHom_ext
  intro i
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin N) k) =
      AddMonoidAlgebra.single (Finsupp.single i 1) 1 := rfl
  rw [polyToLaurent, MvPolynomial.aeval_X, h1, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem polyToLaurent_monomial (a : Fin N →₀ ℕ) (c : k) :
    polyToLaurent k N (MvPolynomial.monomial a c) = AddMonoidAlgebra.single (up a) c := by
  rw [polyToLaurent_eq, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]

theorem polyToLaurent_coeff_up (p : MvPolynomial (Fin N) k) (a : Fin N →₀ ℕ) :
    (polyToLaurent k N p).coeff (up a) = p.coeff a := by
  rw [polyToLaurent_eq, AddMonoidAlgebra.mapDomainAlgHom_apply]
  exact Finsupp.mapDomain_apply_of_injective up_injective _ _

theorem polyToLaurent_injective : Function.Injective (polyToLaurent k N) := by
  intro p q h
  apply MvPolynomial.ext
  intro a
  rw [← polyToLaurent_coeff_up, ← polyToLaurent_coeff_up, h]

/-- The coefficients of `p * z` for a polynomial `p` and a Laurent polynomial `z`. -/
theorem coeff_polyToLaurent_mul (p : MvPolynomial (Fin N) k) (z : Laurent k N) (m : Fin N → ℤ) :
    (polyToLaurent k N p * z).coeff m = ∑ a ∈ p.support, p.coeff a * z.coeff (m - up a) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

theorem mem_span_single_iff (s : Set (Fin N → ℤ)) (z : Laurent k N) :
    z ∈ Submodule.span k ((fun a => AddMonoidAlgebra.single a (1 : k)) '' s) ↔
      ∀ a, z.coeff a ≠ 0 → a ∈ s := by
  classical
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro a ha
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
      by_cases h : b = a
      · exact h ▸ hb
      · simp [h] at ha
    | zero => simp
    | add x y _ _ hx hy =>
      intro a ha
      by_contra h
      apply ha
      have h1 : x.coeff a = 0 := by_contra fun h' => h (hx a h')
      have h2 : y.coeff a = 0 := by_contra fun h' => h (hy a h')
      simp [h1, h2]
    | smul c x _ hx =>
      intro a ha
      apply hx
      intro h
      apply ha
      simp [h]
  · intro h
    rw [← AddMonoidAlgebra.sum_coeff_single z]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : (AddMonoidAlgebra.single a (z.coeff a) : Laurent k N) =
        z.coeff a • AddMonoidAlgebra.single a (1 : k) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, h a (Finsupp.mem_support_iff.1 ha), rfl⟩)

theorem mem_laurentPiece {w : Fin N → ℕ} {S : Set (Fin N)} {n : ℤ} {z : Laurent k N} :
    z ∈ laurentPiece k w S n ↔
      ∀ a, z.coeff a ≠ 0 → (∀ i, i ∉ S → 0 ≤ a i) ∧ laurentDeg w a = n :=
  mem_span_single_iff _ z

theorem mem_topBoundary {w : Fin N → ℕ} {n : ℤ} {z : Laurent k N} :
    z ∈ topBoundary k w n ↔ ∀ a, z.coeff a ≠ 0 → (∃ i, 0 ≤ a i) ∧ laurentDeg w a = n := by
  rw [topBoundary]
  simp only [laurentPiece]
  rw [← Submodule.span_iUnion, ← Set.image_iUnion, mem_span_single_iff]
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
    not_not, forall_eq, exists_and_right]

theorem laurentDeg_add (w : Fin N → ℕ) (a b : Fin N → ℤ) :
    laurentDeg w (a + b) = laurentDeg w a + laurentDeg w b := by
  simp [laurentDeg, mul_add, Finset.sum_add_distrib]

theorem laurentDeg_sub (w : Fin N → ℕ) (a b : Fin N → ℤ) :
    laurentDeg w (a - b) = laurentDeg w a - laurentDeg w b := by
  simp [laurentDeg, mul_sub, Finset.sum_sub_distrib]

theorem laurentDeg_up (w : Fin N → ℕ) (a : Fin N →₀ ℕ) :
    laurentDeg w (up a) = (Finsupp.weight w a : ℕ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [laurentDeg, mul_comm]

theorem laurentDeg_const_neg_one (w : Fin N → ℕ) :
    laurentDeg w (fun _ => -1) = -∑ i, (w i : ℤ) := by
  simp [laurentDeg]

/-- Homogeneous polynomials: the exponents in the support have the right weight. -/
theorem weight_of_mem {w : Fin N → ℕ} {e : ℕ} {p : MvPolynomial (Fin N) k}
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e) {a : Fin N →₀ ℕ}
    (ha : p.coeff a ≠ 0) : Finsupp.weight w a = e :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule k w e p).1 hp ha

/-- If the coefficient of `x^m` in `p * z` is not zero, it comes from a monomial of `p` and a
monomial of `z`. -/
theorem exists_of_coeff_mul_ne_zero {p : MvPolynomial (Fin N) k} {z : Laurent k N}
    {m : Fin N → ℤ} (h : (polyToLaurent k N p * z).coeff m ≠ 0) :
    ∃ a, p.coeff a ≠ 0 ∧ z.coeff (m - up a) ≠ 0 := by
  rw [coeff_polyToLaurent_mul] at h
  obtain ⟨a, ha, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, MvPolynomial.mem_support_iff.1 ha, right_ne_zero_of_mul h'⟩

/-- Multiplication by a homogeneous polynomial of degree `e` maps the degree-`m` part of
`P[x_i⁻¹ : i ∈ S]` to the degree-`m + e` part. -/
theorem mul_mem_laurentPiece {w : Fin N → ℕ} {S : Set (Fin N)} {e : ℕ} {m : ℤ}
    {p : MvPolynomial (Fin N) k} (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e)
    {z : Laurent k N} (hz : z ∈ laurentPiece k w S m) :
    polyToLaurent k N p * z ∈ laurentPiece k w S (m + e) := by
  rw [mem_laurentPiece] at hz ⊢
  intro b hb
  obtain ⟨a, ha, hza⟩ := exists_of_coeff_mul_ne_zero hb
  obtain ⟨h1, h2⟩ := hz _ hza
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h1 i hi
    simp only [Pi.sub_apply, up_apply] at this
    omega
  · rw [laurentDeg_sub, laurentDeg_up, weight_of_mem hp ha] at h2
    omega

theorem mul_mem_topBoundary {w : Fin N → ℕ} {e : ℕ} {m : ℤ}
    {p : MvPolynomial (Fin N) k} (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule k w e)
    {z : Laurent k N} (hz : z ∈ topBoundary k w m) :
    polyToLaurent k N p * z ∈ topBoundary k w (m + e) := by
  rw [mem_topBoundary] at hz ⊢
  intro b hb
  obtain ⟨a, ha, hza⟩ := exists_of_coeff_mul_ne_zero hb
  obtain ⟨⟨i, h1⟩, h2⟩ := hz _ hza
  refine ⟨⟨i, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, up_apply] at h1
    omega
  · rw [laurentDeg_sub, laurentDeg_up, weight_of_mem hp ha] at h2
    omega

theorem residue_eq_zero_of_mem_topBoundary {w : Fin N → ℕ} {m : ℤ} {z : Laurent k N}
    (hz : z ∈ topBoundary k w m) : laurentResidue z = 0 := by
  rw [mem_topBoundary] at hz
  by_contra h
  obtain ⟨⟨i, hi⟩, -⟩ := hz _ h
  omega

theorem residue_mul (p : MvPolynomial (Fin N) k) (z : Laurent k N) :
    laurentResidue (polyToLaurent k N p * z) =
      ∑ a ∈ p.support, p.coeff a * z.coeff ((fun _ => -1) - up a) :=
  coeff_polyToLaurent_mul p z _

end QHKernels.GradedDuality
