module

/-
Examples/Basic/A1Weighted.lean — proofs for task T059, part 6: for the weights `(1, 3, 2)` on
`R = k[x, y, z] / (x y − z²)` the action is not free off the vertex (`Spec.FreeOffVertex` fails).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

`Q = (x, z)` is the kernel of `R → k[T]`, `x, z ↦ 0`, `y ↦ T`, so it is prime; it is homogeneous
and does not contain `y ∈ R_+`.  For every `r` and every `n` not divisible by 3 the component
`r_n` lies in `Q` (induction on a polynomial representing `r`).  So the degrees of homogeneous
elements outside `Q` are multiples of 3, and no two of them are consecutive.
-/
public import QHKernels.Spec.Examples
public import QHKernels.Examples.Basic.A1Charts
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec DirectSum

universe u

variable (k : Type u) [Field k]

/-- `R → k[T]`, `x, z ↦ 0`, `y ↦ T`. -/
noncomputable def a1LineHom : A1Cone k →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![0, Polynomial.X, 0]) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, a1Eq, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    simp)

theorem a1LineHom_gen (l : Fin 3) :
    a1LineHom k (a1Gen k l) = (![0, Polynomial.X, 0] : Fin 3 → Polynomial k) l := by
  change MvPolynomial.aeval ![0, Polynomial.X, 0] (MvPolynomial.X l) = _
  rw [MvPolynomial.aeval_X]

/-- The ideal `(x, z)`: the line `x = z = 0` of the cone. -/
noncomputable def a1Line : Ideal (A1Cone k) := Ideal.span {a1Gen k 0, a1Gen k 2}

theorem a1Gen_zero_mem : a1Gen k 0 ∈ a1Line k := Ideal.subset_span (by simp)

theorem a1Gen_two_mem : a1Gen k 2 ∈ a1Line k := Ideal.subset_span (by simp)

theorem mk_sub_aeval_mem (p : MvPolynomial (Fin 3) k) :
    Ideal.Quotient.mk (Ideal.span {a1Eq k}) p -
      Polynomial.aeval (a1Gen k 1) (a1LineHom k (Ideal.Quotient.mk _ p)) ∈ a1Line k := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.C c) =
        algebraMap k (A1Cone k) c := rfl
    rw [h, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    have := add_mem hp hq
    rwa [add_sub_add_comm]
  | mul_X p l hp =>
    have hX : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X l) = a1Gen k l := rfl
    rw [map_mul, map_mul, hX, a1LineHom_gen]
    fin_cases l
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (a1Gen_zero_mem k)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
        Polynomial.aeval_X]
      rw [← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (a1Gen_two_mem k)

theorem a1Line_eq_ker : a1Line k = RingHom.ker (a1LineHom k : A1Cone k →+* Polynomial k) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact (a1LineHom_gen k 0).trans rfl
    · exact (a1LineHom_gen k 2).trans rfl
  · intro r hr
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h := mk_sub_aeval_mem k p
    have hr' : a1LineHom k (Ideal.Quotient.mk _ p) = 0 := hr
    rwa [hr', map_zero, sub_zero] at h

theorem a1Line_isPrime : (a1Line k).IsPrime := by
  rw [a1Line_eq_ker]
  exact RingHom.ker_isPrime _

theorem a1Gen_one_notMem : a1Gen k 1 ∉ a1Line k := by
  rw [a1Line_eq_ker]
  intro h
  have h' : a1LineHom k (a1Gen k 1) = 0 := h
  rw [a1LineHom_gen] at h'
  exact Polynomial.X_ne_zero h'

variable {k} (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] (h𝒜 : IsA1Grading 𝒜 1 3 2)
include h𝒜

/-- Components of degree not divisible by 3 lie in `(x, z)`. -/
theorem decompose_mem_a1Line (p : MvPolynomial (Fin 3) k) (n : ℕ) (hn : ¬ 3 ∣ n) :
    (decompose 𝒜 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) p) n : A1Cone k) ∈ a1Line k := by
  obtain ⟨-, -, -, hx, hy, hz⟩ := h𝒜
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    have h : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.C c) =
        algebraMap k (A1Cone k) c := rfl
    have hn0 : (0 : ℕ) ≠ n := by
      rintro rfl
      exact hn (dvd_zero 3)
    rw [h, decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 c) hn0]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem (hp n hn) (hq n hn)
  | mul_X p l hp =>
    have hX : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X l) = a1Gen k l := rfl
    rw [map_mul, hX]
    fin_cases l
    · change (decompose 𝒜 (_ * a1Gen k 0) n : A1Cone k) ∈ _
      by_cases hle : 1 ≤ n
      · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 hx hle]
        exact Ideal.mul_mem_left _ _ (a1Gen_zero_mem k)
      · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 hx hle]
        exact zero_mem _
    · change (decompose 𝒜 (_ * a1Gen k 1) n : A1Cone k) ∈ _
      by_cases hle : 3 ≤ n
      · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 hy hle]
        exact Ideal.mul_mem_right _ _ (hp (n - 3) (by omega))
      · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 hy hle]
        exact zero_mem _
    · change (decompose 𝒜 (_ * a1Gen k 2) n : A1Cone k) ∈ _
      by_cases hle : 2 ≤ n
      · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 hz hle]
        exact Ideal.mul_mem_left _ _ (a1Gen_two_mem k)
      · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 hz hle]
        exact zero_mem _

theorem dvd_of_mem_of_notMem {n : ℕ} {r : A1Cone k} (hr : r ∈ 𝒜 n) (hrQ : r ∉ a1Line k) :
    3 ∣ n := by
  by_contra hn
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h := decompose_mem_a1Line 𝒜 h𝒜 p n hn
  rw [decompose_of_mem_same 𝒜 hr] at h
  exact hrQ h

theorem not_freeOffVertex : ¬ FreeOffVertex 𝒜 := by
  intro hfree
  have hhom : (a1Line k).IsHomogeneous 𝒜 := by
    refine Ideal.homogeneous_span 𝒜 _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨1, h𝒜.2.2.2.1⟩
    · exact ⟨2, h𝒜.2.2.2.2.2⟩
  have hirr : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ a1Line k := by
    intro hle
    refine a1Gen_one_notMem k (hle ?_)
    change GradedRing.proj 𝒜 0 (a1Gen k 1) = 0
    rw [GradedRing.proj_apply]
    exact decompose_of_mem_ne 𝒜 h𝒜.2.2.2.2.1 (by decide)
  obtain ⟨n, ⟨r, hr, hrQ⟩, r', hr', hrQ'⟩ := hfree (a1Line k) (a1Line_isPrime k) hhom hirr
  have h1 := dvd_of_mem_of_notMem 𝒜 h𝒜 hr hrQ
  have h2 := dvd_of_mem_of_notMem 𝒜 h𝒜 hr' hrQ'
  omega

omit h𝒜 in
/-- Target for `Spec.A1ConeWeightedNotFree`. -/
theorem a1ConeWeightedNotFree : Spec.A1ConeWeightedNotFree.{u} := by
  intro k _ 𝒜 _ h𝒜
  exact not_freeOffVertex 𝒜 h𝒜

end QHKernels.Examples

end
