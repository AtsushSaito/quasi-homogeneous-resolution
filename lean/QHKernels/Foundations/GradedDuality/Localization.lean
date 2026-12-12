module

/-
Foundations/GradedDuality/Localization.lean — the Laurent polynomial ring `AddMonoidAlgebra k (Fin N → ℤ)`
is the localisation of `k[x_1..x_N]` at `x_1⋯x_N`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.GradedDuality.Basic

@[expose] public section

namespace QHKernels.GradedDuality

open QHKernels.Spec

universe u

variable {k : Type u} [CommRing k] {N : ℕ}

theorem prod_single_one {ι : Type*} (s : Finset ι) (m : ι → Fin N → ℤ) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (m i) (1 : k) : Laurent k N)) =
      AddMonoidAlgebra.single (∑ i ∈ s, m i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      mul_one]

theorem polyToLaurent_prod_X :
    polyToLaurent k N (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) k)) =
      AddMonoidAlgebra.single (fun _ => 1) 1 := by
  rw [map_prod]
  simp only [polyToLaurent, MvPolynomial.aeval_X]
  rw [prod_single_one]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem single_const_pow (m : ℕ) :
    (AddMonoidAlgebra.single (fun _ => 1) 1 : Laurent k N) ^ m =
      AddMonoidAlgebra.single (fun _ => (m : ℤ)) 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  ext j
  simp

/-- Every Laurent polynomial becomes a polynomial after multiplication by a power of
`x_1⋯x_N`. -/
theorem exists_mul_pow_eq (z : Laurent k N) :
    ∃ (m : ℕ) (p : MvPolynomial (Fin N) k),
      z * (AddMonoidAlgebra.single (fun _ => 1) 1 : Laurent k N) ^ m = polyToLaurent k N p := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨m1, p1, h1⟩ := hx
    obtain ⟨m2, p2, h2⟩ := hy
    refine ⟨m1 + m2, p1 * (∏ i : Fin N, MvPolynomial.X i) ^ m2 +
      p2 * (∏ i : Fin N, MvPolynomial.X i) ^ m1, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, polyToLaurent_prod_X, ← h1, ← h2]
    ring
  | single a r =>
    refine ⟨∑ i, (a i).natAbs, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i => (a i + ∑ l, ((a l).natAbs : ℤ)).toNat) r, ?_⟩
    rw [single_const_pow, AddMonoidAlgebra.single_mul_single, mul_one, polyToLaurent_monomial]
    congr 1
    ext i
    have h1 : ((a i).natAbs : ℤ) ≤ ∑ l, ((a l).natAbs : ℤ) :=
      Finset.single_le_sum (f := fun l => ((a l).natAbs : ℤ)) (fun l _ => by positivity)
        (Finset.mem_univ i)
    simp only [Pi.add_apply, up_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.cast_sum]
    omega

theorem laurentIsLocalization : LaurentIsLocalization.{u} := by
  intro k _ N
  let : Algebra (MvPolynomial (Fin N) k) (Laurent k N) := (polyToLaurent k N).toRingHom.toAlgebra
  have halg : ∀ p, algebraMap (MvPolynomial (Fin N) k) (Laurent k N) p = polyToLaurent k N p :=
    fun _ => rfl
  have hunit : IsUnit (AddMonoidAlgebra.single (fun _ => 1) 1 : Laurent k N) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (fun _ => -1) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    congr 1
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, m, rfl⟩
    change IsUnit (algebraMap _ (Laurent k N) (_ ^ m))
    rw [halg, map_pow, polyToLaurent_prod_X]
    exact hunit.pow m
  · intro z
    obtain ⟨m, p, h⟩ := exists_mul_pow_eq z
    refine ⟨⟨p, ⟨_, m, rfl⟩⟩, ?_⟩
    change z * algebraMap _ (Laurent k N) (_ ^ m) = algebraMap _ _ p
    rw [halg, halg, map_pow, polyToLaurent_prod_X, h]
  · intro x y h
    exact ⟨1, by rw [polyToLaurent_injective (h : polyToLaurent k N x = polyToLaurent k N y)]⟩

end QHKernels.GradedDuality
