module

/-
Resolution/M5Start.lean — proofs for task T057 (milestone M5 of lean/PLAN-scheme-M.md), part 3:
the starting pair of docs/notes-ja/route-c-proof-2026-12-10.md §3, `Spec.RouteCStart`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

`B = R[s]` with the ℤ-grading `reesSub 𝒜` (`deg s = −1`); generators `s` and `C f_i` for
homogeneous generators `f_i` of `R` (those of degree `0` are kept: they are harmless);
`G` = the homogeneous primes missing some `C f_i` of positive degree; `Λ = {id}`; `χ = 1`;
`θ = reesBase 𝒜 : R → R[s]`, `ρ ↦ Σ_d ρ_d s^d`.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.M2Main
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Polynomial QHKernels.Spec

universe u

section Base

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- The ring map `R → R[s]`, `ρ ↦ Σ_d ρ_d s^d` (the inverse of evaluation at `s = 1` on the
degree-0 part). -/
noncomputable def reesBaseHom : R →+* R[X] :=
  ((rayAlgebra (reesSub 𝒜) (1 : ℤ)).val.toRingHom.comp
    (algebraMap (rayGrading (reesSub 𝒜) (1 : ℤ) 0) (rayAlgebra (reesSub 𝒜) (1 : ℤ)))).comp
    (reesZeroHom 𝒜)

theorem reesBaseHom_mem (ρ : R) : reesBaseHom 𝒜 ρ ∈ reesSub 𝒜 0 := by
  have h := (mem_reesNonnegGrading 𝒜).mp (reesZeroHom 𝒜 ρ).2
  rwa [Nat.cast_zero] at h

theorem eval_reesBaseHom (ρ : R) : (reesBaseHom 𝒜 ρ).eval 1 = ρ :=
  reesEvalZero_reesZeroHom 𝒜 ρ

theorem reesBaseHom_eq {p : R[X]} (hp : p ∈ reesSub 𝒜 0) : reesBaseHom 𝒜 (p.eval 1) = p :=
  (rees1 R (Submodule k R) 𝒜 0).injOn (reesBaseHom_mem 𝒜 _) hp (eval_reesBaseHom 𝒜 _)

/-- `reesBaseHom` as a `k`-algebra map. -/
noncomputable def reesBase : R →ₐ[k] R[X] :=
  { reesBaseHom 𝒜 with
    commutes' := fun c => by
      have hc : (C (algebraMap k R c) : R[X]) ∈ reesSub 𝒜 0 := by
        have := C_mem_reesSub 𝒜 (SetLike.algebraMap_mem_graded 𝒜 c)
        rwa [Nat.cast_zero] at this
      have h := reesBaseHom_eq 𝒜 hc
      rw [eval_C] at h
      exact h }

theorem reesBase_apply (ρ : R) : reesBase 𝒜 ρ = reesBaseHom 𝒜 ρ := rfl

theorem reesBase_of_mem {n : ℕ} {ρ : R} (hρ : ρ ∈ 𝒜 n) : reesBase 𝒜 ρ = C ρ * X ^ n := by
  have hp : (C ρ * X ^ n : R[X]) ∈ reesSub 𝒜 0 := by
    have h := SetLike.mul_mem_graded (C_mem_reesSub 𝒜 hρ)
      (SetLike.pow_mem_graded n (X_mem_reesSub 𝒜))
    rwa [show (n : ℤ) + n • (-1 : ℤ) = 0 by simp] at h
  have h := reesBaseHom_eq 𝒜 hp
  rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h
  exact h

/-- Homogeneous generators of an ℕ-graded algebra of finite type, indexed by a finite type. -/
theorem exists_fintype_homogeneous_generators_nat (hft : Algebra.FiniteType k R) :
    ∃ (ι₀ : Type u) (_ : Fintype ι₀) (x : ι₀ → R) (deg : ι₀ → ℕ),
      (∀ i, x i ∈ 𝒜 (deg i)) ∧ Algebra.adjoin k (Set.range x) = ⊤ := by
  classical
  obtain ⟨F, hF⟩ := hft.out
  refine ⟨Σ y : F, (decompose 𝒜 (y : R)).support, inferInstance,
    fun i => (decompose 𝒜 (i.1 : R) i.2 : R), fun i => i.2, fun i => SetLike.coe_mem _, ?_⟩
  rw [← top_le_iff, ← hF, Algebra.adjoin_le_iff]
  intro y hy
  rw [← sum_support_decompose 𝒜 y]
  exact sum_mem fun d hd => Algebra.subset_adjoin ⟨⟨⟨y, hy⟩, ⟨d, hd⟩⟩, rfl⟩

end Base

/-- Target for `Spec.RouteCStart`. -/
theorem routeCStart : Spec.RouteCStart.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  classical
  obtain ⟨ι₀, _, x₀, deg, hx, hgen⟩ := exists_fintype_homogeneous_generators_nat 𝒜 hQ.1
  let e : Fin (Fintype.card ι₀) ≃ ι₀ := (Fintype.equivFin ι₀).symm
  let x : Option (Fin (Fintype.card ι₀)) → R[X] := fun j =>
    j.elim X fun i => C (x₀ (e i))
  let d : Option (Fin (Fintype.card ι₀)) → ℤ := fun j => j.elim (-1) fun i => (deg (e i) : ℤ)
  let G : Set (Ideal R[X]) := {P | P.IsPrime ∧ P.IsHomogeneous (reesSub 𝒜) ∧
    ∃ i, 0 < deg (e i) ∧ C (x₀ (e i)) ∉ P}
  refine ⟨R[X], inferInstance, inferInstance, ℤ, inferInstance, inferInstance, reesSub 𝒜,
    inferInstance, Option (Fin (Fintype.card ι₀)), x, d, G, {AddMonoidHom.id ℤ}, 1,
    reesBase 𝒜, ?_⟩
  have hgen' : Algebra.adjoin k (Set.range x) = ⊤ := by
    have hX : (X : R[X]) ∈ Algebra.adjoin k (Set.range x) :=
      Algebra.subset_adjoin ⟨none, rfl⟩
    have hC : ∀ a : R, (C a : R[X]) ∈ Algebra.adjoin k (Set.range x) := by
      intro a
      have ha : a ∈ Algebra.adjoin k (Set.range x₀) := by rw [hgen]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        refine Algebra.subset_adjoin ⟨some (e.symm i), ?_⟩
        change C (x₀ (e (e.symm i))) = _
        rw [Equiv.apply_symm_apply]
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    rw [eq_top_iff]
    rintro p -
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact add_mem hp hq
    | monomial n a _ => exact mul_mem (hC a) (pow_mem hX _)
  exact
    { isDomain := inferInstance
      finiteType := Algebra.FiniteType.trans hQ.1 inferInstance
      free := inferInstance
      finite := inferInstance
      finite_gen := inferInstance
      gen_mem := by
        rintro (_ | i)
        · exact X_mem_reesSub 𝒜
        · exact C_mem_reesSub 𝒜 (hx (e i))
      gen_top := hgen'
      good_prime := fun P hP => ⟨hP.1, hP.2.1⟩
      smooth := by
        rintro P ⟨-, -, i, hi, hiP⟩
        exact ⟨(deg (e i) : ℤ), C (x₀ (e i)), C_mem_reesSub 𝒜 (hx (e i)), hiP,
          reesAwaySmooth k R _ (puncturedSmoothAway k R 𝒜 hQ _
            (mem_irrelevant_of_mem_pos 𝒜 hi (hx (e i))))⟩
      index_ne_zero := by
        rintro P ⟨-, -, i, hi, hiP⟩ h0
        have hle : AddSubgroup.zmultiples (deg (e i) : ℤ) ≤ stabLattice (reesSub 𝒜) P := by
          rw [AddSubgroup.zmultiples_le]
          exact AddSubgroup.subset_closure ⟨_, C_mem_reesSub 𝒜 (hx (e i)), hiP⟩
        have hdvd := AddSubgroup.index_dvd_of_le hle
        rw [h0, Int.index_zmultiples, Int.natAbs_natCast, zero_dvd_iff] at hdvd
        omega
      cert_finite := Set.finite_singleton _
      cert_pos := by
        rintro lam rfl
        exact one_pos
      char_ne_zero := one_ne_zero
      cert := by
        intro P hP hPh hPG
        refine ⟨AddMonoidHom.id ℤ, rfl, ?_⟩
        rintro (_ | i) hi
        · change (-1 : ℤ) ≤ 0
          omega
        · change ((deg (e i) : ℕ) : ℤ) ≤ 0
          by_contra hpos
          exact hPG ⟨hP, hPh, i, by omega, hi⟩
      base_injective := fun a b hab => by
        have := congrArg (Polynomial.eval 1) hab
        rwa [reesBase_apply, reesBase_apply, eval_reesBaseHom, eval_reesBaseHom] at this
      base_range := fun a =>
        ⟨fun ha => ⟨a.eval 1, reesBaseHom_eq 𝒜 ha⟩, by
          rintro ⟨ρ, rfl⟩
          exact reesBaseHom_mem 𝒜 ρ⟩
      units := by
        rintro ρ ⟨-, n, hn, hρ⟩ m
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [reesBase_of_mem 𝒜 hρ]
        have hu : ∀ j : ℕ, (C ρ ^ j * X ^ (n' * j) : R[X]) ∈ reesSub 𝒜 (j : ℤ) := by
          intro j
          have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded j (C_mem_reesSub 𝒜 hρ))
            (SetLike.pow_mem_graded (n' * j) (X_mem_reesSub 𝒜))
          rwa [show j • ((n' + 1 : ℕ) : ℤ) + (n' * j) • (-1 : ℤ) = (j : ℤ) by
            simp only [nsmul_eq_mul]; push_cast; ring] at h
        have hv : ∀ j : ℕ, (X ^ j : R[X]) ∈ reesSub 𝒜 (-(j : ℤ)) := by
          intro j
          have h := SetLike.pow_mem_graded j (X_mem_reesSub 𝒜)
          rwa [show j • (-1 : ℤ) = -(j : ℤ) by simp] at h
        have hprod : ∀ j : ℕ, (C ρ ^ j * X ^ (n' * j) : R[X]) * X ^ j =
            (C ρ * X ^ (n' + 1)) ^ j := by
          intro j
          rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
          congr 2
          ring
        obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
        · exact ⟨_, hu j, _, hv j, j, hprod j⟩
        · refine ⟨_, hv j, _, ?_, j, by rw [mul_comm]; exact hprod j⟩
          rw [neg_neg]
          exact hu j }

end QHKernels.RouteC

end
