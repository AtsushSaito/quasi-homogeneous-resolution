module

/-
Resolution/ModelStart.lean — proofs for package S of lean/PLAN-rationality.md, part 2: the starting
stage, `Spec.RouteCStageStart` (docs/notes-ja/route-c-proof-2026-12-10.md §3, and claim B of
docs/notes-ja/rationality-route-c-review-2026-12-10.md for (I6)).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

The datum is that of `routeCStart` (Resolution/M5Start.lean) with the good set written without the
generators: the homogeneous primes `P` of `R[s]` with `C g ∉ P` for some homogeneous `g ∈ R` of
positive degree.  `routeCStart` is an existence statement and does not give its datum, so the
invariants are checked again here, with the lemmas of M5Start.lean.
(I6): `Λ = {id}`; for `P ∈ G` with `C g ∉ P`, `g ∈ R_m`, `m > 0`, and a degree `j ≥ 0`:
`(C g)^j ∉ P` has degree `m • j`.
-/
public import QHKernels.Spec.RouteCModel
public import QHKernels.Resolution.M5Start

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Polynomial QHKernels.Spec

universe u

/-- Target for `Spec.RouteCStageStart`. -/
theorem routeCStageStart : Spec.RouteCStageStart.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  classical
  obtain ⟨ι₀, _, x₀, deg₀, hx₀, hgen₀⟩ := exists_fintype_homogeneous_generators_nat 𝒜 hQ.1
  let e : Fin (Fintype.card ι₀) ≃ ι₀ := (Fintype.equivFin ι₀).symm
  let f : Fin (Fintype.card ι₀) → R := fun i => x₀ (e i)
  let deg : Fin (Fintype.card ι₀) → ℕ := fun i => deg₀ (e i)
  have hf : ∀ i, f i ∈ 𝒜 (deg i) := fun i => hx₀ (e i)
  have hgen : Algebra.adjoin k (Set.range f) = ⊤ := by
    have : Set.range f = Set.range x₀ := e.surjective.range_comp x₀
    rw [this, hgen₀]
  let x : Option (Fin (Fintype.card ι₀)) → R[X] := fun j => j.elim X fun i => C (f i)
  let d : Option (Fin (Fintype.card ι₀)) → ℤ := fun j => j.elim (-1) fun i => (deg i : ℤ)
  let G : Set (Ideal R[X]) := {P | P.IsPrime ∧ P.IsHomogeneous (reesSub 𝒜) ∧
    ∃ (m : ℕ) (g : R), 0 < m ∧ g ∈ 𝒜 m ∧ C g ∉ P}
  have hgen' : Algebra.adjoin k (Set.range x) = ⊤ := by
    have hX : (X : R[X]) ∈ Algebra.adjoin k (Set.range x) :=
      Algebra.subset_adjoin ⟨none, rfl⟩
    have hC : ∀ a : R, (C a : R[X]) ∈ Algebra.adjoin k (Set.range x) := by
      intro a
      have ha : a ∈ Algebra.adjoin k (Set.range f) := by rw [hgen]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact Algebra.subset_adjoin ⟨some i, rfl⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    rw [eq_top_iff]
    rintro p -
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact add_mem hp hq
    | monomial n a _ => exact mul_mem (hC a) (pow_mem hX _)
  have hinv : RouteCInv {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} (reesSub 𝒜) x d G
      {AddMonoidHom.id ℤ} 1 (reesBase 𝒜) :=
    { isDomain := inferInstance
      finiteType := Algebra.FiniteType.trans hQ.1 inferInstance
      free := inferInstance
      finite := inferInstance
      finite_gen := inferInstance
      gen_mem := by
        rintro (_ | i)
        · exact X_mem_reesSub 𝒜
        · exact C_mem_reesSub 𝒜 (hf i)
      gen_top := hgen'
      good_prime := fun P hP => ⟨hP.1, hP.2.1⟩
      smooth := by
        rintro P ⟨-, -, m, g, hm, hg, hgP⟩
        exact ⟨(m : ℤ), C g, C_mem_reesSub 𝒜 hg, hgP,
          reesAwaySmooth k R _ (puncturedSmoothAway k R 𝒜 hQ _
            (mem_irrelevant_of_mem_pos 𝒜 hm hg))⟩
      index_ne_zero := by
        rintro P ⟨-, -, m, g, hm, hg, hgP⟩ h0
        have hle : AddSubgroup.zmultiples (m : ℤ) ≤ stabLattice (reesSub 𝒜) P := by
          rw [AddSubgroup.zmultiples_le]
          exact AddSubgroup.subset_closure ⟨_, C_mem_reesSub 𝒜 hg, hgP⟩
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
        · change ((deg i : ℕ) : ℤ) ≤ 0
          by_contra hpos
          exact hPG ⟨hP, hPh, deg i, f i, by omega, hf i, hi⟩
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
  have hcone : RouteCCone (reesSub 𝒜) G {AddMonoidHom.id ℤ} := by
    rintro P ⟨hP, -, m, g, hm, hg, hgP⟩ j hj
    have hj0 : (0 : ℤ) ≤ j := hj _ rfl
    obtain ⟨jj, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    refine ⟨m, hm, C g ^ jj, ?_, fun h => hgP (hP.mem_of_pow_mem _ h)⟩
    have h := SetLike.pow_mem_graded jj (C_mem_reesSub 𝒜 hg)
    rwa [show jj • (m : ℤ) = m • (jj : ℤ) by simp only [nsmul_eq_mul]; ring] at h
  exact ⟨_, ⟨reesSub 𝒜, inferInstance, Fintype.card ι₀, f, deg, reesBase 𝒜, fun _ => rfl, hf,
    hgen, fun m ρ hρ => reesBase_of_mem 𝒜 hρ, rfl⟩, hinv, hcone⟩

end QHKernels.RouteC

end
