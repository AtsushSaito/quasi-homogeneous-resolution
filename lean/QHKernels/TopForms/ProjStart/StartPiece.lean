module

/-
TopForms/ProjStart/StartPiece.lean — degrees for the maps of StartKaehler.lean: for `B = R[s]`
graded by `ℬ` with the pieces `reesPiece 𝒜 n` (`deg s = -1`, hence `deg ds = -1`),
* `coeffMap_mem`: `π_a` maps the degree-`m` part of `⋀^{D+1} Ω_{B/k}` into the
  degree-`(m + a + 1)` part of `⋀^D Ω_{R/k}`;
* `monoMap_mem`: `ι_a` maps the degree-`n` part of `⋀^D Ω_{R/k}` into the degree-`(n - a - 1)`
  part of `⋀^{D+1} Ω_{B/k}`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.StartKaehler
public import QHKernels.TopForms.Chain.TopPiece

@[expose] public section

namespace QHKernels.RationalOmega3

open Polynomial TensorProduct

universe u

noncomputable section

section Pieces

open QHKernels.Spec

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] (D : ℕ)
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] in
theorem mem_int_of_mem_nat {n : ℕ} {z : ℤ} (h : z = n) {y : ⋀[R]^D Ω[R⁄k]}
    (hy : y ∈ kaehlerTopPiece k 𝒜 D n) : y ∈ kaehlerTopPieceInt k 𝒜 D z := by
  subst h
  rw [kaehlerTopPieceInt, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
  exact hy

theorem coeffMap_monomial_mem (a l0 : ℕ) (a0 : R) (n0 : ℕ) (ha0 : a0 ∈ 𝒜 n0)
    (g ν : Fin (D + 1) → ℕ) (r : Fin (D + 1) → R) (hr : ∀ j, r j ∈ 𝒜 (ν j)) (z : ℤ)
    (hz : z = (n0 : ℤ) - l0 + ∑ j, ((ν j : ℤ) - g j) + a + 1) :
    coeffMap k R D a (monomial l0 a0 • exteriorPower.ιMulti R[X] (D + 1)
      (fun j => KaehlerDifferential.D k R[X] (monomial (g j) (r j)))) ∈
      kaehlerTopPieceInt k 𝒜 D z := by
  have hg : ∀ i : Fin (D + 1), gAlt k R D
      (i.removeNth fun j => KaehlerDifferential.D k R[X] (monomial (g j) (r j))) =
      PolynomialModule.single R (∑ j, g (i.succAbove j))
        (exteriorPower.ιMulti R D fun j => KaehlerDifferential.D k R (r (i.succAbove j))) := by
    intro i
    change gAlt k R D (fun j => KaehlerDifferential.D k R[X]
      (monomial (g (i.succAbove j)) (r (i.succAbove j)))) = _
    rw [gAlt_apply_tmul k R D _ (fun j => X ^ g (i.succAbove j))
      (fun j => KaehlerDifferential.D k R (r (i.succAbove j)))
      (fun j => coeffD_D_monomial k R _ _), Finset.prod_pow_eq_pow_sum, X_pow_smul_single]
  have hpi : piMap k R D (monomial l0 a0 • exteriorPower.ιMulti R[X] (D + 1)
      (fun j => KaehlerDifferential.D k R[X] (monomial (g j) (r j)))) =
      ∑ i : Fin (D + 1), (-1 : ℤ) ^ (i : ℕ) •
        PolynomialModule.single R (l0 + ((g i - 1) + ∑ j, g (i.succAbove j)))
          (a0 • ((r i * (g i : R)) • exteriorPower.ιMulti R D
            fun j => KaehlerDifferential.D k R (r (i.succAbove j)))) := by
    rw [map_smul, piMap_ιMulti, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hg, dsCoeff_D, derivative_monomial, PolynomialModule.monomial_smul_single,
      PolynomialModule.monomial_smul_single]
  rw [coeffMap_apply, hpi, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem ?_ _
  rw [coeffL_single]
  split_ifs with h
  · by_cases hgi : g i = 0
    · rw [hgi, Nat.cast_zero, mul_zero, zero_smul, smul_zero]
      exact zero_mem _
    · have hri : r i * (g i : R) ∈ 𝒜 (ν i) := by
        rw [mul_comm, ← nsmul_eq_mul]
        exact nsmul_mem (hr i) _
      rw [smul_smul]
      refine mem_int_of_mem_nat k R D 𝒜 ?_ (RationalOmega2.smul_ιMulti_mem k 𝒜 D
        (SetLike.mul_mem_graded ha0 hri) (fun j => hr (i.succAbove j)))
      have e1 := Fin.sum_univ_succAbove (fun j => ((ν j : ℤ) - g j)) i
      have h1 : 1 ≤ g i := Nat.one_le_iff_ne_zero.mpr hgi
      rw [hz, e1, Finset.sum_sub_distrib, ← h]
      push_cast [Nat.cast_sub h1]
      ring
  · exact zero_mem _

variable (ℬ : ℤ → Submodule k R[X])

/-- `π_a` maps the degree-`m` part of `⋀^{D+1} Ω_{R[s]/k}` into the degree-`(m + a + 1)` part of
`⋀^D Ω_{R/k}`. -/
theorem coeffMap_mem (hℬ : ∀ m : ℤ, (ℬ m : Set R[X]) = reesPiece 𝒜 m) (a : ℕ) (m : ℤ)
    (y : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k]) (hy : y ∈ kaehlerTopPiece k ℬ (D + 1) m) :
    coeffMap k R D a y ∈ kaehlerTopPieceInt k 𝒜 D (m + a + 1) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => coeffMap k R D a y ∈ kaehlerTopPieceInt k 𝒜 D (m + a + 1)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨q, A, e, b, hA, hb, hsum, rfl⟩
    have hA' : A ∈ reesPiece 𝒜 q := by rw [← hℬ]; exact hA
    have hb' : ∀ j, b j ∈ reesPiece 𝒜 (e j) := fun j => by rw [← hℬ]; exact hb j
    obtain ⟨L, hLA, hLb⟩ : ∃ L : ℕ, A.natDegree < L ∧ ∀ j, (b j).natDegree < L := by
      refine ⟨A.natDegree + ∑ j, (b j).natDegree + 1, by omega, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun j => (b j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have eA : A = ∑ l ∈ Finset.range L, monomial l (A.coeff l) := as_sum_range' A L hLA
    have eb : (fun j => KaehlerDifferential.D k R[X] (b j)) = fun j =>
        ∑ l ∈ Finset.range L, KaehlerDifferential.D k R[X] (monomial l ((b j).coeff l)) := by
      funext j
      rw [← map_sum, ← as_sum_range' (b j) L (hLb j)]
    have hms := (exteriorPower.ιMulti R[X] (D + 1)
      (M := Ω[R[X]⁄k])).toMultilinearMap.map_sum_finset
      (fun (j : Fin (D + 1)) (l : ℕ) => KaehlerDifferential.D k R[X] (monomial l ((b j).coeff l)))
      (fun _ => Finset.range L)
    have ey : A • exteriorPower.ιMulti R[X] (D + 1) (fun j => KaehlerDifferential.D k R[X] (b j)) =
        ∑ l0 ∈ Finset.range L, ∑ g ∈ Fintype.piFinset (fun _ : Fin (D + 1) => Finset.range L),
          monomial l0 (A.coeff l0) • exteriorPower.ιMulti R[X] (D + 1)
            (fun j => KaehlerDifferential.D k R[X] (monomial (g j) ((b j).coeff (g j)))) := by
      rw [eb]
      refine (congrArg (fun p : R[X] => p • _) eA).trans ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l0 _ => ?_
      rw [← Finset.smul_sum]
      exact congrArg _ hms
    rw [ey, map_sum]
    refine sum_mem fun l0 _ => ?_
    rw [map_sum]
    refine sum_mem fun g _ => ?_
    by_cases h0 : q + l0 < 0
    · rw [(hA' l0).2 h0, monomial_zero_right, zero_smul, map_zero]
      exact zero_mem _
    by_cases h1 : ∃ j, e j + g j < 0
    · obtain ⟨j, hj⟩ := h1
      have e0 : exteriorPower.ιMulti R[X] (D + 1)
          (fun j => KaehlerDifferential.D k R[X] (monomial (g j) ((b j).coeff (g j)))) = 0 :=
        (exteriorPower.ιMulti R[X] (D + 1)).map_coord_zero j (by
          rw [(hb' j (g j)).2 hj, monomial_zero_right, map_zero])
      rw [e0, smul_zero, map_zero]
      exact zero_mem _
    · have h0' : 0 ≤ q + l0 := not_lt.mp h0
      have h1' : ∀ j, 0 ≤ e j + g j := fun j => not_lt.mp fun hj => h1 ⟨j, hj⟩
      refine coeffMap_monomial_mem k R D 𝒜 a l0 _ (q + l0).toNat ((hA' l0).1 h0') g
        (fun j => (e j + g j).toNat) _ (fun j => (hb' j (g j)).1 (h1' j)) _ ?_
      have e2 : ∀ j, (((e j + g j).toNat : ℤ) - g j) = e j := fun j => by
        rw [Int.toNat_of_nonneg (h1' j)]
        ring
      rw [Finset.sum_congr rfl fun j _ => e2 j, Int.toNat_of_nonneg h0', ← hsum]
      ring
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]
    exact neg_mem hx

/-- `ι_a` maps the degree-`n` part of `⋀^D Ω_{R/k}` into the degree-`(n - a - 1)` part of
`⋀^{D+1} Ω_{R[s]/k}`. -/
theorem monoMap_mem (hℬ : ∀ m : ℤ, (ℬ m : Set R[X]) = reesPiece 𝒜 m) (a : ℕ) (n : ℤ)
    (q : ⋀[R]^D Ω[R⁄k]) (hq : q ∈ kaehlerTopPieceInt k 𝒜 D n) :
    monoMap k R D a q ∈ kaehlerTopPiece k ℬ (D + 1) (n - a - 1) := by
  rw [kaehlerTopPieceInt] at hq
  split_ifs at hq with h0
  · refine AddSubgroup.closure_induction
      (p := fun q _ => monoMap k R D a q ∈ kaehlerTopPiece k ℬ (D + 1) (n - a - 1)) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨q0, a', e, b, ha', hb, hsum, rfl⟩
      have e1 : monoMap k R D a (a' • exteriorPower.ιMulti R D
          (fun j => KaehlerDifferential.D k R (b j))) =
          monomial a a' • exteriorPower.ιMulti R[X] (D + 1) (fun j => KaehlerDifferential.D k R[X]
            ((Fin.cons X (fun j => C (b j)) : Fin (D + 1) → R[X]) j)) := by
        rw [monoMap_apply, iotaMap_single, map_smul, wedgeR1_ιMulti, ← algebraMap_smul R[X] a',
          smul_smul, ← C_eq_algebraMap, mul_comm, C_mul_X_pow_eq_monomial]
        congr 2
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [Fin.cons_zero, Fin.cons_zero]
        · rw [Fin.cons_succ, Fin.cons_succ, map_D_C]
      rw [e1]
      refine AddSubgroup.subset_closure ⟨(q0 : ℤ) - a, monomial a a',
        Fin.cons (-1) (fun j => (e j : ℤ)), Fin.cons X (fun j => C (b j)), ?_, ?_, ?_, rfl⟩
      · have : monomial a a' ∈ (ℬ ((q0 : ℤ) - a) : Set R[X]) := by
          rw [hℬ]
          intro a''
          rw [coeff_monomial, Finsupp.single_apply]
          split_ifs with h
          · subst h
            refine ⟨fun _ => ?_, fun h => by omega⟩
            have e3 : ((q0 : ℤ) - a + a).toNat = q0 := by omega
            rw [e3]
            exact ha'
          · exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
        exact this
      · intro j
        have : (Fin.cons X (fun j => C (b j)) : Fin (D + 1) → R[X]) j ∈
            (ℬ ((Fin.cons (-1) (fun j => (e j : ℤ)) : Fin (D + 1) → ℤ) j) : Set R[X]) := by
          rw [hℬ]
          refine Fin.cases ?_ (fun i => ?_) j
          · rw [Fin.cons_zero, Fin.cons_zero]
            intro a''
            rw [coeff_X]
            split_ifs with h
            · subst h
              refine ⟨fun _ => ?_, fun h => by omega⟩
              have e3 : ((-1 : ℤ) + (1 : ℕ)).toNat = 0 := by omega
              rw [e3]
              exact SetLike.GradedOne.one_mem
            · exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
          · rw [Fin.cons_succ, Fin.cons_succ]
            intro a''
            rw [coeff_C]
            split_ifs with h
            · subst h
              refine ⟨fun _ => ?_, fun h => by omega⟩
              have e3 : ((e i : ℤ) + (0 : ℕ)).toNat = e i := by omega
              rw [e3]
              exact hb i
            · exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
        exact this
      · have hz : (q0 : ℤ) + ∑ j, (e j : ℤ) = n := by
          rw [← Nat.cast_sum, ← Nat.cast_add, hsum, Int.toNat_of_nonneg h0]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x _ hx
      rw [map_neg]
      exact neg_mem hx
  · rw [AddSubgroup.mem_bot] at hq
    rw [hq, map_zero]
    exact zero_mem _

end Pieces

end

end QHKernels.RationalOmega3

end
