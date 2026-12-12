module

/-
Examples/Tests/Chain.lean — tests T2 of Spec/Tests.lean: one singularity through the whole chain of
route C, each link a theorem whose hypotheses are discharged by the previous links.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Links (for a hypersurface `R = k[x_0..x_M]/(f)`; `chain_tail`):
  `rayModelExists` (ray subring of the final stage) →
  `routeCFinalNamedIsoOffVertex` (`X′ = Proj ℬ` smooth, `π` proper, birational, iso off the vertex) →
  `routeCTheoremO` (`H^{i+1}(X′, O) = 0` iff Čech of `R` exact at `i + 2` in degrees `≥ 0`) →
  `hypersurfaceLocCechIff` (… iff `d < Σw`) →
  `hypersurfacePuncturedOmegaCech` (Čech of `⋀^M Ω_R` exact in degrees `> 0`) →
  `routeCTheoremOmegaHypersurface` (`H^{i+1}(X′, ω) = 0`).
For the `A_1` cone with weights `(1, 3, 2)` before that:
  `a1ConeQHSetting` → `routeCStageStart` → (`start_index`: indices on the good set divide `3`, and
  `3` occurs) → `routeCStepExists` → `routeCStepValid` → `routeCReachFinal`.
-/
public import QHKernels.Examples.Tests.Fermat
public import QHKernels.Resolution.ModelMain
public import QHKernels.Resolution.M2Rees
public import QHKernels.Foundations.ProjCoh.RayProj
public import QHKernels.StructureSheaf.Step
public import QHKernels.StructureSheaf.HypCech
public import QHKernels.TopForms.Hypersurface.HypOmega
public import QHKernels.Examples.Basic.A1Weighted
public import QHKernels.Examples.Basic.A1Domain

@[expose] public section

namespace QHKernels.Tests

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational QHKernels.RouteC
  AlgebraicGeometry CategoryTheory Polynomial

universe u

/-! ### The tail of the chain, for any hypersurface -/

section Tail

variable (k : Type u) [Field k] (M : ℕ) (w : Fin (M + 1) → ℕ) (d : ℕ)
  (f : MvPolynomial (Fin (M + 1)) k)

/-- From a valid starting stage `s` and a valid free stage `t` reachable from it to the
cohomology of the named `X′`, with the ring-side statements in between. -/
theorem chain_tail (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0) (hd : 0 < d)
    (hM : 2 ≤ M) (hw : ∀ i, 0 < w i)
    [IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})]
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
    (hx0 : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0)
    (hQ : QHSetting k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) 𝒜)
    (s t : RouteCStage k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))
    (hs : s.IsStart 𝒜)
    (hsv : s.Valid {ρ : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} |
      ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n})
    (hst : RouteCReach s t)
    (htv : t.Valid {ρ : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} |
      ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n})
    (htf : t.Free) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S)
      (_ : GradedAlgebra ℬ) (φ : S →ₐ[k] t.A)
      (ψ : (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) →+* ℬ 0),
      IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A) ∧
      (∀ ρ, φ (ψ ρ : S) = t.θ ρ) ∧
      Smooth (rayProjMap ℬ ψ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})))) ∧
      IsProper (rayProjMap ℬ ψ) ∧
      Scheme.BirationalOver (rayProjMap ℬ ψ)
        (𝟙 (Spec (CommRingCat.of (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})))) ∧
      IsIso (rayProjMap ℬ ψ ∣_ puncturedSpec 𝒜) ∧
      ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤) ↔
        ∀ (n : ℕ) (p : ℕ), 2 ≤ p →
          LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
            (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
            (locCechPiece (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
              (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) (natPieceInt 𝒜)
              (fun i => (w i : ℤ)) (n : ℤ)) p) ∧
      ((∀ (n : ℕ) (p : ℕ), 2 ≤ p →
          LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
            (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
            (locCechPiece (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
              (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) (natPieceInt 𝒜)
              (fun i => (w i : ℤ)) (n : ℤ)) p) ↔ d < ∑ i, w i) ∧
      (∀ (n : ℤ), 0 < n → ∀ p : ℕ, 2 ≤ p →
        LocCechExactAt (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
          (⋀[MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}]^M
            Ω[(MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})⁄k])
          (locCechPiece (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) _
            (hypOmegaPiece 𝒜 w) (fun i => (w i : ℤ)) n) p) ∧
      ∀ i : ℕ, 0 < i → CohomologyVanishesOn (Omega.canonicalModule (rayProjMap ℬ ψ ≫ Spec.map
        (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}))))
        M) i ⊤ := by
  have hpos : ∃ e : ℕ, 0 < e ∧ ∃ g ∈ 𝒜 e, g ≠ 0 := ⟨w 0, hw 0, _, hx 0, hx0 0⟩
  -- link: the ray subring of the final stage
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists k _ _ t htv
  -- link: the named `X′`
  obtain ⟨hsm, hpr, hbi, hiso⟩ :=
    ProjCoh.routeCFinalNamedIsoOffVertex k _ 𝒜 t htv htf hpos S ℬ φ ψ hray hψ
  -- link: Theorem O for the family of the variables
  have hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range fun i =>
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))).radical := by
    rw [irrelevant_eq_varIdeal (Ideal.span {f}) 𝒜 hw hx]
    exact Ideal.le_radical
  have hO := RationalO.routeCTheoremO k _ 𝒜 s t hs hsv hst hpos S ℬ φ hray (Fin (M + 1))
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hw hirr
  -- link: the hypersurface computation of the ring side
  have hC := RationalO.hypersurfaceLocCechIff k (M + 1) w d f hf hf0 hd (by omega) hw 𝒜 hx hx0
  -- link: the ring side for `ω`
  have hW := RationalOmega.hypersurfacePuncturedOmegaCech k M w d f hf hf0 hd hM hw 𝒜 hx hx0 hQ
  -- link: Theorem ω-a
  have hOm := RationalOmega5.routeCTheoremOmegaHypersurface k M w d f hf hf0 hd hM hw 𝒜 hx hx0 hQ
    s t hs hsv hst htf S ℬ φ ψ hray hψ
  refine ⟨S, inferInstance, inferInstance, ℬ, inferInstance, φ, ψ, hray, hψ, hsm, hpr, hbi, hiso,
    ⟨fun hv n p hp => ?_, fun hc i hi => ?_⟩, hC, hW, fun i hi => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
    exact (hO j).mp (hv (j + 1) (Nat.succ_pos j)) n
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (hO j).mpr fun n => hc n (j + 2) (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (hOm j).mpr fun n hn => hW n hn (j + 2) (by omega)

end Tail

/-! ### The `A_1` cone with weights `(1, 3, 2)`: the start is not free, the index is `3` -/

section A1

variable {k : Type u} [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜]

omit [Field k] [GradedAlgebra 𝒜] in
theorem index_dvd_of_mem {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] (ℬ : ℤ → σ)
    (P : Ideal A) {e : ℤ} {a : A} (ha : a ∈ ℬ e) (haP : a ∉ P) :
    (stabLattice ℬ P).index ∣ e.natAbs := by
  have hle : AddSubgroup.zmultiples e ≤ stabLattice ℬ P :=
    (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure ⟨a, ha, haP⟩))
  have := AddSubgroup.index_dvd_of_le hle
  rwa [Int.index_zmultiples] at this

variable (h𝒜 : IsA1Grading 𝒜 1 3 2)
include h𝒜

omit [GradedAlgebra 𝒜] in
theorem a1_wt_mem (i : Fin 3) : Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X i) ∈
    𝒜 ((![1, 3, 2] : Fin 3 → ℕ) i) := by
  obtain ⟨-, -, -, h0, h1, h2⟩ := h𝒜
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

omit h𝒜 in
theorem a1_wt_pos (i : Fin 3) : 0 < (![1, 3, 2] : Fin 3 → ℕ) i := by
  fin_cases i <;> simp

/-- On the good set of a starting stage for the weights `(1, 3, 2)` every stabiliser index
divides `3`, and the index `3` occurs (at the point `x = z = s = 0`). -/
theorem start_index (s : RouteCStage k (A1Cone k)) (hs : s.IsStart 𝒜) :
    (∃ P ∈ s.G, (stabLattice s.𝒜 P).index = 3) ∧ ∀ P ∈ s.G, (stabLattice s.𝒜 P).index ∣ 3 := by
  obtain ⟨ℬ, inst, n, f, deg, θ, hℬ, hf, hgen, hθ, rfl⟩ := hs
  have key : ∀ (m : ℤ) (p : (A1Cone k)[X]), p ∈ ℬ m ↔ p ∈ reesPiece 𝒜 m := fun m p => by
    rw [← SetLike.mem_coe, hℬ]
  have hCx : C (a1Gen k 0) ∈ ℬ ((1 : ℕ) : ℤ) := (key _ _).mpr (C_mem_reesSub 𝒜 h𝒜.2.2.2.1)
  have hCy : C (a1Gen k 1) ∈ ℬ ((3 : ℕ) : ℤ) := (key _ _).mpr (C_mem_reesSub 𝒜 h𝒜.2.2.2.2.1)
  have hCz : C (a1Gen k 2) ∈ ℬ ((2 : ℕ) : ℤ) := (key _ _).mpr (C_mem_reesSub 𝒜 h𝒜.2.2.2.2.2)
  constructor
  · let P : Ideal (A1Cone k)[X] := Ideal.span {X, C (a1Gen k 0), C (a1Gen k 2)}
    have hPeq : P = (a1Line k).comap (constantCoeff : (A1Cone k)[X] →+* A1Cone k) := by
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl | rfl)
        · simp
        · simpa using a1Gen_zero_mem k
        · simpa using a1Gen_two_mem k
      · intro p hp
        have hp' : p.coeff 0 ∈ a1Line k := hp
        obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hp'
        rw [← divX_mul_X_add p, ← hab]
        refine add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) ?_
        rw [C_add, C_mul, C_mul]
        exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have hprime : P.IsPrime := by
      rw [hPeq]
      have := a1Line_isPrime k
      exact Ideal.comap_isPrime _ _
    have hhom : P.IsHomogeneous ℬ := by
      refine Ideal.homogeneous_span ℬ _ ?_
      rintro _ (rfl | rfl | rfl)
      · exact ⟨-1, (key _ _).mpr (X_mem_reesSub 𝒜)⟩
      · exact ⟨_, hCx⟩
      · exact ⟨_, hCz⟩
    have hy : C (a1Gen k 1) ∉ P := by
      rw [hPeq, Ideal.mem_comap]
      simpa using a1Gen_one_notMem k
    have hle : stabLattice ℬ P ≤ AddSubgroup.zmultiples (3 : ℤ) := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro m ⟨a, ha, haP⟩
      have ha' := (key m a).mp ha 0
      have haP' : a.coeff 0 ∉ a1Line k := by
        rw [hPeq] at haP
        exact haP
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
      by_cases hm : 0 ≤ m
      · have h3 := dvd_of_mem_of_notMem 𝒜 h𝒜 (ha'.1 (by simpa using hm)) haP'
        simp only [Nat.cast_zero, add_zero] at h3
        omega
      · exact absurd (by rw [ha'.2 (by simpa using hm)]; exact zero_mem _) haP'
    refine ⟨P, ⟨hprime, hhom, 3, a1Gen k 1, by decide, h𝒜.2.2.2.2.1, hy⟩, ?_⟩
    have h1 := index_dvd_of_mem ℬ P hCy hy
    rw [Int.natAbs_natCast] at h1
    have h2 := AddSubgroup.index_dvd_of_le hle
    rw [Int.index_zmultiples] at h2
    change (stabLattice ℬ P).index = 3
    exact Nat.dvd_antisymm h1 h2
  · rintro P ⟨hprime, -, m, g, hm, hg, hgP⟩
    change (stabLattice ℬ P).index ∣ 3
    by_cases hy : C (a1Gen k 1) ∈ P
    · have hz : C (a1Gen k 2) ∈ P := by
        refine hprime.mem_of_pow_mem 2 ?_
        rw [← C_pow, ← a1Gen_mul k, C_mul]
        exact Ideal.mul_mem_left _ _ hy
      have hx : C (a1Gen k 0) ∉ P := by
        intro hx
        refine hgP ?_
        have hg' : g ∈ varIdeal (Ideal.span {a1Eq k}) := by
          rw [← irrelevant_eq_varIdeal (Ideal.span {a1Eq k}) 𝒜 a1_wt_pos (a1_wt_mem 𝒜 h𝒜)]
          exact mem_irrelevant_of_mem_pos 𝒜 hm hg
        have hle : varIdeal (Ideal.span {a1Eq k}) ≤ P.comap (C : A1Cone k →+* (A1Cone k)[X]) := by
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact hx
          · exact hy
          · exact hz
        exact hle hg'
      have h1 := index_dvd_of_mem ℬ P hCx hx
      rw [Int.natAbs_natCast] at h1
      exact h1.trans (by norm_num)
    · have h1 := index_dvd_of_mem ℬ P hCy hy
      rwa [Int.natAbs_natCast] at h1

omit h𝒜 in
/-- The order of the cyclic quotient of a step divides the index of its point. -/
theorem step_r_dvd {R : Type u} [CommRing R] [Algebra k R] {s : RouteCStage k R}
    (D : RouteCStep s) : D.r ∣ D.n := by
  have h1 : D.ω.ker.index = D.r := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr D.surjective]
    simp
  have h2 := AddSubgroup.index_dvd_of_le D.P₀_le
  rwa [h1, D.index_P₀] at h2

end A1

/-- Target for `Spec.A1WeightedChain`. -/
theorem a1WeightedChain : Spec.A1WeightedChain.{u} := by
  intro k _ 𝒜 _ h𝒜
  have : IsDomain (A1Cone k) := a1ConeIsDomain k
  -- link 0: the setting
  have hQ : QHSetting k (A1Cone k) 𝒜 := a1ConeQHSetting k 𝒜 1 3 2 h𝒜
  -- link 1: the starting stage
  obtain ⟨s, hs, hsv⟩ := routeCStageStart k (A1Cone k) 𝒜 hQ
  obtain ⟨⟨P, hP, hP3⟩, hdvd⟩ := start_index 𝒜 h𝒜 s hs
  have hnf : ¬ s.Free := by
    intro hfree
    rw [hfree P hP, AddSubgroup.index_top] at hP3
    omega
  -- link 2: a step
  obtain ⟨D⟩ := routeCStepExists k (A1Cone k) _ s hsv hnf
  have hn : D.n = 3 := by
    have h1 := D.index_le P hP
    have h2 := hdvd D.P₀ D.P₀_mem
    rw [D.index_P₀] at h2
    rw [hP3] at h1
    exact Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h2) h1
  have hr : D.r = 3 := by
    have h1 := step_r_dvd D
    rw [hn] at h1
    rcases (Nat.dvd_prime Nat.prime_three).mp h1 with h | h
    · have := D.one_lt
      omega
    · exact h
  obtain ⟨hnv, hle, hlex⟩ := routeCStepValid k (A1Cone k) _ s hsv D
  rw [hn] at hle hlex
  -- link 3: the final stage
  obtain ⟨t, hDt, htv, htf⟩ := routeCReachFinal k (A1Cone k) _ D.next hnv
  have hst : RouteCReach s t := routeCReach_trans (RouteCReach.step RouteCReach.refl D) hDt
  -- links 4–9
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ, hsm, hpr, hbi, hiso, hOiff, hC, hW, hOm⟩ :=
    chain_tail k 2 ![1, 3, 2] (2 * 2) (a1Eq k) (isWeightedHomogeneous_a1Eq k 1 3 2 rfl)
      (a1Eq_ne_zero k) (by norm_num) le_rfl a1_wt_pos 𝒜 (a1_wt_mem 𝒜 h𝒜) (a1Gen_ne_zero k) hQ
      s t hs hsv hst htv htf
  have hcech := hC.mpr (by simp [Fin.sum_univ_three])
  exact ⟨s, hs, hsv, hnf, D, hn, hr, hnv, hle, hlex, t, hDt, htv, htf, S, inferInstance,
    inferInstance, ℬ, inferInstance, φ, ψ, hray, hψ, hsm, hpr, hbi, hiso, hcech,
    hOiff.mpr hcech, hW, hOm⟩

/-- Target for `Spec.CubicConeChain`. -/
theorem cubicConeChain : Spec.CubicConeChain.{u} := by
  intro k _ h3 𝒜 _ hx
  have ha : ∀ i, (((![3, 3, 3] : Fin 3 → ℕ) i : ℕ) : k) ≠ 0 := by
    intro i
    fin_cases i <;> simpa using h3
  have h : ∀ i, (![3, 3, 3] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  have hw : ∀ i : Fin 3, 0 < (fun _ : Fin 3 => 1) i := fun _ => one_pos
  have : IsDomain (FermatRing k ![3, 3, 3]) := fermatIsDomain k 3 _ le_rfl ha
  have hQ : QHSetting k (FermatRing k ![3, 3, 3]) 𝒜 := fermatQHSetting k 3 _ ha 𝒜 _ hw hx
  obtain ⟨s, hs, hsv⟩ := routeCStageStart k (FermatRing k ![3, 3, 3]) 𝒜 hQ
  obtain ⟨t, hst, htv, htf⟩ := routeCReachFinal k (FermatRing k ![3, 3, 3]) _ s hsv
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ, hsm, hpr, hbi, hiso, hOiff, hC, hW, hOm⟩ :=
    chain_tail k 2 (fun _ => 1) 3 (fermatEq k ![3, 3, 3])
      (isWeightedHomogeneous_fermatEq k _ _ 3 h) (prime_fermatEq k le_rfl _ ha).ne_zero
      (by norm_num) le_rfl hw 𝒜 hx (fermatGenNeZero k 3 _ le_rfl ha) hQ s t hs hsv hst htv htf
  have hnc : ¬ (3 < ∑ _i : Fin 3, 1) := by simp
  simp only [Nat.cast_one] at hOiff hC hW
  exact ⟨s, hs, hsv, t, hst, htv, htf, S, inferInstance, inferInstance, ℬ, inferInstance, φ, ψ,
    hray, hψ, hsm, hpr, hbi, hiso, fun hc => hnc (hC.mp hc), fun hv => hnc (hC.mp (hOiff.mp hv)),
    hW, hOm⟩

end QHKernels.Tests

end
