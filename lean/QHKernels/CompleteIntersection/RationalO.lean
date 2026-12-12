module

/-
CompleteIntersection/RationalO.lean — (c) `Spec.CompleteIntersectionRationalO`, from Theorem O
(`Spec.RouteCTheoremO`) and (b), exactly as StructureSheaf/Hypersurface.lean does for `c = 1`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `irrelevant_le_span_classes_ci` — `R₊ ⊆ (x̄_1, …, x̄_N)` for any quotient `P/I` (copy of
  `RationalO.irrelevant_le_span_classes` with `I` in place of `(f)`).
* `exists_class_ne_zero` — some `x̄_i ≠ 0`: otherwise the Čech complex is `R → 0 → 0 …` and
  position `0` in degree `0` is not exact (contradicting (a), as `N - c ≥ 1`).
-/
public import QHKernels.CompleteIntersection.Main
public import QHKernels.StructureSheaf.Hypersurface
public import QHKernels.StructureSheaf.Step

@[expose] public section

namespace QHKernels.CompleteIntersection

open AlgebraicGeometry CategoryTheory QHKernels.Spec MvPolynomial

universe u

/-- `R₊ ⊆ (x̄_1, …, x̄_N)` for any quotient `P/I` graded with `x̄_i ∈ 𝒜 (w i)`. -/
theorem irrelevant_le_span_classes_ci (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ)
    (I : Ideal (MvPolynomial (Fin N) k))
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      Ideal.span (Set.range fun i : Fin N => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  classical
  set π : MvPolynomial (Fin N) k →ₐ[k] (MvPolynomial (Fin N) k ⧸ I) :=
    Ideal.Quotient.mkₐ k I with hπdef
  have hxπ : ∀ i, π (MvPolynomial.X i) ∈ 𝒜 (w i) := hx
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I a
  have h0 : GradedRing.proj 𝒜 0 (π p) = 0 := ha
  rw [QHKernels.RationalO.proj_map_eq w 𝒜 π hxπ p 0] at h0
  have hp : π p = π (∑ b ∈ p.support with Finsupp.weight w b = 0,
        MvPolynomial.monomial b (p.coeff b)) +
      π (∑ b ∈ p.support with ¬ Finsupp.weight w b = 0,
        MvPolynomial.monomial b (p.coeff b)) := by
    rw [← map_add, Finset.sum_filter_add_sum_filter_not]
    exact congrArg π p.as_sum
  change π p ∈ _
  rw [hp, h0, zero_add, map_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (Finset.mem_filter.1 hb).2 (map_zero _)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    exact hb0 (Finsupp.ext fun i => by simpa using not_exists.1 h i)
  have hmon : (MvPolynomial.monomial b (p.coeff b) : MvPolynomial (Fin N) k) =
      MvPolynomial.monomial (b - Finsupp.single i 1) (p.coeff b) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      Finsupp.sub_add_single_one_cancel hi]
  rw [hmon, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- If all `x̄_i = 0` and `R ≠ 0`, position `0` of the complex is not exact in degree `0`. -/
theorem not_exact_zero_of_classes_zero {R : Type u} [CommRing R] [Nontrivial R] {N : ℕ}
    (x : Fin N → R) (hall : ∀ i, x i = 0) (𝒢 : ℤ → AddSubgroup R) (e : Fin N → ℤ)
    (h1 : (1 : R) ∈ 𝒢 0) :
    ¬ LocCechExactAt x R (locCechPiece x R 𝒢 e 0) 0 := by
  classical
  intro hex
  let c : LocCechCochain x R :=
    Pi.single (∅ : Finset (Fin N))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ (∅ : Finset (Fin N)), x i)) R 1)
  have hc0 : ∀ σ, σ ≠ ∅ → c σ = 0 := fun σ hσ => Pi.single_eq_of_ne hσ _
  have hcmem : ∀ σ, c σ ∈ locCechPiece x R 𝒢 e 0 σ := by
    intro σ
    by_cases hσ : σ = ∅
    · subst hσ
      refine AddSubgroup.subset_closure ⟨0, 1, by simpa using h1, ?_⟩
      rw [pow_zero, one_smul]
      exact Pi.single_eq_same _ _
    · rw [hc0 σ hσ]; exact zero_mem _
  have hcard : ∀ σ : Finset (Fin N), σ.card ≠ 0 → c σ = 0 :=
    fun σ hσ => hc0 σ (fun h => hσ (by rw [h, Finset.card_empty]))
  have hd : locCechD x R c = 0 := by
    funext τ
    rcases τ.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [locCechD]
    · exact QHKernels.RationalO.localizedModule_eq_zero_of_zero
        (Finset.prod_eq_zero hi (hall i)) _
  obtain ⟨b, -, hb0, hbc⟩ := hex c hcmem hcard hd
  have hb : b = 0 := funext fun σ => hb0 σ (by omega)
  rw [hb, map_zero] at hbc
  have hc : c ∅ = LocalizedModule.mkLinearMap
      (Submonoid.powers (∏ i ∈ (∅ : Finset (Fin N)), x i)) R 1 := Pi.single_eq_same _ _
  have h : (0 : LocCechObj x R ∅) = _ := congrFun hbc ∅
  rw [hc] at h
  obtain ⟨⟨s, hs⟩, hs1⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (∏ i ∈ (∅ : Finset (Fin N)), x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ (∅ : Finset (Fin N)), x i)) R)).mp
    h.symm
  obtain ⟨n, rfl⟩ := hs
  have h2 : ((∏ i ∈ (∅ : Finset (Fin N)), x i) ^ n : R) * 1 = 0 := hs1
  simp at h2

/-- Some `x̄_i ≠ 0`, from (a). -/
theorem exists_class_ne_zero (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k)
    (hf : ∀ j, MvPolynomial.IsWeightedHomogeneous w (f j) (d j)) (hd : ∀ j, 0 < d j)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
    (hcN : c + 1 ≤ N) (I : Ideal (MvPolynomial (Fin N) k)) (hI : I = Ideal.span (Set.range f))
    [Nontrivial (MvPolynomial (Fin N) k ⧸ I)]
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i)) :
    ∃ i, Ideal.Quotient.mk I (MvPolynomial.X i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, -, -, -⟩ :=
    completeIntersectionLocalCohomology k N c w d f hf hd hreg (by omega) I hI 𝒜 hx
  refine not_exact_zero_of_classes_zero _ hcon (natPieceInt 𝒜) _ ?_ (h1 0 (by omega) 0)
  have : natPieceInt 𝒜 0 = AddSubgroup.ofClass (𝒜 0) := by simp [natPieceInt]
  rw [this]
  exact SetLike.GradedOne.one_mem (A := 𝒜)

/-- (c) for complete intersections, assuming Theorem O. -/
theorem completeIntersectionRationalO_of_theoremO (hO : Spec.RouteCTheoremO.{u}) :
    CompleteIntersectionRationalO.{u} := by
  intro k _ N c w d f hf hd hreg hcN hw I hI _ 𝒜 _ hx hQ
  obtain ⟨i0, hi0⟩ := exists_class_ne_zero k N c w d f hf hd hreg (by omega) I hI 𝒜 hx
  have hex : ∃ e : ℕ, 0 < e ∧ ∃ g ∈ 𝒜 e, g ≠ 0 := ⟨w i0, hw _, _, hx i0, hi0⟩
  obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart k _ 𝒜 hQ
  obtain ⟨t, hreach, ht, hfree⟩ := RouteC.routeCReachFinal k _ _ s hs
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists k _ _ t ht
  obtain ⟨hsm, hpr, hbir, hiso⟩ :=
    ProjCoh.routeCFinalNamedIsoOffVertex k _ 𝒜 t ht hfree hex S ℬ φ ψ hray hψ
  refine ⟨Proj ℬ, rayProjMap ℬ ψ, hsm, hpr, hbir, hiso, ?_⟩
  have hirr := (irrelevant_le_span_classes_ci k N w I 𝒜 hx).trans Ideal.le_radical
  have key := hO k _ 𝒜 s t hstart hs hreach hex S ℬ φ hray (Fin N)
    (fun i => Ideal.Quotient.mk I (MvPolynomial.X i)) w hx hw hirr
  rw [← completeIntersectionLocCechIff k N c w d f hf hd hreg hcN I hI 𝒜 hx]
  constructor
  · intro h n p hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_comm]
    exact (key i).mp (h (i + 1) (Nat.succ_pos i)) n
  · intro h i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    exact (key j).mpr fun n => h n (j + 2) (by omega)

/-- (c) for complete intersections. -/
theorem completeIntersectionRationalO : CompleteIntersectionRationalO.{u} :=
  completeIntersectionRationalO_of_theoremO QHKernels.RationalO.routeCTheoremO

end QHKernels.CompleteIntersection

end
