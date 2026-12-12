module

/-
Examples/Independent/Cubic.lean — `H¹(X′, O) ≠ 0` for the cubic cone (L3 of
Spec/TestsIndependent.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Chain: `projH1NecessaryAway` (Mayer–Vietoris of Mathlib, two charts `D₊(F₀)`, `D₊(F₁)`) applied to
the element `F₂²/(F₀ F₁)` of `(S_{F₀F₁})_0`; `away_sub_eq`; the ring map
`S → R[s] → R` (`s ↦ 0`); `cubicConeClassNotSum`.  No theorem of Foundations/SchemeCoh/, Foundations/ProjCoh/, Foundations/CechRees/,
StructureSheaf/, Examples/Basic/, Examples/Rational/.
-/
public import QHKernels.Examples.Independent.Proj
public import QHKernels.Examples.Independent.Ray
public import QHKernels.Examples.Independent.CubicRing

@[expose] public section

namespace QHKernels.TestsIndependent

open QHKernels.Spec HomogeneousLocalization AlgebraicGeometry

universe u

theorem fermat_cubic_rel (k : Type u) [Field k] :
    fermatGen k ![3, 3, 3] 0 ^ 3 + fermatGen k ![3, 3, 3] 1 ^ 3 + fermatGen k ![3, 3, 3] 2 ^ 3 =
      0 := by
  have h : Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]}) (fermatEq k ![3, 3, 3]) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have e : MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 =
      fermatEq k ![3, 3, 3] := by
    simp [fermatEq, Fin.sum_univ_three]
  calc fermatGen k ![3, 3, 3] 0 ^ 3 + fermatGen k ![3, 3, 3] 1 ^ 3 + fermatGen k ![3, 3, 3] 2 ^ 3
      = Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]})
          (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) := by
        simp only [fermatGen, map_add, map_pow]
    _ = Ideal.Quotient.mk (Ideal.span {fermatEq k ![3, 3, 3]}) (fermatEq k ![3, 3, 3]) :=
        congrArg _ e
    _ = 0 := h

/-- Target for `Spec.CubicStartH1Nonvanishing`. -/
theorem cubicStartH1Nonvanishing : Spec.CubicStartH1Nonvanishing.{u} := by
  intro k _ 𝒜 _ hx s hs S _ _ ℬ _ φ hray hvan
  obtain ⟨φ', hR⟩ := exists_isStartRay 𝒜 s hs ℬ φ hray
  choose F hF hφF using fun i => hR.exists_lift_C (hx i)
  have hspan : ∀ {j : ℕ}, 0 < j → ∀ {b : S}, b ∈ ℬ j → b ∈ Ideal.span (Set.range F) :=
    fun hj _ hb => hR.mem_span (fermatGen k ![3, 3, 3]) F hφF
      (exists_decomp _ 𝒜 hx) hj hb
  have hZ : F 2 ^ 3 = -(F 0 ^ 3 + F 1 ^ 3) := by
    apply hR.1
    rw [map_neg, map_add, map_pow, map_pow, map_pow, hφF, hφF, hφF, ← map_pow, ← map_pow,
      ← map_pow, ← map_add, ← map_neg]
    congr 1
    linear_combination fermat_cubic_rel k
  have hirr : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {F 0, F 1}).radical := by
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro b hb
    obtain ⟨j, hj, hbj⟩ := Set.mem_iUnion₂.1 hb
    refine (Ideal.span_le.2 ?_ : Ideal.span (Set.range F) ≤ _) (hspan hj hbj)
    rintro _ ⟨i, rfl⟩
    have h0 : F 0 ∈ Ideal.span {F 0, F 1} := Ideal.subset_span (by simp)
    have h1 : F 1 ∈ Ideal.span {F 0, F 1} := Ideal.subset_span (by simp)
    fin_cases i
    · exact Ideal.le_radical h0
    · exact Ideal.le_radical h1
    · refine ⟨3, ?_⟩
      change F 2 ^ 3 ∈ _
      rw [hZ]
      exact neg_mem (add_mem (Ideal.pow_mem_of_mem _ h0 3 (by norm_num))
        (Ideal.pow_mem_of_mem _ h1 3 (by norm_num)))
  have hW : F 2 ^ 2 ∈ ℬ (1 • (1 + 1)) := SetLike.pow_mem_graded 2 (hF 2)
  obtain ⟨a, b, hab⟩ := projH1NecessaryAway S _ ℬ (F 0) (F 1) 1 1 (hF 0) (hF 1) one_pos one_pos
    hirr hvan (Away.mk ℬ (SetLike.mul_mem_graded (hF 0) (hF 1)) 1 (F 2 ^ 2) hW)
  obtain ⟨M, n₁, n₂, a₁, b₁, E⟩ := away_sub_eq ℬ (hF 0) (hF 1) 1 (F 2 ^ 2) hW a b hab
  have hψ : ∀ i, (Polynomial.constantCoeff.comp φ') (F i) = fermatGen k ![3, 3, 3] i := by
    intro i
    rw [RingHom.comp_apply, hφF]
    simp
  have E' := congrArg (Polynomial.constantCoeff.comp φ') E
  simp only [map_mul, map_pow, map_sub, hψ] at E'
  refine cubicConeClassNotSum k (M + n₁ + n₂) (M + n₁ + n₂)
    (-(Polynomial.constantCoeff.comp φ') b₁ * fermatGen k ![3, 3, 3] 1 ^ (M + 1 + n₁))
    ((Polynomial.constantCoeff.comp φ') a₁ * fermatGen k ![3, 3, 3] 0 ^ (M + 1 + n₂)) ?_
  linear_combination E'

end QHKernels.TestsIndependent

end
