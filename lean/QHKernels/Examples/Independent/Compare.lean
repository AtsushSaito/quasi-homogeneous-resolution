module

/-
Examples/Independent/Compare.lean — the two statements of Spec/TestsIndependent.lean whose proofs DO
use the repository's general theorems (they are comparisons, not independent computations).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `a1StartVanishingTwoCharts`: uses `SchemeCoh.affineVanishingStructure` (the bridge that Mathlib
  lacks) and nothing else from the general machinery.
* `cubicStartAgreesWithTheoremO`: uses `RationalO.routeCTheoremO` (the theorem under test) and
  `ExamplesRational.irrelevant_eq_varIdeal`.
-/
public import QHKernels.Examples.Independent.A1
public import QHKernels.Examples.Independent.Cubic
public import QHKernels.Foundations.SchemeCoh.Affine
public import QHKernels.StructureSheaf.Step
public import QHKernels.Examples.Rational.Main

@[expose] public section

namespace QHKernels.TestsIndependent

open QHKernels.Spec AlgebraicGeometry

universe u

/-- Target for `Spec.A1StartVanishingTwoCharts`.  Uses ONE theorem of the repository's general
machinery: `SchemeCoh.affineVanishingStructure`. -/
theorem a1StartVanishingTwoCharts : Spec.A1StartVanishingTwoCharts.{u} := by
  intro k _ 𝒜 _ h s hs S _ _ ℬ _ φ hray
  exact a1StartVanishingOfAffine k 𝒜 h s hs S ℬ φ hray
    (fun U hU i hi => SchemeCoh.affineVanishingStructure _ U hU i hi)

/-- Target for `Spec.CubicStartAgreesWithTheoremO`.  Uses `RationalO.routeCTheoremO` (the
general theorem under test) and `ExamplesRational.irrelevant_eq_varIdeal`. -/
theorem cubicStartAgreesWithTheoremO : Spec.CubicStartAgreesWithTheoremO.{u} := by
  intro k _ _ 𝒜 _ hx s hs hsv S _ _ ℬ _ φ hray
  have hnv := cubicStartH1Nonvanishing k 𝒜 hx s hs S ℬ φ hray
  refine ⟨hnv, fun hall => hnv ?_⟩
  have hz : fermatGen k ![3, 3, 3] 2 ≠ 0 := by
    intro hz
    refine cubicConeClassNotSum k 0 0 0 0 ?_
    rw [hz]; ring
  have hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (Ideal.span (Set.range (fermatGen k ![3, 3, 3]))).radical := by
    rw [ExamplesRational.irrelevant_eq_varIdeal (Ideal.span {fermatEq k ![3, 3, 3]}) 𝒜
      (w := fun _ => 1) (fun _ => one_pos) hx]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact Ideal.le_radical (Ideal.subset_span ⟨l, rfl⟩)
  have hO := RationalO.routeCTheoremO k (FermatRing k ![3, 3, 3]) 𝒜 s s hs hsv RouteCReach.refl
    ⟨1, one_pos, fermatGen k ![3, 3, 3] 2, hx 2, hz⟩ S ℬ φ hray (Fin 3)
    (fermatGen k ![3, 3, 3]) (fun _ => 1) hx (fun _ => one_pos) hirr
  simp only [Nat.cast_one] at hO
  exact (hO 0).2 hall

end QHKernels.TestsIndependent

end
