module

/-
Examples/Tests/ByHandO.lean — test T3 of Spec/Tests.lean, second half: `H^i(X′, O) = 0`, `i > 0`, for the
`A_1` cone with weights `(1, 1, 1)`, from `RouteCTheoremO` applied to the family `(x, y)` and the
computation by hand of Examples/Tests/ByHand.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Links: `a1StdCechByHand` (ring side, by hand) → `routeCTheoremO` (family `(x, y)`; it generates
`R_+` up to radical because `z² = x y`).  `hypersurfaceLocCechIff` is not used.
-/
public import QHKernels.Examples.Tests.ByHand
public import QHKernels.StructureSheaf.Step
public import QHKernels.Examples.Rational.Main

@[expose] public section

namespace QHKernels.Tests

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational AlgebraicGeometry
  CategoryTheory

universe u

/-- Target for `Spec.A1StdVanishingByHand`. -/
theorem a1StdVanishingByHand : Spec.A1StdVanishingByHand.{u} := by
  intro k _ 𝒜 _ h𝒜 s t hs hsv hst S _ _ ℬ _ φ hray i hi
  have hx : ∀ l : Fin 3, Ideal.Quotient.mk (Ideal.span {a1Eq k}) (MvPolynomial.X l) ∈
      𝒜 ((fun _ : Fin 3 => 1) l) := a1Gen_mem_one 𝒜 h𝒜
  have hw : ∀ l : Fin 3, 0 < (fun _ : Fin 3 => 1) l := fun _ => one_pos
  have hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (Ideal.span (Set.range fun j : Fin 2 => a1Gen k (Fin.castSucc j))).radical := by
    rw [irrelevant_eq_varIdeal (Ideal.span {a1Eq k}) 𝒜 hw hx]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have h0 : a1Gen k 0 ∈ Ideal.span (Set.range fun j : Fin 2 => a1Gen k (Fin.castSucc j)) :=
      Ideal.subset_span ⟨0, rfl⟩
    have h1 : a1Gen k 1 ∈ Ideal.span (Set.range fun j : Fin 2 => a1Gen k (Fin.castSucc j)) :=
      Ideal.subset_span ⟨1, rfl⟩
    fin_cases l
    · exact Ideal.le_radical h0
    · exact Ideal.le_radical h1
    · refine ⟨2, ?_⟩
      change a1Gen k 2 ^ 2 ∈ _
      rw [← a1Gen_mul k]
      exact Ideal.mul_mem_left _ _ h1
  have hO := RationalO.routeCTheoremO k (A1Cone k) 𝒜 s t hs hsv hst
    ⟨1, one_pos, a1Gen k 0, a1Gen_mem_one 𝒜 h𝒜 0, a1Gen_ne_zero k 0⟩ S ℬ φ hray (Fin 2)
    (fun j : Fin 2 => a1Gen k (Fin.castSucc j)) (fun _ => 1)
    (fun j => a1Gen_mem_one 𝒜 h𝒜 (Fin.castSucc j)) (fun _ => one_pos) hirr
  simp only [Nat.cast_one] at hO
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact (hO j).mpr fun n => a1StdCechByHand k 𝒜 h𝒜 n (j + 2) (by omega)

end QHKernels.Tests

end
