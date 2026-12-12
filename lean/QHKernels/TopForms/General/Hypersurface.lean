module

/-
TopForms/General/Hypersurface.lean — consistency check: the hypersurface theorem
`Spec.HypersurfaceRationalBoth` re-derived from the general one `Spec.GeneralRationalBoth`
(`hypersurfaceRationalBoth_of_general`).  The dimension hypothesis `PuncturedTopTorsion k 𝒜 M`
comes from the Jacobian condition (`hypersurfaceKaehlerTopTorsion`) and the variables generating
`R_+`; the ring-level sides are `hypersurfaceLocCechIff` (O) and `hypersurfacePuncturedOmegaCech`
with `hypOmegaPieceEqKaehlerTopPiece` (ω).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.General.Headline

@[expose] public section

namespace QHKernels.GeneralOmega

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u

/-- `Spec.HypersurfaceRationalBoth`, from `generalRationalBoth`. -/
theorem hypersurfaceRationalBoth_of_general : Spec.HypersurfaceRationalBoth.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0 hQ
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hirr := (RationalO.irrelevant_le_span_classes k (M + 1) w f 𝒜 hx).trans Ideal.le_radical
  have hjac : ∀ i : Fin (M + 1), ∃ m : ℕ,
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ^ m ∈
        Ideal.span (Set.range fun l : Fin (M + 1) =>
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv l f)) := fun i =>
    RationalOmega.hypersurfaceJacobianOfSmooth k (M + 1) f hf0 _
      (RouteC.puncturedSmoothAway k _ 𝒜 hQ _
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (hw i) (hx i)))
  have htor : PuncturedTopTorsion k 𝒜 M := puncturedTopTorsion_of_family _ hirr
    (RationalOmega2.hypersurfaceKaehlerTopTorsion k M f hjac)
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := generalRationalBoth k _ 𝒜 hQ M htor
  refine ⟨X', π, h1, h2, h3, h4, ?_, ?_⟩
  · have key := fun i => (h (Fin (M + 1)) _ w hx hw hirr i).1
    rw [← RationalO.hypersurfaceLocCechIff k (M + 1) w d f hf hf0 hd hN hw 𝒜 hx hx0]
    constructor
    · intro hv n p hp
      obtain ⟨i, rfl⟩ : ∃ i, p = i + 2 := ⟨p - 2, by omega⟩
      exact (key i).mp (hv (i + 1) (Nat.succ_pos i)) n
    · intro hc i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (key j).mpr fun n => hc n (j + 2) (by omega)
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hpiece : hypOmegaPiece 𝒜 w = kaehlerTopPieceInt k 𝒜 M :=
      funext (RationalOmega2.hypOmegaPieceEqKaehlerTopPiece k M w f 𝒜 hx)
    refine ((h (Fin (M + 1)) _ w hx hw hirr j).2).mpr fun n hn => ?_
    have := RationalOmega.hypersurfacePuncturedOmegaCech k M w d f hf hf0 hd (by omega) hw 𝒜 hx
      hx0 hQ n hn (j + 2) (by omega)
    rwa [hpiece] at this

end QHKernels.GeneralOmega

end
