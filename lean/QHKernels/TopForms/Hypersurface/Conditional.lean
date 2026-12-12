module

/-
TopForms/Hypersurface/Conditional.lean — CONDITIONAL assembly of the goal:
`Spec.RouteCTheoremOmegaHypersurface → Spec.HypersurfaceRationalBoth` (and
`→ Spec.HypersurfaceRationalOmega`).  The theorems of this file take Theorem ω-a of the note
for a hypersurface as a hypothesis; they are not proofs of the goal and have no line in
targets.txt.  The hypothesis is supplied in TopForms/StepFine/Final.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Assembly: the same `X′ = Proj ℬ`, `π = rayProjMap ℬ ψ` as in StructureSheaf/Hypersurface.lean; the O
side is `routeCTheoremO` with `hypersurfaceLocCechIff`, the ω side is the hypothesis with
`hypersurfacePuncturedOmegaCech`.
-/
public import QHKernels.TopForms.Hypersurface.HypOmega
public import QHKernels.StructureSheaf.Step
public import QHKernels.StructureSheaf.Hypersurface

@[expose] public section

namespace QHKernels.RationalOmega

open AlgebraicGeometry CategoryTheory QHKernels.Spec QHKernels.RationalO

universe u

/-- `Spec.HypersurfaceRationalBoth`, assuming Theorem ω-a for hypersurfaces. -/
theorem hypersurfaceRationalBoth_assuming_theoremOmega
    (hΩ : Spec.RouteCTheoremOmegaHypersurface.{u}) : Spec.HypersurfaceRationalBoth.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0 hQ
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hex : ∃ e : ℕ, 0 < e ∧ ∃ g ∈ 𝒜 e, g ≠ 0 := ⟨w 0, hw _, _, hx 0, hx0 _⟩
  obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart k _ 𝒜 hQ
  obtain ⟨t, hreach, ht, hfree⟩ := RouteC.routeCReachFinal k _ _ s hs
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists k _ _ t ht
  obtain ⟨hsm, hpr, hbir, hiso⟩ :=
    ProjCoh.routeCFinalNamedIsoOffVertex k _ 𝒜 t ht hfree hex S ℬ φ ψ hray hψ
  refine ⟨Proj ℬ, rayProjMap ℬ ψ, hsm, hpr, hbir, hiso, ?_, ?_⟩
  · have hirr := (irrelevant_le_span_classes k (M + 1) w f 𝒜 hx).trans Ideal.le_radical
    have key := routeCTheoremO k _ 𝒜 s t hstart hs hreach hex S ℬ φ hray (Fin (M + 1))
      (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hw hirr
    rw [← hypersurfaceLocCechIff k (M + 1) w d f hf hf0 hd hN hw 𝒜 hx hx0]
    constructor
    · intro h n p hp
      obtain ⟨i, rfl⟩ : ∃ i, p = i + 2 := ⟨p - 2, by omega⟩
      exact (key i).mp (h (i + 1) (Nat.succ_pos i)) n
    · intro h i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (key j).mpr fun n => h n (j + 2) (by omega)
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (hΩ k M w d f hf hf0 hd (by omega) hw 𝒜 hx hx0 hQ s t hstart hs hreach hfree S ℬ φ ψ
      hray hψ j).mpr fun n hn =>
        hypersurfacePuncturedOmegaCech k M w d f hf hf0 hd (by omega) hw 𝒜 hx hx0 hQ n hn
          (j + 2) (by omega)

/-- `Spec.HypersurfaceRationalOmega`, assuming Theorem ω-a for hypersurfaces. -/
theorem hypersurfaceRationalOmega_assuming_theoremOmega
    (hΩ : Spec.RouteCTheoremOmegaHypersurface.{u}) : Spec.HypersurfaceRationalOmega.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0 hQ
  obtain ⟨X', π, h1, h2, h3, h4, -, h6⟩ :=
    hypersurfaceRationalBoth_assuming_theoremOmega hΩ k N w d f hf hf0 hd hN hw 𝒜 hx hx0 hQ
  exact ⟨X', π, h1, h2, h3, h4, h6⟩

end QHKernels.RationalOmega

end
