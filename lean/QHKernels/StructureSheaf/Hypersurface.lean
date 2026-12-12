module

/-
StructureSheaf/Hypersurface.lean — the hypersurface theorem on the O side
(`Spec.HypersurfaceRationalO`), CONDITIONAL on Theorem O (`Spec.RouteCTheoremO`).
* `hypersurfaceRationalO_assuming_theoremO` — from Theorem O and the ring level statement
  `Spec.HypersurfaceLocCechIff`, both as hypotheses;
* `hypersurfaceRationalO_of_theoremO` — from Theorem O alone (the ring level statement is
  `hypersurfaceLocCechIff` of StructureSheaf/HypCech.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Assembly: a starting stage `s` (`routeCStageStart`), a final stage `t` reachable from it
(`routeCReachFinal`), a ray subring `(S, ℬ, φ)` of `t` with `ψ : R → ℬ_0` (`rayModelExists`),
`X′ = Proj ℬ`, `π = rayProjMap ℬ ψ` with its four properties (`routeCFinalNamedIsoOffVertex`);
Theorem O is applied to the classes of the variables (`irrelevant_le_span_classes`).
-/
public import QHKernels.Spec.RationalO
public import QHKernels.StructureSheaf.HypTop
public import QHKernels.StructureSheaf.HypCech
public import QHKernels.Foundations.ProjCoh.RayProj

@[expose] public section

namespace QHKernels.RationalO

open AlgebraicGeometry CategoryTheory QHKernels.Spec

universe u

/-- `Spec.HypersurfaceRationalO`, assuming Theorem O and the ring level statement. -/
theorem hypersurfaceRationalO_assuming_theoremO (hO : Spec.RouteCTheoremO.{u})
    (hC : Spec.HypersurfaceLocCechIff.{u}) : Spec.HypersurfaceRationalO.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0 hQ
  have hex : ∃ e : ℕ, 0 < e ∧ ∃ g ∈ 𝒜 e, g ≠ 0 :=
    ⟨w ⟨0, by omega⟩, hw _, _, hx ⟨0, by omega⟩, hx0 _⟩
  obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart k _ 𝒜 hQ
  obtain ⟨t, hreach, ht, hfree⟩ := RouteC.routeCReachFinal k _ _ s hs
  obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists k _ _ t ht
  obtain ⟨hsm, hpr, hbir, hiso⟩ :=
    ProjCoh.routeCFinalNamedIsoOffVertex k _ 𝒜 t ht hfree hex S ℬ φ ψ hray hψ
  refine ⟨Proj ℬ, rayProjMap ℬ ψ, hsm, hpr, hbir, hiso, ?_⟩
  have hirr := (irrelevant_le_span_classes k N w f 𝒜 hx).trans Ideal.le_radical
  have key := hO k _ 𝒜 s t hstart hs hreach hex S ℬ φ hray (Fin N)
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hw hirr
  rw [← hC k N w d f hf hf0 hd hN hw 𝒜 hx hx0]
  constructor
  · intro h n p hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_comm]
    exact (key i).mp (h (i + 1) (Nat.succ_pos i)) n
  · intro h i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    exact (key j).mpr fun n => h n (j + 2) (by omega)

/-- `Spec.HypersurfaceRationalO`, assuming Theorem O only. -/
theorem hypersurfaceRationalO_of_theoremO (hO : Spec.RouteCTheoremO.{u}) :
    Spec.HypersurfaceRationalO.{u} :=
  hypersurfaceRationalO_assuming_theoremO hO hypersurfaceLocCechIff

end QHKernels.RationalO

end
