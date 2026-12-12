module

/-
Resolution/ProjSmooth.lean — proofs of the propositions in Spec/RouteCProjSmooth.lean (task T050 =
C04 of lean/PLAN-scheme-M.md, lemma L5).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `smooth_awayι_comp`: the chart `Spec (A_f)_0 → Proj 𝒜 → Spec A_0 → Spec k` is smooth if the
  ring map `k → (A_f)_0` is.
* `routeCProjSmoothOfAwayCover`, `routeCProjSmoothOfAway`: the two targets.
-/
public import QHKernels.Spec.RouteCProjSmooth

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u v

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

theorem smooth_awayι_comp (d : ℕ) (f : A) (hd : 0 < d) (hf : f ∈ 𝒜 d)
    (h : ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap k (𝒜 0))).Smooth) :
    Smooth (Proj.awayι 𝒜 f hf hd ≫ Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact h

/-- Target for `Spec.RouteCProjSmoothOfAwayCover`. -/
theorem routeCProjSmoothOfAwayCover : Spec.RouteCProjSmoothOfAwayCover.{u, v} := by
  intro k A _ _ _ 𝒜 _ κ f m f_deg hm hf h
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 f f_deg hm hf).openCover]
  intro j
  exact smooth_awayι_comp 𝒜 (m j) (f j) (hm j) (f_deg j) (h j)

/-- Target for `Spec.RouteCProjSmoothOfAway`. -/
theorem routeCProjSmoothOfAway : Spec.RouteCProjSmoothOfAway.{u} := by
  intro k A _ _ _ 𝒜 _ h
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (Proj.affineOpenCover 𝒜).openCover]
  intro i
  let j : Σ i : ℕ+, 𝒜 i := i
  exact smooth_awayι_comp 𝒜 _ _ j.1.2 j.2.2 (h _ _ j.1.2 j.2.2)

end QHKernels.RouteC

end
