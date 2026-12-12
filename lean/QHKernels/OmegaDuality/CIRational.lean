module

/-
OmegaDuality/CIRational.lean — `Spec.CompleteIntersectionRationalBothOfJacobian`: both sides of
the rationality criterion for a weighted homogeneous complete intersection, with the Jacobian
condition as a hypothesis; and the reductions of `Spec.CompleteIntersectionRationalBoth`,
`Spec.CompleteIntersectionRationalOmega` to `Spec.CompleteIntersectionJacobianOfSmooth`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.CIGraded
public import QHKernels.OmegaDuality.Gorenstein
public import QHKernels.CompleteIntersection.Main
public import QHKernels.RouteC.M2Proj

@[expose] public section

namespace QHKernels.OmegaDuality

open QHKernels.Spec QHKernels.CompleteIntersection AlgebraicGeometry CategoryTheory

universe u

/-- The Jacobian condition gives the dimension hypothesis `PuncturedTopTorsion k 𝒜 (N - c)`. -/
theorem ci_puncturedTopTorsion (k : Type u) [Field k] (N c : ℕ) (w : Fin N → ℕ)
    (f : Fin c → MvPolynomial (Fin N) k) (h : c ≤ N) (I : Ideal (MvPolynomial (Fin N) k))
    (hI : I = Ideal.span (Set.range f))
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 (w i))
    (hjac : ∀ i : Fin N, ∃ m : ℕ, Ideal.Quotient.mk I (MvPolynomial.X i) ^ m ∈
      Ideal.span (Set.range (ciMinor h I f))) :
    PuncturedTopTorsion k 𝒜 (N - c) := by
  refine GeneralOmega.puncturedTopTorsion_of_family
    (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
    ((irrelevant_le_span_classes_ci k N w I 𝒜 hx).trans Ideal.le_radical) fun i y => ?_
  set A : Ideal (MvPolynomial (Fin N) k ⧸ I) :=
    LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial (Fin N) k ⧸ I) _ y) with hA
  have hle : Ideal.span (Set.range (ciMinor h I f)) ≤ A.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨φ, rfl⟩
    refine ⟨N - c + 1, ?_⟩
    rw [hA, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact completeIntersectionTopTorsion k N c h f I hI φ y
  have hg : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ A.radical := by
    have := Ideal.radical_mono hle (hjac i)
    rwa [Ideal.radical_idem] at this
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, ?_⟩
  rwa [hA, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hm

theorem completeIntersectionRationalBothOfJacobian :
    CompleteIntersectionRationalBothOfJacobian.{u} := by
  intro k _ N c w d f hf hd hreg hN hw I hI _ 𝒜 _ hx hQ hjac
  have hcN : c ≤ N := Nat.le_of_add_right_le hN
  obtain ⟨ρ, -, hρ⟩ := completeIntersectionTopFormGenerator k N c w d f hf hcN I hI 𝒜 hx hjac
  obtain ⟨h1, h2, h3, h4⟩ :=
    completeIntersectionLocalCohomology k N c w d f hf hd hreg hcN I hI 𝒜 hx
  obtain ⟨X', π, p1, p2, p3, p4, hω, hO⟩ := cmGorensteinTypeRational k _ 𝒜 hQ (N - c)
    (ci_puncturedTopTorsion k N c w f hcN I hI 𝒜 hx hjac) _ ρ hρ (Fin N)
    (fun i => Ideal.Quotient.mk I (MvPolynomial.X i)) w hx hw
    ((irrelevant_le_span_classes_ci k N w I 𝒜 hx).trans Ideal.le_radical) (by omega)
    (fun p _ hp n => h1 p hp n) h2 h3 h4
  refine ⟨X', π, p1, p2, p3, p4, ?_, hω⟩
  rw [hO, sub_neg]
  exact_mod_cast Iff.rfl

/-- `Spec.CompleteIntersectionRationalBoth` from the Jacobian criterion. -/
theorem completeIntersectionRationalBoth_assuming_jacobian
    (hJ : CompleteIntersectionJacobianOfSmooth.{u}) : CompleteIntersectionRationalBoth.{u} := by
  intro k _ N c w d f hf hd hreg hN hw I hI _ 𝒜 _ hx hQ
  have hcN : c ≤ N := Nat.le_of_add_right_le hN
  exact completeIntersectionRationalBothOfJacobian k N c w d f hf hd hreg hN hw I hI 𝒜 hx hQ
    fun i => hJ k N c f hreg hcN I hI _
      (RouteC.puncturedSmoothAway k _ 𝒜 hQ _
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (hw i) (hx i)))

/-- `Spec.CompleteIntersectionRationalOmega` from the Jacobian criterion. -/
theorem completeIntersectionRationalOmega_assuming_jacobian
    (hJ : CompleteIntersectionJacobianOfSmooth.{u}) : CompleteIntersectionRationalOmega.{u} := by
  intro k _ N c w d f hf hd hreg hN hw I hI _ 𝒜 _ hx hQ
  obtain ⟨X', π, p1, p2, p3, p4, -, hω⟩ := completeIntersectionRationalBoth_assuming_jacobian hJ
    k N c w d f hf hd hreg hN hw I hI 𝒜 hx hQ
  exact ⟨X', π, p1, p2, p3, p4, hω⟩

end QHKernels.OmegaDuality

end
