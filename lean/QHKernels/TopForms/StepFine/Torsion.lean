module

/-
TopForms/StepFine/Torsion.lean — the first clause of Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md: target `routeCStepOmegaTorsion`
(`Spec.RouteCStepOmegaTorsion` of Spec/RationalOmega5Step.lean, exactly as stated there).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  `step_top_torsion` (for an abstract model of a step): if `h ∈ 𝒜 mh`, `ω mh = 0`, `A_h`
is smooth and `⋀^{d+1} Ω_{A/k}` is `h`-power torsion, then `⋀^{d+1} Ω_{A_h/k} = 0`
(`topAwayEquiv`), hence `⋀^{d+2} Ω_{(A_h)″/k} = 0` (`subsingleton_top_rees_r`,
TorsionRank.lean), and `(A_h)″` is the localisation of `A″` away from `h`
(`stepAway_isLocalization`, Away.lean), so `⋀^{d+2} Ω_{A″/k}` is `h`-power torsion
(`topLoc_eq_zero`).  The target: the family `h_α` of `exists_smooth_ray_family`, the radical
statement `step_radical`, and `exists_pow_smul_eq_zero_of_mem_radical`.
-/
public import QHKernels.TopForms.StepFine.Away
public import QHKernels.TopForms.StepFine.TorsionRank
public import QHKernels.StructureSheaf.StepH
public import QHKernels.StructureSheaf.StepRadical
public import QHKernels.TopForms.ProjStart.RadicalIff
public import QHKernels.TopForms.ProjStart.StepAway
public import QHKernels.TopForms.StepRoot.StepKTop

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalO QHKernels.RationalOmega3
  QHKernels.RationalOmega4

universe u v

/-- A localisation of a module all of whose elements are killed by powers of `p` is zero. -/
theorem subsingleton_localizedModule_of_torsion {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {p : R} (hp : ∀ y : M, ∃ N : ℕ, p ^ N • y = 0) :
    Subsingleton (LocalizedModule (Submonoid.powers p) M) := by
  have key : ∀ z : LocalizedModule (Submonoid.powers p) M, z = 0 := fun z => by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨N, hN⟩ := hp m
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      exact ⟨⟨p ^ N, N, rfl⟩, by
        rw [smul_zero, smul_zero, smul_comm]
        change s • (p ^ N • m) = 0
        rw [hN, smul_zero]⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The step for one smooth chart: `⋀^{d+2} Ω_{A″/k}` is `h`-power torsion. -/
theorem step_top_torsion {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
    {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)
    {B : Type u} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
    [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)
    {mh : ι} {h : A} (hh : h ∈ 𝒜 mh) (hω : ω mh = 0)
    (hsm : Algebra.Smooth k (Localization.Away h)) {hB : B} (hhB : φ hB = C h) (d : ℕ)
    (hd : ∀ y : ⋀[A]^(d + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • y = 0)
    (y : ⋀[B]^(d + 2) Ω[B⁄k]) : ∃ N : ℕ, hB ^ N • y = 0 := by
  have hsubL : Subsingleton (LocalizedModule (Submonoid.powers h) (⋀[A]^(d + 1) Ω[A⁄k])) :=
    subsingleton_localizedModule_of_torsion hd
  have hsub1 : Subsingleton (⋀[Localization.Away h]^(d + 1) Ω[Localization.Away h⁄k]) :=
    (topAwayEquiv k A h (d + 1)).symm.injective.subsingleton
  let : GradedAlgebra (stepCoarse (awayPiece 𝒜 hh) ω) :=
    coarsePiece.gradedAlgebra (awayPiece 𝒜 hh) ω
  have hW := subsingleton_top_rees_r (stepCoarse (awayPiece 𝒜 hh) ω) hsm d hsub1
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    stepAway_isLocalization 𝒜 ω hh hstep hω hhB
  exact topLoc_eq_zero k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB (d + 2)
    (y := y) (Subsingleton.elim _ _)

/-- The first clause of Proposition 5.5. -/
theorem routeCStepOmegaTorsion : Spec.RouteCStepOmegaTorsion.{u} := by
  classical
  intro k _ R _ _ Ρ s hv hΡ D J _ _ F m J' _ _ F' m' hF hF' d htors
  have hNZ := RouteCStep_neZero D
  obtain ⟨a, h, mh0, hh, h0, hsm, hradh⟩ :=
    exists_smooth_ray_family Ρ s hv D.r (lt_trans Nat.zero_lt_one D.one_lt)
  have hω : ∀ α, D.ω (D.r • mh0 α) = 0 := fun α => by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  choose hB hBφ using fun α => D.isStep.exists_C (hω α) (hh α)
  have hrad := step_radical Ρ s hv D h (fun α => D.r • mh0 α) hh hω hradh hB hBφ
  -- `⋀^{d+1} Ω_{A/k}` is `h_α`-power torsion
  have hA : ∀ α (y : ⋀[s.A]^(d + 1) Ω[s.A⁄k]), ∃ N : ℕ, h α ^ N • y = 0 := fun α y =>
    exists_pow_smul_eq_zero_of_mem_radical F y (fun j => htors j y) (by
      rw [hF.2, ← hradh]
      exact Ideal.le_radical (Ideal.subset_span ⟨α, rfl⟩))
  have key : ∀ α (y : ⋀[D.B]^(d + 2) Ω[D.B⁄k]), ∃ N : ℕ, hB α ^ N • y = 0 := fun α y =>
    step_top_torsion s.𝒜 D.ω D.isStep (hh α) (hω α) (hsm α) (hBφ α) d (hA α) y
  let G : Fin a × {i : s.J // D.ω (s.d i) ≠ 0} → D.B := fun q => hB q.1 * D.y q.2.1
  have hset : {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i} = Set.range G := by
    ext g
    constructor
    · rintro ⟨α, i, hi, rfl⟩
      exact ⟨(α, ⟨i, hi⟩), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2.1, q.2.2, rfl⟩
  obtain ⟨G', rfl⟩ : ∃ G' : J' → D.B, G' = F' := ⟨F', rfl⟩
  have hF'' : IsRayGenerators D.ℬ D.χ' G' m' := hF'
  change ∀ (j' : J') (y : ⋀[D.B]^(d + 2) Ω[D.B⁄k]), ∃ N : ℕ, G' j' ^ N • y = 0
  intro j' y
  have hmem : G' j' ∈ (Ideal.span (Set.range G)).radical := by
    rw [← hset, hrad]
    change G' j' ∈ (rayIrrelevant D.ℬ D.χ').radical
    rw [← hF''.2]
    exact Ideal.le_radical (Ideal.subset_span ⟨j', rfl⟩)
  refine exists_pow_smul_eq_zero_of_mem_radical G y (fun q => ?_) hmem
  obtain ⟨N, hN⟩ := key q.1 y
  refine ⟨N, ?_⟩
  change (hB q.1 * D.y q.2.1) ^ N • y = 0
  rw [mul_pow, mul_comm, mul_smul, hN, smul_zero]

end QHKernels.RationalOmega5

end
