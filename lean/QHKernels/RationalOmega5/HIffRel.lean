module

/-
RationalOmega5/HIffRel.lean — one chart of the termwise identification of Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md and its naturality.  For `h ∈ 𝒜 mh` (`ω mh = 0`,
`A_h` smooth) and `hB ∈ B` with `φ hB = C h`:
* `HRel`: `z ∈ (⋀^{dd+1} Ω_{B/k})[1/hB]` and `z' ∈ (⋀^{dd} Ω_{A/k})[1/h]` are related when
  `τ • Ψ(z̃) = ψτ(z̃')` in `⋀^{dd+1} Ω_{(A_h)′/k}`;
* `chart_equiv`: `HRel` is the graph of an additive bijection between the multidegree-`0`
  pieces (from `Spec.ReesOmegaPsiFineZero` and `ReesOmegaPsiDivisible`);
* `hrel_natural`: `HRel` is compatible with the passage from `h` to a multiple `h' = h g`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.RationalOmega5.HIffChart
public import QHKernels.RationalOmega5.HIffFine

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4 QHKernels.RationalOmega5.HIffAway

universe u

attribute [local instance] stepCoarseGradedAlgebra

noncomputable section

/-- A localisation of a module all of whose elements are killed by powers of `p` is zero. -/
theorem subsingleton_loc_of_torsion {R : Type*} [CommRing R] {M : Type*}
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

/-- `exists_subgroupEquiv` for a localised module as the source (stated separately so that the
instances on the localised module are those found in the statements using it). -/
theorem exists_subgroupEquiv_loc {R : Type*} [CommRing R] (S : Submonoid R) {M : Type*}
    [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] (f : LocalizedModule S M →+ N)
    (hf : Function.Bijective f) (G : AddSubgroup (LocalizedModule S M)) (P : AddSubgroup N)
    (h : ∀ z, z ∈ G ↔ f z ∈ P) : ∃ E : G ≃+ P, ∀ z : G, (E z : N) = f z :=
  exists_subgroupEquiv f hf G P h

theorem away_subsingleton {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
    {h : A} (dd : ℕ) (htor : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0) :
    Subsingleton (⋀[Localization.Away h]^(dd + 1) Ω[Localization.Away h⁄k]) := by
  have := subsingleton_loc_of_torsion (R := A) (M := ⋀[A]^(dd + 1) Ω[A⁄k]) (p := h) htor
  exact (topLocIso_bijective k A (Localization.Away h) h (dd + 1)).surjective.subsingleton

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)
  {B : Type u} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)
  (hω : ω mh = 0) {hB : B} (hhB : φ hB = C h)

/-- The relation of one chart; see the file header. -/
def HRel (dd : ℕ) (z : LocalizedModule (Submonoid.powers hB) (⋀[B]^(dd + 1) Ω[B⁄k]))
    (z' : LocalizedModule (Submonoid.powers h) (⋀[A]^dd Ω[A⁄k])) : Prop :=
  ∃ Ψ ψτ, IsPsiPair (awayPiece 𝒜 hh) ω dd Ψ ψτ ∧
    reesTau (stepCoarse (awayPiece 𝒜 hh) ω) • Ψ (leftIso 𝒜 ω hh hstep hω hhB (dd + 1) z) =
      ψτ (topLocIso k A (Localization.Away h) h dd z')

omit [NeZero r] in
theorem away_fixedIdeal_ne_bot (h0 : h ≠ 0)
    (hnz : ∃ (m : ι) (z : A), z ∈ 𝒜 m ∧ ω m ≠ 0 ∧ z ≠ 0) :
    fixedIdeal (stepCoarse (awayPiece 𝒜 hh) ω) ≠ ⊥ := by
  obtain ⟨m, z, hz, hm, hz0⟩ := hnz
  have hle : Submonoid.powers h ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hinj := IsLocalization.injective (Localization.Away h) hle
  intro hbot
  have hmem : algebraMap A (Localization.Away h) z ∈ fixedIdeal (stepCoarse (awayPiece 𝒜 hh) ω) :=
    Ideal.subset_span ⟨ω m, hm, mem_stepCoarse_of_mem (awayPiece 𝒜 hh) ω rfl
      (algebraMap_mem_awayPiece 𝒜 hh hz)⟩
  rw [hbot, Ideal.mem_bot] at hmem
  exact hz0 (hinj (hmem.trans (map_zero _).symm))

/-- `Ψ` and `ψτ` exist on every chart. -/
theorem exists_isPsiPair (hpsi : Spec.ReesOmegaPsiFineZero.{u, 0})
    (hdivP : ReesOmegaPsiDivisible.{u, 0}) (hr : 2 ≤ r) (h0 : h ≠ 0)
    (hsm : Algebra.Smooth k (Localization.Away h))
    (hnz : ∃ (m : ι) (z : A), z ∈ 𝒜 m ∧ ω m ≠ 0 ∧ z ≠ 0) (dd : ℕ)
    (htor : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0) :
    ∃ Ψ ψτ, IsPsiPair (awayPiece 𝒜 hh) ω dd Ψ ψτ := by
  have hdom : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  obtain ⟨Ψ, ψτ, hp, -⟩ := fine_mid (awayPiece 𝒜 hh) ω hpsi hdivP hr hsm
    (away_fixedIdeal_ne_bot 𝒜 ω hh h0 hnz) dd (away_subsingleton dd htor)
  exact ⟨Ψ, ψτ, hp⟩

/-- `HRel` is the graph of an additive bijection between the multidegree-`0` pieces. -/
theorem chart_equiv (hpsi : Spec.ReesOmegaPsiFineZero.{u, 0})
    (hdivP : ReesOmegaPsiDivisible.{u, 0}) (hr : 2 ≤ r) (h0 : h ≠ 0)
    (hsm : Algebra.Smooth k (Localization.Away h))
    (hnz : ∃ (m : ι) (z : A), z ∈ 𝒜 m ∧ ω m ≠ 0 ∧ z ≠ 0) (dd : ℕ)
    (htor : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0)
    {δ : stepLattice ω} (hδ : (δ : ι × ℤ) = (mh, 0)) (hBδ : hB ∈ ℬ δ) :
    ∃ F : AddSubgroup.closure {z | ∃ (j : ℕ) (η : ⋀[B]^(dd + 1) Ω[B⁄k]),
          η ∈ kaehlerTopPiece k ℬ (dd + 1) (0 + j • δ) ∧
          hB ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers hB) _ η} ≃+
        AddSubgroup.closure {z | ∃ (j : ℕ) (η : ⋀[A]^dd Ω[A⁄k]),
          η ∈ kaehlerTopPiece k 𝒜 dd (0 + j • mh) ∧
          h ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers h) _ η},
      ∀ z z', F z = z' ↔ HRel 𝒜 ω hh hstep hω hhB dd z z' := by
  have hdom : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have hsub := away_subsingleton dd htor
  obtain ⟨Ψ, ψτ, hp, F, hF⟩ := fine_mid (awayPiece 𝒜 hh) ω hpsi hdivP hr hsm
    (away_fixedIdeal_ne_bot 𝒜 ω hh h0 hnz) dd hsub
  obtain ⟨EL, hEL⟩ := exists_subgroupEquiv_loc (Submonoid.powers hB) (leftIso 𝒜 ω hh hstep hω hhB (dd + 1))
    (leftIso_bijective 𝒜 ω hh hstep hω hhB (dd + 1)) _ _
    (leftIso_mem_iff 𝒜 ω hh hstep hω hhB hδ hBδ (dd + 1))
  obtain ⟨ER, hER⟩ := exists_subgroupEquiv_loc (Submonoid.powers h) (topLocIso k A (Localization.Away h) h dd)
    (topLocIso_bijective k A (Localization.Away h) h dd) _ _ (rightIso_mem_iff 𝒜 hh dd)
  refine ⟨EL.trans (F.trans ER.symm), fun z z' => ?_⟩
  have e1 : (EL.trans (F.trans ER.symm)) z = z' ↔ F (EL z) = ER z' := by
    change ER.symm (F (EL z)) = z' ↔ _
    rw [AddEquiv.symm_apply_eq]
  rw [e1, hF, hEL, hER]
  constructor
  · intro e
    exact ⟨Ψ, ψτ, hp, e⟩
  · rintro ⟨Ψ₂, ψτ₂, hp₂, e⟩
    obtain ⟨rfl, rfl⟩ := isPsiPair_unique hsm hsub hp hp₂
    exact e

end

section Natural

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh mh' mg : ι} {h h' g : A} (hh : h ∈ 𝒜 mh)
  (hh' : h' ∈ 𝒜 mh') (hg : g ∈ 𝒜 mg) (e : h' = h * g) (em : mh' = mh + mg)
  {B : Type u} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)
  (hω : ω mh = 0) (hω' : ω mh' = 0) {hB hB' : B} (hhB : φ hB = C h) (hhB' : φ hB' = C h')

include hg e em in
/-- `HRel` is compatible with the passage from the chart `h` to the chart `h' = h g`. -/
theorem hrel_natural (hsm : Algebra.Smooth k (Localization.Away h)) (dd : ℕ)
    (hsub : Subsingleton (⋀[Localization.Away h]^(dd + 1) Ω[Localization.Away h⁄k]))
    (hex' : ∃ Ψ' ψτ', IsPsiPair (awayPiece 𝒜 hh') ω dd Ψ' ψτ')
    (ρL : LocalizedModule (Submonoid.powers hB) (⋀[B]^(dd + 1) Ω[B⁄k]) →+
      LocalizedModule (Submonoid.powers hB') (⋀[B]^(dd + 1) Ω[B⁄k]))
    (hρLs : ∀ (a : B) z, ρL (a • z) = a • ρL z)
    (hρL : ∀ m, ρL (LocalizedModule.mkLinearMap (Submonoid.powers hB) _ m) =
      LocalizedModule.mkLinearMap (Submonoid.powers hB') _ m)
    (ρR : LocalizedModule (Submonoid.powers h) (⋀[A]^dd Ω[A⁄k]) →+
      LocalizedModule (Submonoid.powers h') (⋀[A]^dd Ω[A⁄k]))
    (hρRs : ∀ (a : A) z, ρR (a • z) = a • ρR z)
    (hρR : ∀ m, ρR (LocalizedModule.mkLinearMap (Submonoid.powers h) _ m) =
      LocalizedModule.mkLinearMap (Submonoid.powers h') _ m)
    {z : LocalizedModule (Submonoid.powers hB) (⋀[B]^(dd + 1) Ω[B⁄k])}
    {z' : LocalizedModule (Submonoid.powers h) (⋀[A]^dd Ω[A⁄k])}
    (H : HRel 𝒜 ω hh hstep hω hhB dd z z') :
    HRel 𝒜 ω hh' hstep hω' hhB' dd (ρL z) (ρR z') := by
  obtain ⟨Ψ, ψτ, hp, eq⟩ := H
  obtain ⟨Ψ', ψτ', hp'⟩ := hex'
  refine ⟨Ψ', ψτ', hp', ?_⟩
  have hu : IsUnit (algebraMap A (Localization.Away h') h) := by
    have h1 : IsUnit (algebraMap A (Localization.Away h') h') :=
      IsLocalization.Away.algebraMap_isUnit h'
    have h2 : algebraMap A (Localization.Away h') h' =
        algebraMap A (Localization.Away h') h * algebraMap A (Localization.Away h') g := by
      rw [← map_mul]; exact congrArg _ e
    rw [h2] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hfc := awayMap_mem_stepCoarse hu 𝒜 hh hh' hg e em ω
  let fA := awayMap k hu
  let f2 := reesMap fA (stepCoarse (awayPiece 𝒜 hh) ω) (stepCoarse (awayPiece 𝒜 hh') ω) hfc r
  let f1 := reesMap fA (stepCoarse (awayPiece 𝒜 hh) ω) (stepCoarse (awayPiece 𝒜 hh') ω) hfc 1
  have hcomm : ∀ c, f1 (reesInc (stepCoarse (awayPiece 𝒜 hh) ω) c) =
      reesInc (stepCoarse (awayPiece 𝒜 hh') ω) (f2 c) := fun c => Subtype.ext rfl
  have hf2τ : f2 (reesTauR (stepCoarse (awayPiece 𝒜 hh) ω)) =
      reesTauR (stepCoarse (awayPiece 𝒜 hh') ω) := Subtype.ext (laurentMap_T fA _)
  have hf1τ : f1 (reesTau (stepCoarse (awayPiece 𝒜 hh) ω)) =
      reesTau (stepCoarse (awayPiece 𝒜 hh') ω) := Subtype.ext (laurentMap_T fA _)
  have hcommC : ∀ a, f1 (reesC (stepCoarse (awayPiece 𝒜 hh) ω) a) =
      reesC (stepCoarse (awayPiece 𝒜 hh') ω) (fA a) := fun a => Subtype.ext (laurentMap_C fA a)
  have hΨ := rootPsi_natural k (reesInc (stepCoarse (awayPiece 𝒜 hh) ω))
    (reesInc (stepCoarse (awayPiece 𝒜 hh') ω)) f2 f1 hcomm
    (reesTauR (stepCoarse (awayPiece 𝒜 hh) ω)) (reesTau (stepCoarse (awayPiece 𝒜 hh) ω)) r dd
    (rees_r_top_induction (awayPiece 𝒜 hh) ω hsm dd hsub) Ψ hp.1 hp.2.1 Ψ' hp'.1
    (by intro b; rw [hf2τ, hf1τ]; exact hp'.2.1 b)
    (leftIso 𝒜 ω hh hstep hω hhB (dd + 1) z)
  have hψ := psiTau_natural k (reesC (stepCoarse (awayPiece 𝒜 hh) ω))
    (reesC (stepCoarse (awayPiece 𝒜 hh') ω)) fA f1 hcommC
    (reesTau (stepCoarse (awayPiece 𝒜 hh) ω)) dd ψτ hp.2.2 ψτ'
    (by intro a b; rw [hf1τ]; exact hp'.2.2 a b)
    (topLocIso k A (Localization.Away h) h dd z')
  have hR := topLocIso_natural k A (Localization.Away h) (Localization.Away h') h h' dd fA
    (awayMap_algebraMap k hu) ρR hρRs hρR z'
  have hL : formPull k f2 (dd + 1) (leftIso 𝒜 ω hh hstep hω hhB (dd + 1) z) =
      leftIso 𝒜 ω hh' hstep hω' hhB' (dd + 1) (ρL z) := by
    let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
      (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
    have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
      IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh hstep).commutes x).symm
    have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
      stepAway_isLocalization 𝒜 ω hh hstep hω hhB
    let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh') ω) r) :=
      (stepAwayHom 𝒜 ω hh' hstep).toRingHom.toAlgebra
    have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh') ω) r) :=
      IsScalarTower.of_algebraMap_eq fun x => ((stepAwayHom 𝒜 ω hh' hstep).commutes x).symm
    have : IsLocalization.Away hB' (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh') ω) r) :=
      stepAway_isLocalization 𝒜 ω hh' hstep hω' hhB'
    exact topLocIso_natural k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r)
      (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh') ω) r) hB hB' (dd + 1) f2
      (fun a => Subtype.ext (laurentMap_laurentAway k hu (φ a))) ρL hρLs hρL z
  have e1 := congrArg (formPull k f1 (dd + 1)) eq
  rw [formPull_smul, hΨ, hψ, hL, hR, hf1τ] at e1
  exact e1

end Natural

end

end QHKernels.RationalOmega5

end
