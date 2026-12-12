module

/-
TopForms/StepFine/HIffFine.lean — for a smooth graded domain `(A, 𝒜)` and `ω : ι →+ ZMod r`
(`A″ ⊆ A′` the weighted Rees algebras of `stepCoarse 𝒜 ω`), the correspondence between the forms
of degree `(0, 0)` of `⋀^{d+1} Ω_{A″/k}` and the forms of degree `0` of `⋀^d Ω_{A/k}`
(Proposition 5.5 of docs/notes-ja/rationality-route-c-2026-12-10.md, one chart):
`w ↔ η` iff `τ • Ψ w = ψτ η`, `Ψ` of Lemma 5.4 (`reesRootTopFormFine`), `ψτ` of Lemma K-ω.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `ReesOmegaPsiDivisible` (a `Prop`, NOT proved here): the forms `ψτ η` are divisible by `τ`.
  It is the half "`ψ = ψτ / τ` is defined on all of `⋀^d Ω_{A/k}`" of Lemma K-ω, which
  `Spec.ReesOmegaPsiFineZero` does not contain (that statement only characterises the forms `y`
  of degree `(m, 0)` by `τ • y ∈ ψτ(…)`); it needs `fixedIdeal ≠ ⊥`.
* `rees_r_top_induction`: every top form of `A″` is a sum of `a · db_1 ∧ … ∧ db_d ∧ dτ″`.
* `IsPsiPair`: the formulas characterising `Ψ` and `ψτ`; `isPsiPair_unique`.
* `fine_mid`: the correspondence, from `Spec.ReesOmegaPsiFineZero` and `ReesOmegaPsiDivisible`.
-/
public import QHKernels.TopForms.StepFine.HIffForms
public import QHKernels.TopForms.StepFine.HIffMid
public import QHKernels.TopForms.StepFine.FineRootMain
public import QHKernels.TopForms.StepRoot.StepRootRank

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

universe u v

/-- The forms `ψτ η` are divisible by `τ` (see the file header). -/
def ReesOmegaPsiDivisible : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (r : ℕ) [NeZero r] (ω : ι →+ ZMod r),
    2 ≤ r → Algebra.Smooth k A → fixedIdeal (stepCoarse 𝒜 ω) ≠ ⊥ →
    ∀ (τ : weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
      (inc : A →+* weightedReesAdjoin (stepCoarse 𝒜 ω) 1),
      (τ : A[T;T⁻¹]) = T (-1) → (∀ a, (inc a : A[T;T⁻¹]) = C a) →
    ∀ d : ℕ, Subsingleton (⋀[A]^(d + 1) Ω[A⁄k]) →
      ∀ (a : A) (b : Fin d → A),
        ∃ y : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
            Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k],
          τ • y = inc a • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
            (fun j => KaehlerDifferential.D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
              (Fin.lastCases τ (fun i => inc (b i)) j))

attribute [local instance] stepCoarseGradedAlgebra reesIncAlgebra reesInc_tower

noncomputable section

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

/-- Every top form of `A″` is a sum of terms `a · db_1 ∧ … ∧ db_d ∧ dτ″`. -/
theorem rees_r_top_induction (hA : Algebra.Smooth k A) (d : ℕ)
    (hsub : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k]))
    {P : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) r]^(d + 1)
      Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) r⁄k] → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (a : weightedReesAdjoin (stepCoarse 𝒜 ω) r)
      (b : Fin d → weightedReesAdjoin (stepCoarse 𝒜 ω) r),
      P (a • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (d + 1)
        (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) r)
          (Fin.lastCases (reesTauR (stepCoarse 𝒜 ω)) b j))))
    (x : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) r]^(d + 1)
      Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) r⁄k]) : P x := by
  have hτ1 : ((reesTau (stepCoarse 𝒜 ω) : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) : A[T;T⁻¹]) =
      T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain ⟨ddC, hC1, hddC⟩ := exists_fineHomDer 𝒜 ω r (reesTauR (stepCoarse 𝒜 ω)) rfl
    (reesRootFormallySmoothOverTau k A r (stepCoarse 𝒜 ω) hA _ rfl)
  obtain ⟨ddB, hB1, hddB⟩ := exists_fineHomDer 𝒜 ω 1 (reesTau (stepCoarse 𝒜 ω)) rfl
    (reesFormallySmoothOverTau k A r (stepCoarse 𝒜 ω) hA _ hτ1)
  have hB : Algebra.Smooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) :=
    extendedWeightedReesSmooth k A r (stepCoarse 𝒜 ω) hA
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) := hB.1
  have hsC : ddC.liftKaehlerDifferential (D k _ (reesTauR (stepCoarse 𝒜 ω))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hC1]
  have hsB : ddB.liftKaehlerDifferential (D k _ (reesTau (stepCoarse 𝒜 ω))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hB1]
  have hrk := rees_rank_zero (stepCoarse 𝒜 ω) ddB.liftKaehlerDifferential hsB (d + 1)
  obtain ⟨ρ₀, hρ⟩ := exists_rees_retraction (k := k) (stepCoarse 𝒜 ω)
  have hinj := psi0_injective k ddC.liftKaehlerDifferential ddB.liftKaehlerDifferential
    (reesTauR (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω)) r hsC hsB
    (algebraMap_reesTauR (stepCoarse 𝒜 ω)) (rees_aeval_surjective (stepCoarse 𝒜 ω))
    (rees_aeval_ker (stepCoarse 𝒜 ω)) ρ₀ hρ d hrk
  refine top_last_induction k ddC.liftKaehlerDifferential (reesTauR (stepCoarse 𝒜 ω)) hsC d
    (fun η => ?_) h0 hadd hgen x
  apply hinj
  rw [map_zero, psi0_apply, contr_map_eq_zero _ _ (fun v => apply_projU _ _ hsC v), map_zero,
    map_zero]

/-- The formulas characterising `Ψ` (semilinear, `… ∧ dτ″ ↦ τ^{r-1} … ∧ dτ`) and `ψτ`
(`a · db_1 ∧ … ∧ db_d ↦ a · db_1 ∧ … ∧ db_d ∧ dτ`). -/
def IsPsiPair (d : ℕ)
    (Ψ : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) r]^(d + 1)
        Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) r⁄k] →+
      ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
        Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k])
    (ψτ : ⋀[A]^d Ω[A⁄k] →+ ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
        Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k]) : Prop :=
  (∀ b η, Ψ (b • η) = reesInc (stepCoarse 𝒜 ω) b • Ψ η) ∧
  (∀ b : Fin d → weightedReesAdjoin (stepCoarse 𝒜 ω) r,
    Ψ (exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) r) (d + 1) (fun j =>
      D k (weightedReesAdjoin (stepCoarse 𝒜 ω) r)
        (Fin.lastCases (reesTauR (stepCoarse 𝒜 ω)) b j))) =
    reesTau (stepCoarse 𝒜 ω) ^ (r - 1) •
      exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
        (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
          (Fin.lastCases (reesTau (stepCoarse 𝒜 ω))
            (fun i => reesInc (stepCoarse 𝒜 ω) (b i)) j))) ∧
  ∀ (a : A) (b : Fin d → A),
    ψτ (a • exteriorPower.ιMulti A d (fun j => D k A (b j))) =
      reesC (stepCoarse 𝒜 ω) a •
        exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
          (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
            (Fin.lastCases (reesTau (stepCoarse 𝒜 ω))
              (fun i => reesC (stepCoarse 𝒜 ω) (b i)) j))

variable {𝒜 ω}

theorem isPsiPair_unique (hA : Algebra.Smooth k A) {d : ℕ}
    (hsub : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) {Ψ Ψ' ψτ ψτ'}
    (h : IsPsiPair 𝒜 ω d Ψ ψτ) (h' : IsPsiPair 𝒜 ω d Ψ' ψτ') : Ψ = Ψ' ∧ ψτ = ψτ' := by
  constructor
  · refine DFunLike.ext _ _ fun η => ?_
    exact rootPsi_unique k (reesInc (stepCoarse 𝒜 ω)) (reesTauR (stepCoarse 𝒜 ω))
      (reesTau (stepCoarse 𝒜 ω)) r d (rees_r_top_induction 𝒜 ω hA d hsub) Ψ Ψ' h.1 h.2.1
      h'.1 h'.2.1 η
  · refine DFunLike.ext _ _ fun η => ?_
    exact psiTau_unique k (reesC (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω)) d ψτ ψτ'
      h.2.2 h'.2.2 η

end

section Mid

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

/-- The correspondence of one chart; see the file header. -/
theorem fine_mid (hpsi : Spec.ReesOmegaPsiFineZero.{u, 0}) (hdivP : ReesOmegaPsiDivisible.{u, 0})
    (hr : 2 ≤ r) (hA : Algebra.Smooth k A) (hfix : fixedIdeal (stepCoarse 𝒜 ω) ≠ ⊥) (d : ℕ)
    (hsub : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) :
    ∃ Ψ ψτ, IsPsiPair 𝒜 ω d Ψ ψτ ∧
      ∃ F : kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) (0, 0) ≃+ kaehlerTopPiece k 𝒜 d 0,
        ∀ (w : kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) (0, 0))
          (η : kaehlerTopPiece k 𝒜 d 0),
          F w = η ↔ reesTau (stepCoarse 𝒜 ω) • Ψ w = ψτ η := by
  have hτ1 : ((reesTau (stepCoarse 𝒜 ω) : weightedReesAdjoin (stepCoarse 𝒜 ω) 1) : A[T;T⁻¹]) =
      T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain ⟨Ψ, hΨs, hΨf, hΨinj, hΨmem, hΨsurj⟩ := reesRootTopFormFine.{u, 0} k A ι 𝒜 r ω hA
    (reesInc (stepCoarse 𝒜 ω)) (reesTauR (stepCoarse 𝒜 ω)) (reesTau (stepCoarse 𝒜 ω))
    (fun z => rfl) rfl hτ1 d hsub
  obtain ⟨ψτ, hψ, hψinj, hiff⟩ := hpsi k A ι 𝒜 r ω hr hA hfix (reesTau (stepCoarse 𝒜 ω))
    (reesC (stepCoarse 𝒜 ω)) hτ1 (fun a => rfl) d hsub
  have hB : Algebra.Smooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) :=
    extendedWeightedReesSmooth k A r (stepCoarse 𝒜 ω) hA
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) := hB.1
  have hdiv : ∀ η : ⋀[A]^d Ω[A⁄k], ∃ y, reesTau (stepCoarse 𝒜 ω) • y = ψτ η := by
    intro η
    refine top_induction k d (P := fun η => ∃ y, reesTau (stepCoarse 𝒜 ω) • y = ψτ η)
      ⟨0, by rw [smul_zero, map_zero]⟩ ?_ ?_ η
    · rintro x y ⟨y1, e1⟩ ⟨y2, e2⟩
      exact ⟨y1 + y2, by rw [smul_add, e1, e2, map_add]⟩
    · intro a b
      obtain ⟨y, hy⟩ := hdivP k A ι 𝒜 r ω hr hA hfix (reesTau (stepCoarse 𝒜 ω))
        (reesC (stepCoarse 𝒜 ω)) hτ1 (fun a => rfl) d hsub a b
      exact ⟨y, by rw [hy, hψ]⟩
  let t : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
        Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k] →+
      ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
        Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k] :=
    { toFun := fun y => reesTau (stepCoarse 𝒜 ω) • y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  obtain ⟨F, hF⟩ := midEquiv Ψ ψτ t
    (kaehlerTopPiece k (reesFinePiece 𝒜 ω r) (d + 1) (0, 0))
    (kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) (0, 0))
    (kaehlerTopPiece k 𝒜 d 0) hΨinj (hΨmem (0, 0))
    (fun y hy => hΨsurj (0, 0) (by simp) y hy) hψinj (fun y => hiff 0 y)
    (fun η _ => hdiv η)
    (fun y _ hy => reesTau_pow_smul_eq_zero (stepCoarse 𝒜 ω) (d + 1) 1 y (by
      rw [pow_one]; exact hy))
  exact ⟨Ψ, ψτ, ⟨hΨs, hΨf, hψ⟩, F, hF⟩

end Mid

end

end QHKernels.RationalOmega5

end
