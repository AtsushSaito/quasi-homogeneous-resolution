module

/-
TopForms/StepRoot/StepRootInj.lean — the injectivity of `psi0` for `B = C[X]/(X^r − t)`
(Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md), from the rank statement for `B`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`σ : Ω_{B/k} → B ⊗_C Ω_{C/k}` is the `B`-linear map with `σ(dc) = 1 ⊗ π_C(dc)` and `σ(dx) = 0`
(`π_C` the projection along `dt`); `ρ₀ : B → C` is a `C`-linear retraction.
-/
public import QHKernels.TopForms.StepRoot.StepRootDer

@[expose] public section

namespace QHKernels.RationalOmega4

open KaehlerDifferential TensorProduct Polynomial

noncomputable section

theorem wedgeL_zero {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E] (n : ℕ) :
    wedgeL (0 : E) n = (0 : ⋀[S]^n E →ₗ[S] ⋀[S]^(n + 1) E) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply, wedgeL_ιMulti, LinearMap.zero_apply]
  exact (exteriorPower.ιMulti S (n + 1)).map_coord_zero 0 (by simp)

variable (k : Type*) [CommRing k] {C B : Type*} [CommRing C] [CommRing B] [Algebra k C]
  [Algebra k B] [Algebra C B] [IsScalarTower k C B]

/-- `c ↦ 1 ⊗ π_C(dc)`. -/
def tensorDer (sC : Ω[C⁄k] →ₗ[C] C) (t : C) : C →ₗ[k] B ⊗[C] Ω[C⁄k] where
  toFun c := (1 : B) ⊗ₜ[C] projU sC (D k C t) (D k C c)
  map_add' a b := by rw [map_add, map_add, tmul_add]
  map_smul' a c := by
    rw [Derivation.map_smul, LinearMap.map_smul_of_tower, RingHom.id_apply,
      TensorProduct.tmul_smul]

theorem tensorDer_apply (sC : Ω[C⁄k] →ₗ[C] C) (t c : C) :
    tensorDer k (B := B) sC t c = (1 : B) ⊗ₜ[C] projU sC (D k C t) (D k C c) := rfl

theorem tensorDer_mul (sC : Ω[C⁄k] →ₗ[C] C) (t c c' : C) :
    tensorDer k (B := B) sC t (c * c') = algebraMap C B c • tensorDer k (B := B) sC t c' +
      algebraMap C B c' • tensorDer k (B := B) sC t c := by
  simp only [tensorDer_apply, Derivation.leibniz, map_add, map_smul, tmul_add, smul_tmul',
    ← smul_tmul, Algebra.smul_def]
  rfl

/-- `⋀^n_C Ω_{C/k} → ⋀^n_B (B ⊗_C Ω_{C/k})`. -/
def extBase (n : ℕ) : ⋀[C]^n Ω[C⁄k] →ₗ[C] ⋀[B]^n (B ⊗[C] Ω[C⁄k]) :=
  ((exteriorPower.baseChangeEquiv C Ω[C⁄k] B n).toLinearMap.restrictScalars C) ∘ₗ
    (TensorProduct.mk C B (⋀[C]^n Ω[C⁄k]) 1)

omit [Algebra k B] [IsScalarTower k C B] in
theorem extBase_ιMulti (n : ℕ) (v : Fin n → Ω[C⁄k]) :
    extBase k (B := B) n (exteriorPower.ιMulti C n v) =
      exteriorPower.ιMulti B n (fun j => (1 : B) ⊗ₜ[C] v j) := by
  change exteriorPower.baseChangeEquiv C Ω[C⁄k] B n ((1 : B) ⊗ₜ[C] exteriorPower.ιMulti C n v) = _
  rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]

omit [Algebra k B] [IsScalarTower k C B] in
theorem extBase_injective (ρ₀ : B →ₗ[C] C) (hρ : ρ₀ 1 = 1) (n : ℕ) :
    Function.Injective (extBase k (C := C) (B := B) n) := by
  intro a b h
  have h1 : (1 : B) ⊗ₜ[C] a = (1 : B) ⊗ₜ[C] b :=
    (exteriorPower.baseChangeEquiv C Ω[C⁄k] B n).injective h
  have h2 := congrArg (fun z : B ⊗[C] ⋀[C]^n Ω[C⁄k] => TensorProduct.lid C (⋀[C]^n Ω[C⁄k]) (LinearMap.rTensor (⋀[C]^n Ω[C⁄k]) ρ₀ z)) h1
  simpa [hρ] using h2

variable (sC : Ω[C⁄k] →ₗ[C] C) (sB : Ω[B⁄k] →ₗ[B] B) (t : C) (x : B)
  (σ : Ω[B⁄k] →ₗ[B] B ⊗[C] Ω[C⁄k])
  (hσ : ∀ c, σ (D k B (algebraMap C B c)) = (1 : B) ⊗ₜ[C] projU sC (D k C t) (D k C c))
  (hσx : σ (D k B x) = 0)

include hσ in
theorem map_sigma_pull (n : ℕ) (ζ : ⋀[C]^n Ω[C⁄k]) :
    exteriorPower.map n σ (pull k n ζ) =
      extBase k n (exteriorPower.map n (projU sC (D k C t)) ζ) := by
  have h : ((exteriorPower.map n σ).restrictScalars C) ∘ₗ (pull k n) =
      (extBase k n) ∘ₗ (exteriorPower.map n (projU sC (D k C t))) := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span_of_span C n _
      (KaehlerDifferential.span_range_derivation k C)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ∀ j, ∃ c : C, D k C c = v j := fun j => hv ⟨j, rfl⟩
    choose c hc using hv'
    obtain rfl : (fun j => D k C (c j)) = v := funext hc
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, pull_ιMulti_D,
      exteriorPower.map_apply_ιMulti, extBase_ιMulti]
    congr 1
    funext j
    simp [hσ]
  exact LinearMap.congr_fun h ζ

include hσ hσx in
theorem rank_base (hsB : sB (D k B x) = 1) (ρ₀ : B →ₗ[C] C) (hρ : ρ₀ 1 = 1) (d : ℕ)
    (hrk : exteriorPower.map (d + 1) (projU sB (D k B x)) = 0) :
    exteriorPower.map (d + 1) (projU sC (D k C t)) = 0 := by
  refine LinearMap.ext fun η => ?_
  apply extBase_injective k (B := B) ρ₀ hρ
  rw [← map_sigma_pull k sC t σ hσ, eq_wedgeL_contr sB (D k B x) hsB d (pull k (d + 1) η)
    (by rw [hrk]; rfl), map_wedgeL, hσx, wedgeL_zero]
  simp

include hσ hσx in
theorem psi0_injective_of_sigma (hsC : sC (D k C t) = 1) (hsB : sB (D k B x) = 1)
    (ρ₀ : B →ₗ[C] C) (hρ : ρ₀ 1 = 1) (d : ℕ)
    (hrk : exteriorPower.map (d + 1) (projU sB (D k B x)) = 0) :
    Function.Injective (psi0 k sC x d) := by
  rw [injective_iff_map_eq_zero]
  intro η h
  rw [psi0_apply] at h
  have h1 := congrArg (contr sB d) h
  rw [contr_wedgeL sB _ hsB, map_zero] at h1
  have h2 := congrArg (exteriorPower.map d σ) h1
  have hcomp : σ ∘ₗ projU sB (D k B x) = σ := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, projU_apply, map_sub, map_smul, hσx, smul_zero, sub_zero]
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp, map_zero,
    map_sigma_pull k sC t σ hσ] at h2
  have h3 : exteriorPower.map d (projU sC (D k C t)) (contr sC d η) = 0 :=
    extBase_injective k (B := B) ρ₀ hρ d (by rw [h2, map_zero])
  have hrkC := rank_base k sC sB t x σ hσ hσx hsB ρ₀ hρ d hrk
  rw [eq_wedgeL_contr sC (D k C t) hsC d η (by rw [hrkC]; rfl),
    ← wedgeL_map_projU sC (D k C t) d, h3, map_zero]

/-- `psi0` is injective. -/
theorem psi0_injective (r : ℕ) (hsC : sC (D k C t) = 1) (hsB : sB (D k B x) = 1)
    (hx : algebraMap C B t = x ^ r)
    (hsurj : ∀ b : B, ∃ P : C[X], aeval x P = b)
    (hker : ∀ P : C[X], aeval x P = 0 → ∃ Q, P = (X ^ r - Polynomial.C t) * Q)
    (ρ₀ : B →ₗ[C] C) (hρ : ρ₀ 1 = 1) (d : ℕ)
    (hrk : exteriorPower.map (d + 1) (projU sB (D k B x)) = 0) :
    Function.Injective (psi0 k sC x d) := by
  obtain ⟨δ, hδc, hδx⟩ := exists_derivation_of_root (tensorDer k (B := B) sC t) x
    (tensorDer_mul k sC t) hx (by rw [tensorDer_apply, projU_self sC _ hsC, tmul_zero]) hker hsurj
  refine psi0_injective_of_sigma k sC sB t x δ.liftKaehlerDifferential (fun c => ?_) ?_ hsC hsB
    ρ₀ hρ d hrk
  · rw [Derivation.liftKaehlerDifferential_comp_D, hδc, tensorDer_apply]
  · rw [Derivation.liftKaehlerDifferential_comp_D, hδx]

end

end QHKernels.RationalOmega4

end
