module

/-
TopForms/StepRoot/StepRootSpan.lean — general lemmas on exterior powers for Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md, and the rank statement `rank_zero`:
if `B` is generated up to powers of `τ` by `τ` and the image of `A`, and `⋀^d Ω_{A/k} = 0`,
then `⋀^d` of the projection `Ω_{B/k} → Ω_{B/k}` along `dτ` is zero.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepRootContract
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

namespace QHKernels.RationalOmega4

open KaehlerDifferential TensorProduct

noncomputable section

section General

variable {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E]
  {N : Type*} [AddCommGroup N] [Module S N] {E' : Type*} [AddCommGroup E'] [Module S E']

/-- A linear map on `⋀^n E` vanishing on the wedges of vectors of a spanning set is zero. -/
theorem extPow_eq_zero_of_span {n : ℕ} (f : ⋀[S]^n E →ₗ[S] N) {s : Set E}
    (hs : Submodule.span S s = ⊤)
    (h : ∀ v : Fin n → E, Set.range v ⊆ s → f (exteriorPower.ιMulti S n v) = 0) : f = 0 := by
  refine LinearMap.ext_on (exteriorPower.ιMulti_span_of_span S n E hs) ?_
  rintro _ ⟨v, hv, rfl⟩
  simpa using h v hv

theorem map_wedgeL (g : E →ₗ[S] E') (u : E) (n : ℕ) (ω : ⋀[S]^n E) :
    exteriorPower.map (n + 1) g (wedgeL u n ω) = wedgeL (g u) n (exteriorPower.map n g ω) := by
  have h : (exteriorPower.map (n + 1) g) ∘ₗ (wedgeL u n) =
      (wedgeL (g u) n) ∘ₗ (exteriorPower.map n g) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, wedgeL_ιMulti,
      exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  exact LinearMap.congr_fun h ω

/-- A non-zero-divisor of `S` is a non-zero-divisor on the exterior powers of a projective
module. -/
theorem extPow_smul_eq_zero [Module.Projective S E] (c : S) (hc : ∀ x : S, c * x = 0 → x = 0)
    (n : ℕ) (y : ⋀[S]^n E) (h : c • y = 0) : y = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective S E)
  apply exteriorPower.map_injective (n := n) (Finsupp.linearCombination S id) hs
  rw [map_zero]
  have hz : c • exteriorPower.map n s y = 0 := by rw [← map_smul, h, map_zero]
  let b := Module.Free.chooseBasis S (⋀[S]^n (E →₀ S))
  apply b.repr.injective
  ext i
  rw [map_zero]
  refine hc _ ?_
  have := congrArg (fun w => b.repr w i) hz
  simpa using this

end General

/-! ### The rank statement -/

section Rank

variable (k : Type*) [CommRing k] (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- `B ⊗_A Ω_{A/k} → Ω_{B/k}`, `b ⊗ ω ↦ b · π(ω)` with `π` the projection along `u`. -/
def rkL (sB : Ω[B⁄k] →ₗ[B] B) (u : Ω[B⁄k]) : B ⊗[A] Ω[A⁄k] →ₗ[B] Ω[B⁄k] :=
  (((projU sB u).restrictScalars A) ∘ₗ (KaehlerDifferential.map k k A B)).liftBaseChange B

/-- `τ^N π(dx)` comes from `B ⊗_A Ω_{A/k}` for some `N`. -/
def RkP (sB : Ω[B⁄k] →ₗ[B] B) (τ x : B) : Prop :=
  ∃ N : ℕ, τ ^ N • projU sB (D k B τ) (D k B x) ∈ LinearMap.range (rkL k A sB (D k B τ))

variable {k A} (sB : Ω[B⁄k] →ₗ[B] B) (τ : B)

theorem projU_D_pow (hτ : sB (D k B τ) = 1) (m : ℕ) :
    projU sB (D k B τ) (D k B (τ ^ m)) = 0 := by
  rw [Derivation.leibniz_pow, map_nsmul, map_smul, projU_self sB _ hτ, smul_zero, smul_zero]

theorem rkP_of_mul (hτ : sB (D k B τ) = 1) (x : B) (m : ℕ) (a : A)
    (h : τ ^ m * x = algebraMap A B a) : RkP k A sB τ x := by
  refine ⟨m, 1 ⊗ₜ D k A a, ?_⟩
  have e := congrArg (fun z => projU sB (D k B τ) (D k B z)) h
  simp only [Derivation.leibniz, map_add, map_smul, projU_D_pow sB τ hτ, smul_zero,
    add_zero] at e
  rw [e, rkL, LinearMap.liftBaseChange_tmul, one_smul]
  simp [KaehlerDifferential.map_D]

theorem rkP_tau (hτ : sB (D k B τ) = 1) : RkP k A sB τ τ :=
  ⟨0, by rw [projU_self sB _ hτ, smul_zero]; exact zero_mem _⟩

theorem rkP_algebraMap (c : k) : RkP k A sB τ (algebraMap k B c) :=
  ⟨0, by rw [Derivation.map_algebraMap, map_zero, smul_zero]; exact zero_mem _⟩

theorem rkP_add {x y : B} (hx : RkP k A sB τ x) (hy : RkP k A sB τ y) :
    RkP k A sB τ (x + y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨N', hN'⟩ := hy
  refine ⟨N + N', ?_⟩
  have e : τ ^ (N + N') • projU sB (D k B τ) (D k B (x + y)) =
      τ ^ N' • (τ ^ N • projU sB (D k B τ) (D k B x)) +
        τ ^ N • (τ ^ N' • projU sB (D k B τ) (D k B y)) := by
    rw [map_add, map_add, smul_add, smul_smul, smul_smul, pow_add, mul_comm]
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hN) (Submodule.smul_mem _ _ hN')

theorem rkP_mul {x y : B} (hx : RkP k A sB τ x) (hy : RkP k A sB τ y) :
    RkP k A sB τ (x * y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨N', hN'⟩ := hy
  refine ⟨N + N', ?_⟩
  have e : τ ^ (N + N') • projU sB (D k B τ) (D k B (x * y)) =
      (x * τ ^ N) • (τ ^ N' • projU sB (D k B τ) (D k B y)) +
        (y * τ ^ N') • (τ ^ N • projU sB (D k B τ) (D k B x)) := by
    rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, pow_add]
    congr 1 <;> congr 1 <;> ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hN') (Submodule.smul_mem _ _ hN)

/-- The rank statement. -/
theorem rank_zero (hP : ∀ x : B, RkP k A sB τ x) (d : ℕ)
    [Subsingleton (⋀[A]^d Ω[A⁄k])]
    (htf : ∀ (N : ℕ) (y : ⋀[B]^d Ω[B⁄k]), τ ^ N • y = 0 → y = 0) :
    exteriorPower.map d (projU sB (D k B τ)) = 0 := by
  refine extPow_eq_zero_of_span _ (KaehlerDifferential.span_range_derivation k B) fun v hv => ?_
  have hv' : ∀ j, ∃ x : B, D k B x = v j := fun j => hv ⟨j, rfl⟩
  choose x hx using hv'
  choose N hN using hP
  choose w hw using fun j => hN (x j)
  have hsub : Subsingleton (⋀[B]^d (B ⊗[A] Ω[A⁄k])) :=
    (exteriorPower.baseChangeEquiv A Ω[A⁄k] B d).symm.injective.subsingleton
  rw [exteriorPower.map_apply_ιMulti]
  apply htf (∑ j, N (x j))
  have e : τ ^ (∑ j, N (x j)) • exteriorPower.ιMulti B d (fun j => projU sB (D k B τ) (v j)) =
      exteriorPower.map d (rkL k A sB (D k B τ)) (exteriorPower.ιMulti B d w) := by
    rw [exteriorPower.map_apply_ιMulti, ← Finset.prod_pow_eq_pow_sum]
    refine ((exteriorPower.ιMulti B d).toMultilinearMap.map_smul_univ
      (fun j => τ ^ N (x j)) (fun j => projU sB (D k B τ) (v j))).symm.trans ?_
    change exteriorPower.ιMulti B d _ = exteriorPower.ιMulti B d _
    congr 1
    funext j
    rw [Function.comp_apply, hw, hx]
  change τ ^ (∑ j, N (x j)) • exteriorPower.ιMulti B d (fun j => projU sB (D k B τ) (v j)) = 0
  rw [e, Subsingleton.elim (exteriorPower.ιMulti B d w) 0, map_zero]

end Rank

end

end QHKernels.RationalOmega4

end
