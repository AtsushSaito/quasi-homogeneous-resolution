module

/-
Foundations/CechRees/GeneralFlat.lean — flat base change of exactness for the ambient alternating Čech
complex (`Spec.AmbCechFlatBaseChange`, Spec/CechGeneral.lean; T1-c).

STATUS: drafted by an AI assistant; compiles locally (draft).

Outline.  `C` = the `R`-module of `P`-cochains of position `p` on `U` with values in `SP`,
`d₂ : C → (subsets of U → KP)` the differential.  A `B`-cochain with values in `SB` is the image
of an element `t` of `B ⊗ C`; if it is a cocycle then `(B ⊗ d₂) t = 0` (the comparison map
`B ⊗ (subsets of U → KP) → (subsets of U → KB)` is injective, a finite product of copies of the
injective map `B ⊗ KP → KB`); by flatness `t` comes from `B ⊗ ker d₂`, and the elements of
`ker d₂` are coboundaries by hypothesis.
-/
public import QHKernels.Spec.CechGeneral
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

namespace QHKernels.CechRees

open TensorProduct QHKernels.Spec

universe u v w

section FlatBC

variable {J : Type} [LinearOrder J]

/-- The differential `ambCechD`, restricted to the subsets of `U`, as a linear map. -/
def flatBCD (S : Type*) [CommRing S] (M : Type*) [AddCommGroup M] [Module S M] (U : Finset J) :
    (Finset J → M) →ₗ[S] (↥U.powerset → M) where
  toFun c τ := ambCechD c τ.1
  map_add' c c' := by
    funext τ
    simp [ambCechD, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    funext τ
    simp only [ambCechD, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem flatBCD_apply (S : Type*) [CommRing S] (M : Type*) [AddCommGroup M] [Module S M]
    (U : Finset J) (c : Finset J → M) (τ : ↥U.powerset) :
    flatBCD S M U c τ = ambCechD c τ.1 := rfl

/-- The cochains of position `p` on `U` with values in the submodules `SP σ`. -/
def flatBCCochains (R : Type*) [CommRing R] {KP : Type*} [AddCommGroup KP] [Module R KP]
    (SP : Finset J → Submodule R KP) (U : Finset J) (p : ℕ) : Submodule R (Finset J → KP) where
  carrier := {γ | (∀ σ, γ σ ∈ SP σ) ∧ ∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → γ σ = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun σ => (SP σ).add_mem (ha σ) (hb σ), fun σ h => by simp [ha' σ h, hb' σ h]⟩
  zero_mem' := ⟨fun σ => (SP σ).zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    exact ⟨fun σ => (SP σ).smul_mem r (ha σ), fun σ h => by simp [ha' σ h]⟩

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {KP : Type v} [AddCommGroup KP] [Module R KP]
  {KB : Type w} [AddCommGroup KB] [Module B KB] [Module R KB] [IsScalarTower R B KB]
  (Φ : KP →ₗ[R] KB)

omit [Algebra R B] [IsScalarTower R B KB] in
/-- `ambCechD` commutes with `x ↦ b • Φ x`. -/
theorem flatBC_ambCechD_smul (b : B) (γ : Finset J → KP) (τ : Finset J) :
    ambCechD (fun σ => b • Φ (γ σ)) τ = b • Φ (ambCechD γ τ) := by
  simp only [ambCechD, map_sum, map_zsmul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The comparison map `B ⊗ (I → KP) → (I → KB)`, `b ⊗ γ ↦ (i ↦ b • Φ (γ i))`. -/
noncomputable def flatBCMu (B : Type u) [CommRing B] [Algebra R B] [Module B KB]
    [IsScalarTower R B KB] (Φ : KP →ₗ[R] KB) (I : Type) :
    B ⊗[R] (I → KP) →ₗ[B] (I → KB) :=
  (Φ.compLeft I).liftBaseChange B

theorem flatBCMu_tmul (I : Type) (b : B) (γ : I → KP) (i : I) :
    flatBCMu B Φ I (b ⊗ₜ γ) i = b • Φ (γ i) := rfl

theorem flatBCMu_injective (I : Type) [Fintype I] [DecidableEq I]
    (hinj : Function.Injective (Φ.liftBaseChange B)) :
    Function.Injective (flatBCMu B Φ I) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have key : ∀ (y : B ⊗[R] (I → KP)) (i : I), Φ.liftBaseChange B
      (TensorProduct.piRight R B B (fun _ : I => KP) y i) = flatBCMu B Φ I y i := by
    intro y i
    induction y using TensorProduct.inductionOn with
    | tmul b e => rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]; rfl
    | add y y' hy hy' => simp only [map_add, Pi.add_apply, hy, hy']
  apply (TensorProduct.piRight R B B (fun _ : I => KP)).injective
  rw [map_zero]
  funext i
  apply hinj
  rw [key, hx]
  exact (map_zero (Φ.liftBaseChange B)).symm

variable (SP : Finset J → Submodule R KP) (U : Finset J) (p : ℕ)

/-- The differential on the cochains of position `p`. -/
def flatBCd₂ : flatBCCochains R SP U p →ₗ[R] (↥U.powerset → KP) :=
  (flatBCD R KP U).comp (flatBCCochains R SP U p).subtype

/-- `B ⊗ C → (Finset J → KB)`. -/
noncomputable def flatBCG : B ⊗[R] flatBCCochains R SP U p →ₗ[B] (Finset J → KB) :=
  (flatBCMu B Φ (Finset J)).comp ((flatBCCochains R SP U p).subtype.baseChange B)

omit [LinearOrder J] in
theorem flatBCG_tmul (b : B) (γ : flatBCCochains R SP U p) (σ : Finset J) :
    flatBCG (B := B) Φ SP U p (b ⊗ₜ γ) σ = b • Φ (γ.1 σ) := rfl

theorem flatBC_comm (t : B ⊗[R] flatBCCochains R SP U p) :
    flatBCMu B Φ ↥U.powerset ((flatBCd₂ SP U p).lTensor B t)
      = flatBCD B KB U (flatBCG (B := B) Φ SP U p t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b γ =>
    funext τ
    rw [LinearMap.lTensor_tmul, flatBCMu_tmul, flatBCD_apply]
    exact (flatBC_ambCechD_smul Φ b γ.1 τ.1).symm
  | add y y' hy hy' => simp only [map_add, hy, hy']

theorem flatBC_single_mem (SB : Finset J → Submodule B KB)
    (hSB : ∀ σ, SB σ = Submodule.span B (Φ '' (SP σ : Set KP)))
    (σ : Finset J) (hσ : σ ⊆ U) (hcard : σ.card = p) (z : KB) (hz : z ∈ SB σ) :
    Pi.single σ z ∈ LinearMap.range (flatBCG (B := B) Φ SP U p) := by
  classical
  rw [hSB σ] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨1 ⊗ₜ ⟨Pi.single σ x, ?_, ?_⟩, ?_⟩
    · intro ρ
      by_cases h : ρ = σ
      · subst h
        simpa using hx
      · simp [Pi.single_eq_of_ne h]
    · intro ρ hρ
      have h : ρ ≠ σ := by
        rintro rfl
        exact hρ ⟨hσ, hcard⟩
      simp [Pi.single_eq_of_ne h]
    · funext ρ
      rw [flatBCG_tmul]
      by_cases h : ρ = σ
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Pi.single_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [Pi.single_smul]
    exact Submodule.smul_mem _ a hx

theorem flatBC_coboundary (SB : Finset J → Submodule B KB)
    (hSB : ∀ σ, SB σ = Submodule.span B (Φ '' (SP σ : Set KP)))
    (hP : AmbCechExactOn U (fun σ => (SP σ).toAddSubgroup) p)
    (s : B ⊗[R] (LinearMap.ker (flatBCd₂ SP U p))) :
    ∃ b : Finset J → KB, (∀ σ, b σ ∈ SB σ) ∧
      (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
      ∀ τ, τ ⊆ U → ambCechD b τ =
        flatBCG (B := B) Φ SP U p ((LinearMap.ker (flatBCd₂ SP U p)).subtype.lTensor B s) τ := by
  induction s using TensorProduct.inductionOn with
  | tmul b₀ z =>
    obtain ⟨ε, hε, hεs, hεd⟩ := hP z.1.1 z.1.2.1 z.1.2.2 (fun τ hτ =>
      congrFun (LinearMap.mem_ker.mp z.2) ⟨τ, Finset.mem_powerset.mpr hτ⟩)
    refine ⟨fun σ => b₀ • Φ (ε σ), fun σ => ?_, fun σ h => ?_, fun τ hτ => ?_⟩
    · rw [hSB σ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hε σ, rfl⟩)
    · simp [hεs σ h]
    · rw [flatBC_ambCechD_smul, hεd τ hτ, LinearMap.lTensor_tmul, flatBCG_tmul]
      rfl
  | add y y' hy hy' =>
    obtain ⟨b, hb1, hb2, hb3⟩ := hy
    obtain ⟨b', hb1', hb2', hb3'⟩ := hy'
    refine ⟨b + b', fun σ => add_mem (hb1 σ) (hb1' σ),
      fun σ h => by simp [hb2 σ h, hb2' σ h], fun τ hτ => ?_⟩
    have hadd : ambCechD (b + b') τ = ambCechD b τ + ambCechD b' τ :=
      congrFun ((flatBCD B KB U).map_add b b') ⟨τ, Finset.mem_powerset.mpr hτ⟩
    rw [map_add, map_add, Pi.add_apply, ← hb3 τ hτ, ← hb3' τ hτ]
    exact hadd

theorem flatBC_exact [Module.Flat R B] :
    Function.Exact ((LinearMap.ker (flatBCd₂ SP U p)).subtype.lTensor B)
      ((flatBCd₂ SP U p).lTensor B) := by
  have h : Function.Exact (LinearMap.ker (flatBCd₂ SP U p)).subtype (flatBCd₂ SP U p) :=
    LinearMap.exact_subtype_ker_map (flatBCd₂ SP U p)
  exact Module.Flat.lTensor_exact B (N := ↥(LinearMap.ker (flatBCd₂ SP U p)))
    (N' := ↥(flatBCCochains R SP U p)) (N'' := ↥U.powerset → KP) h

end FlatBC

/-- Flat base change of exactness for the ambient Čech complex. -/
theorem ambCechFlatBaseChange : Spec.AmbCechFlatBaseChange.{u, v, w} := by
  intro R _ B _ _ _ KP _ _ KB _ _ _ _ Φ J _ SP SB hinj hSB U p hP c hc hsupp hcoc
  classical
  have hcG : c ∈ LinearMap.range (flatBCG (B := B) Φ SP U p) := by
    have hsum : c = ∑ σ ∈ U.powerset.filter (fun σ => σ.card = p), Pi.single σ (c σ) := by
      funext ρ
      rw [Finset.sum_apply]
      simp only [Pi.single_apply, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact hsupp ρ (by simpa using h)
    rw [hsum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hσ
    exact flatBC_single_mem Φ SP U p SB hSB σ hσ.1 hσ.2 _ (hc σ)
  obtain ⟨t, ht⟩ := hcG
  have hz : (flatBCd₂ SP U p).lTensor B t = 0 := by
    apply flatBCMu_injective Φ ↥U.powerset hinj
    rw [flatBC_comm, map_zero, ht]
    funext τ
    exact hcoc τ.1 (Finset.mem_powerset.mp τ.2)
  have hex := flatBC_exact (B := B) SP U p
  obtain ⟨s, hs⟩ := (hex t).mp hz
  obtain ⟨b, hb1, hb2, hb3⟩ := flatBC_coboundary Φ SP U p SB hSB hP s
  exact ⟨b, hb1, hb2, fun τ hτ => by rw [hb3 τ hτ, hs, ht]⟩

end QHKernels.CechRees

end
