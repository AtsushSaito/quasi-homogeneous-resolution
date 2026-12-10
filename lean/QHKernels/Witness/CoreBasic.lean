module

/-
Witness/CoreBasic.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec.lean, Spec/Rees.lean, Spec/SemiQH.lean and Spec/StackyFan.lean that carry
hypotheses.  Each theorem gives one choice of all the binders of the proposition.

Instances used.
* `K3`: `K = A = ℚ`, `s = 1`, `t = 1`.
* `Rees1`–`Rees3`: `R = ℚ[x, y]` with the standard grading by total degree.
* `SemiQH2`–`SemiQH5`: `f = x² + y³ + x y²`, weights `(3, 2)`, `d = 6` (a semi-quasi-homogeneous
  cusp), `F = u₀² + u₁³ + s u₀ u₁²`.
* `StackyFan*`: the fan in `ℤ²` with the single cone spanned by `(1, 0)` and `(1, 2)` (the toric
  `A₁` cone, multiplicity 2); the modification is the star subdivision at that cone.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec
public import QHKernels.Spec.Rees
public import QHKernels.Spec.SemiQH
public import QHKernels.Spec.StackyFan
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-! ### Spec.lean -/

theorem k3 : Nonempty (Σ' (K : Type) (_ : Field K) (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (s : K) (t : Aˣ) (_ : s ≠ 0)
    (_ : ((t⁻¹ : Aˣ) : A) * algebraMap K A s = algebraMap K A s), True) :=
  ⟨⟨ℚ, inferInstance, ℚ, inferInstance, inferInstance, 1, 1, one_ne_zero, by simp, trivial⟩⟩

/-! ### Spec/Rees.lean -/

theorem rees1 : Nonempty (Σ' (R : Type) (σ : Type) (_ : CommRing R) (_ : SetLike σ R)
    (_ : AddSubmonoidClass σ R) (𝒜 : ℕ → σ) (_ : GradedRing 𝒜) (_ : ℤ), True) :=
  ⟨⟨MvPolynomial (Fin 2) ℚ, Submodule ℚ (MvPolynomial (Fin 2) ℚ), inferInstance, inferInstance,
    inferInstance, MvPolynomial.homogeneousSubmodule (Fin 2) ℚ, MvPolynomial.gradedAlgebra, 1,
    trivial⟩⟩

theorem rees2 : Nonempty (Σ' (R : Type) (σ : Type) (_ : CommRing R) (_ : SetLike σ R)
    (_ : AddSubmonoidClass σ R) (𝒜 : ℕ → σ) (_ : GradedRing 𝒜), True) :=
  ⟨⟨MvPolynomial (Fin 2) ℚ, Submodule ℚ (MvPolynomial (Fin 2) ℚ), inferInstance, inferInstance,
    inferInstance, MvPolynomial.homogeneousSubmodule (Fin 2) ℚ, MvPolynomial.gradedAlgebra,
    trivial⟩⟩

theorem rees3 : Nonempty (Σ' (R : Type) (σ : Type) (_ : CommRing R) (_ : SetLike σ R)
    (_ : AddSubmonoidClass σ R) (𝒜 : ℕ → σ) (_ : GradedRing 𝒜), True) :=
  rees2

/-! ### Spec/SemiQH.lean -/

/-- The weights `(3, 2)`. -/
def cuspWeight : Fin 2 → ℕ := ![3, 2]

/-- `f = x² + y³ + x y²`: the cusp plus a term of weighted degree `7 > 6`. -/
noncomputable def cuspF : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

/-- `F = u₀² + u₁³ + s u₀ u₁²`. -/
noncomputable def cuspG : MvPolynomial (Option (Fin 2)) ℚ :=
  MvPolynomial.X (some 0) ^ 2 + MvPolynomial.X (some 1) ^ 3 +
    MvPolynomial.X none * MvPolynomial.X (some 0) * MvPolynomial.X (some 1) ^ 2

theorem weightedSubst_cuspF :
    weightedSubst cuspWeight cuspF = MvPolynomial.X none ^ 6 * cuspG := by
  simp only [weightedSubst, cuspF, cuspG, cuspWeight, map_add, map_mul, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem semiQH2 : Nonempty (Σ' (K : Type) (σ : Type) (_ : CommRing K) (w : σ → ℕ) (d : ℕ)
    (f : MvPolynomial σ K) (F : MvPolynomial (Option σ) K)
    (_ : weightedSubst w f = MvPolynomial.X none ^ d * F), True) :=
  ⟨⟨ℚ, Fin 2, inferInstance, cuspWeight, 6, cuspF, cuspG, weightedSubst_cuspF, trivial⟩⟩

theorem semiQH3 : Nonempty (Σ' (K : Type) (σ : Type) (_ : CommRing K) (w : σ → ℕ) (d : ℕ)
    (f : MvPolynomial σ K) (F : MvPolynomial (Option σ) K)
    (_ : weightedSubst w f = MvPolynomial.X none ^ d * F) (_ : σ), True) :=
  ⟨⟨ℚ, Fin 2, inferInstance, cuspWeight, 6, cuspF, cuspG, weightedSubst_cuspF, 0, trivial⟩⟩

theorem semiQH4 : Nonempty (Σ' (K : Type) (σ : Type) (_ : CommRing K) (d : ℕ)
    (F : MvPolynomial (Option σ) K) (G : MvPolynomial (Option σ) K)
    (_ : MvPolynomial.X none ^ d * F = MvPolynomial.X none ^ d * G), True) :=
  ⟨⟨ℚ, Fin 2, inferInstance, 6, cuspG, cuspG, rfl, trivial⟩⟩

theorem semiQH5 : Nonempty (Σ' (K : Type) (σ : Type) (_ : CommRing K) (A : Type) (_ : CommRing A)
    (_ : Algebra K A) (w : σ → ℕ) (d : ℕ)
    (f : MvPolynomial σ K) (F : MvPolynomial (Option σ) K)
    (_ : weightedSubst w f = MvPolynomial.X none ^ d * F) (_ : σ → A), True) :=
  ⟨⟨ℚ, Fin 2, inferInstance, ℚ, inferInstance, inferInstance, cuspWeight, 6, cuspF, cuspG,
    weightedSubst_cuspF, ![1, 1], trivial⟩⟩

/-! ### Spec/StackyFan.lean -/

/-- The vector `(1, 0)`. -/
def a1RayA : Lat 2 := ![1, 0]

/-- The vector `(1, 2)`. -/
def a1RayB : Lat 2 := ![1, 2]

/-- The cone spanned by `(1, 0)` and `(1, 2)`: the toric `A₁` cone. -/
def a1FanCone : Finset (Lat 2) := {a1RayA, a1RayB}

/-- The fan with the single generating cone `a1FanCone`. -/
def a1Fan : StackyFan 2 := ⟨{a1FanCone}⟩

theorem a1Fan_isStackyFan : a1Fan.IsStackyFan := by
  refine ⟨fun c hc => ?_, fun c₁ h₁ c₂ h₂ => ?_⟩
  · obtain rfl : c = a1FanCone := by simpa [a1Fan] using hc
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hA : a1RayA ∈ a1FanCone := by simp [a1FanCone]
    have hB : a1RayB ∈ a1FanCone := by simp [a1FanCone]
    have hAB : (⟨a1RayA, hA⟩ : {ρ // ρ ∈ a1FanCone}) ≠ ⟨a1RayB, hB⟩ := by
      intro h
      have := congrFun (Subtype.ext_iff.1 h) 1
      simp [a1RayA, a1RayB] at this
    have huniv : (Finset.univ : Finset {ρ // ρ ∈ a1FanCone}) = {⟨a1RayA, hA⟩, ⟨a1RayB, hB⟩} := by
      ext ⟨x, hx⟩
      have hx' : x = a1RayA ∨ x = a1RayB := by simpa [a1FanCone] using hx
      rcases hx' with rfl | rfl <;> simp
    rw [huniv, Finset.sum_pair hAB] at hg
    obtain ⟨x, hx⟩ : ∃ x, g ⟨a1RayA, hA⟩ = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, g ⟨a1RayB, hB⟩ = y := ⟨_, rfl⟩
    rw [hx, hy] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [toQ, a1RayA, a1RayB] at h0 h1
    have hb : g ⟨a1RayB, hB⟩ = 0 := by rw [hy]; exact h1
    have ha : g ⟨a1RayA, hA⟩ = 0 := by rw [hx]; rw [h1, add_zero] at h0; exact h0
    rintro ⟨x, hx⟩
    have hx' : x = a1RayA ∨ x = a1RayB := by simpa [a1FanCone] using hx
    rcases hx' with rfl | rfl
    · exact ha
    · exact hb
  · obtain rfl : c₁ = a1FanCone := by simpa [a1Fan] using h₁
    obtain rfl : c₂ = a1FanCone := by simpa [a1Fan] using h₂
    rw [Finset.inter_self, Set.inter_self]

theorem a1Fan_step : a1Fan.Step (a1Fan.star a1FanCone) :=
  Or.inl ⟨a1FanCone, ⟨a1RayA, by simp [a1FanCone]⟩,
    ⟨a1FanCone, by simp [a1Fan], subset_rfl⟩, rfl⟩

theorem stackyFan1 : Nonempty (Σ' (n : ℕ) (_ : Finset (Lat n)) (_ : Lat n) (d : ℕ) (_ : 0 < d),
    True) :=
  ⟨⟨2, a1FanCone, a1RayA, 2, two_pos, trivial⟩⟩

theorem stackyFan4 : Nonempty (Σ' (n : ℕ) (F : StackyFan n) (F' : StackyFan n)
    (_ : F.IsStackyFan) (_ : F.Step F'), True) :=
  ⟨⟨2, a1Fan, a1Fan.star a1FanCone, a1Fan_isStackyFan, a1Fan_step, trivial⟩⟩

theorem stackyFanAlgB : Nonempty (Σ' (n : ℕ) (F : StackyFan n) (_ : F.IsStackyFan), True) :=
  ⟨⟨2, a1Fan, a1Fan_isStackyFan, trivial⟩⟩

theorem stackyFanAlgA : Nonempty (Σ' (n : ℕ) (F : StackyFan n) (D : Finset (Lat n))
    (_ : F.IsStackyFan) (_ : D ⊆ F.rays), True) :=
  ⟨⟨2, a1Fan, {a1RayA}, a1Fan_isStackyFan, by simp [StackyFan.rays, a1Fan, a1FanCone],
    trivial⟩⟩

end QHKernels.Witness

end
