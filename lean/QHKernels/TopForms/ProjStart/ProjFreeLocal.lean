module

/-
TopForms/ProjStart/ProjFreeLocal.lean — consequences of `Spec.GradedUnitsTopForm` (used as a
hypothesis) for a graded algebra `R` with homogeneous units `u_i` in the degrees of a basis,
`C = R_0`, in terms of the maps `wedgeTop` of ProjFreeWedge.lean:
`η ↦ η ∧ dlog u_1 ∧ … ∧ dlog u_n` is injective; `⋀^{D+1} Ω_{C/k} = 0` if
`⋀^{D+n+1} Ω_{R/k} = 0`; its image is the degree-`0` part; and for `a_i ∈ R_{b i}` and any `c_i`:
`η ∧ c_1 da_1 ∧ … ∧ c_n da_n = (∏ a_i c_i) · η ∧ dlog u_1 ∧ … ∧ dlog u_n`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjFreeWedge

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v

/-- The inverse of a homogeneous unit of degree `m` is homogeneous of degree `-m`. -/
theorem inv_mem_graded {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒢 : ι → Submodule k R) [GradedAlgebra 𝒢]
    {m : ι} (u : Rˣ) (hu : (u : R) ∈ 𝒢 m) : ((u⁻¹ : Rˣ) : R) ∈ 𝒢 (-m) := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒢 ((u⁻¹ : Rˣ) : R)]
  refine sum_mem fun j _ => ?_
  by_cases hj : j = -m
  · rw [hj]; exact SetLike.coe_mem _
  · have h1 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒢 (b := ((u⁻¹ : Rˣ) : R)) (j := j) hu
    rw [Units.mul_inv, DirectSum.decompose_of_mem_ne 𝒢 (SetLike.GradedOne.one_mem (A := 𝒢))
      (fun h : 0 = m + j => hj (by rw [eq_neg_iff_add_eq_zero, add_comm, ← h]))] at h1
    have h2 : ((DirectSum.decompose 𝒢 ((u⁻¹ : Rˣ) : R) j : 𝒢 j) : R) = 0 :=
      u.isUnit.mul_right_eq_zero.mp h1.symm
    rw [h2]; exact zero_mem _

section

variable (hA : Spec.GradedUnitsTopForm.{u, v})
  (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒢 : ι → Submodule k R) [GradedAlgebra 𝒢]
  (n : ℕ) (b : Module.Basis (Fin n) ℤ ι) (u : Fin n → Rˣ) (hu : ∀ i, (u i : R) ∈ 𝒢 (b i))

include hA hu

/-- The map of `GradedUnitsTopForm` is `wedgeTop` of the forms `dlog u_i`: injectivity and
image. -/
theorem units_wedgeTop (D : ℕ) :
    Function.Injective (wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
      (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R))) ∧
    ((∀ y : ⋀[R]^(D + n + 1) Ω[R⁄k], y = 0) →
      ∀ y : ⋀[R]^(D + n) Ω[R⁄k], y ∈ kaehlerTopPiece k 𝒢 (D + n) 0 ↔
        ∃ η, wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
          (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R)) η = y) := by
  obtain ⟨Θ, hΘ, hinj, him⟩ := hA k R ι 𝒢 n b u hu D
  have hE : ∀ η, Θ η = wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
      (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R)) η := by
    intro η
    refine addMonoidHom_ext_gen k D Θ (wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
      (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R))).toAddMonoidHom
      (fun γ cc => ?_) η
    rw [hΘ]
    exact (wedgeTop_gen k (SetLike.GradeZero.subalgebra 𝒢) R D n _ γ cc).symm
  refine ⟨fun η η' h => hinj (by rw [hE, hE]; exact h), fun hv y => ?_⟩
  rw [him hv y]
  exact ⟨fun ⟨η, h⟩ => ⟨η, by rw [← hE]; exact h⟩, fun ⟨η, h⟩ => ⟨η, by rw [hE]; exact h⟩⟩

/-- `⋀^{D+1} Ω_{C/k} = 0` if `⋀^{D+n+1} Ω_{R/k} = 0`. -/
theorem units_vanish (D : ℕ) (hv : ∀ y : ⋀[R]^(D + n + 1) Ω[R⁄k], y = 0)
    (y : ⋀[SetLike.GradeZero.subalgebra 𝒢]^(D + 1) Ω[SetLike.GradeZero.subalgebra 𝒢⁄k]) :
    y = 0 := by
  refine (units_wedgeTop hA k R ι 𝒢 n b u hu (D + 1)).1 ?_
  rw [map_zero]
  apply Subtype.ext
  have e : ⋀[R]^(D + 1 + n) Ω[R⁄k] = ⋀[R]^(D + n + 1) Ω[R⁄k] := by rw [add_right_comm]
  have h0 := congrArg Subtype.val (hv ⟨_, e.le (wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R
      (D + 1) n (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R)) y).2⟩)
  exact h0

/-- For `a_i ∈ R_{b i}` and any `c_i`:
`η ∧ c_1 da_1 ∧ … ∧ c_n da_n = (∏ a_i c_i) · η ∧ dlog u_1 ∧ … ∧ dlog u_n`. -/
theorem units_wedgeTop_datum (D : ℕ) (hv : ∀ y : ⋀[R]^(D + n + 1) Ω[R⁄k], y = 0)
    (a c : Fin n → R) (ha : ∀ i, a i ∈ 𝒢 (b i))
    (η : ⋀[SetLike.GradeZero.subalgebra 𝒢]^D Ω[SetLike.GradeZero.subalgebra 𝒢⁄k]) :
    wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
        (fun i => c i • KaehlerDifferential.D k R (a i)) η =
      (∏ i, a i * c i) • wedgeTop k (SetLike.GradeZero.subalgebra 𝒢) R D n
        (fun i => (((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R)) η := by
  have hinv : ∀ i, (((u i)⁻¹ : Rˣ) : R) ∈ 𝒢 (-(b i)) := fun i => inv_mem_graded 𝒢 (u i) (hu i)
  have hα : ∀ i, a i * (((u i)⁻¹ : Rˣ) : R) ∈ 𝒢 0 := fun i => by
    have := SetLike.mul_mem_graded (ha i) (hinv i)
    rwa [add_neg_cancel] at this
  let α : Fin n → SetLike.GradeZero.subalgebra 𝒢 := fun i => ⟨_, hα i⟩
  have hθ : (fun i => c i • KaehlerDifferential.D k R (a i)) =
      fun i => (c i * (u i : R)) • KaehlerDifferential.map k k (SetLike.GradeZero.subalgebra 𝒢) R
          (KaehlerDifferential.D k (SetLike.GradeZero.subalgebra 𝒢) (α i)) +
        (a i * c i) • ((((u i)⁻¹ : Rˣ) : R) • KaehlerDifferential.D k R (u i : R)) := by
    funext i
    have hai : a i = (a i * (((u i)⁻¹ : Rˣ) : R)) * (u i : R) := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [KaehlerDifferential.map_D]
    change _ = (c i * (u i : R)) • KaehlerDifferential.D k R (a i * (((u i)⁻¹ : Rˣ) : R)) + _
    conv_lhs => rw [hai, Derivation.leibniz]
    rw [smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    congr 2
    ring
  rw [hθ]
  exact wedgeTop_local k (SetLike.GradeZero.subalgebra 𝒢) R D n
    (units_vanish hA k R ι 𝒢 n b u hu D hv) _ _ _ _ η

end

end QHKernels.RationalOmega3

end
