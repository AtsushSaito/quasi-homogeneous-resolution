module

/-
Examples/Basic/A1Singular.lean — proofs for task T059, part 5: `Spec k[x, y, z] / (x y − z²)` is not
smooth over `k`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Argument (infinitesimal lifting).  `P = k[X 0, X 1, X 2]`, `f = X 0 * X 1 − X 2 ^ 2`,
`m = ker (constant coefficient)`, `J = (f) · m`, `B = P ⧸ J`.  The kernel of `B → R = P ⧸ (f)` has
square zero (`f ∈ m`).  If `R` were formally smooth over `k` there would be a section
`s : R → B`; then `s(x_l)` is the class of `X l + c_l f`, and
`0 = s(x y − z²)` is the class of
`(X 0 + c₀ f)(X 1 + c₁ f) − (X 2 + c₂ f)² = f · (1 + h)` with `h ∈ m`, so `f (1 + h) = f m'` with
`m' ∈ m`, hence `1 + h = m'` and `1 = 0` on constant coefficients.
-/
public import QHKernels.Spec.Examples
public import QHKernels.Examples.Basic.A1Domain
public import QHKernels.Examples.Basic.A1Charts
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u

variable (k : Type u) [Field k]

/-- The ideal of polynomials without constant term. -/
noncomputable def a1Max : Ideal (MvPolynomial (Fin 3) k) :=
  RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) k →+* k)

theorem a1Eq_mem_a1Max : a1Eq k ∈ a1Max k := by
  change MvPolynomial.constantCoeff (a1Eq k) = 0
  simp [a1Eq]

/-- `J = (f) · m`. -/
noncomputable def a1Thick : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {a1Eq k} * a1Max k

theorem a1Thick_le : a1Thick k ≤ Ideal.span {a1Eq k} := Ideal.mul_le_left

/-- `P ⧸ (f) m → P ⧸ (f)`. -/
noncomputable def a1ThickHom :
    (MvPolynomial (Fin 3) k ⧸ a1Thick k) →ₐ[k] A1Cone k :=
  Ideal.Quotient.factorₐ k (a1Thick_le k)

theorem a1ThickHom_mk (p : MvPolynomial (Fin 3) k) :
    a1ThickHom k (Ideal.Quotient.mk (a1Thick k) p) = Ideal.Quotient.mk (Ideal.span {a1Eq k}) p :=
  rfl

theorem a1ThickHom_surjective : Function.Surjective (a1ThickHom k) :=
  Ideal.Quotient.factor_surjective (a1Thick_le k)

theorem a1ThickHom_ker_nilpotent :
    IsNilpotent (RingHom.ker (a1ThickHom k : (MvPolynomial (Fin 3) k ⧸ a1Thick k) →+* A1Cone k)) := by
  refine ⟨2, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  have h1 : RingHom.ker (a1ThickHom k : (MvPolynomial (Fin 3) k ⧸ a1Thick k) →+* A1Cone k) ≤
      (Ideal.span {a1Eq k}).map (Ideal.Quotient.mk (a1Thick k)) := by
    intro b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hq : Ideal.Quotient.mk (Ideal.span {a1Eq k}) q = 0 := hb
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  refine (Ideal.pow_right_mono h1 2).trans ?_
  rw [← Ideal.map_pow, pow_two]
  refine le_of_eq (Ideal.map_mk_eq_bot_of_le (Ideal.mul_mono_right ?_))
  exact (Ideal.span_singleton_le_iff_mem _).mpr (a1Eq_mem_a1Max k)

theorem not_formallySmooth_a1Cone : ¬ Algebra.FormallySmooth k (A1Cone k) := by
  intro hfs
  let s : A1Cone k →ₐ[k] (MvPolynomial (Fin 3) k ⧸ a1Thick k) :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (A1Cone k)) (a1ThickHom k)
      (a1ThickHom_surjective k) (a1ThickHom_ker_nilpotent k)
  have hs : ∀ r, a1ThickHom k (s r) = r := fun r =>
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ r
  have hgen : ∀ l : Fin 3, ∃ c : MvPolynomial (Fin 3) k,
      s (a1Gen k l) = Ideal.Quotient.mk (a1Thick k) (MvPolynomial.X l + c * a1Eq k) := by
    intro l
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (s (a1Gen k l))
    have h := hs (a1Gen k l)
    rw [← hq, a1ThickHom_mk] at h
    have h' : q - MvPolynomial.X l ∈ Ideal.span {a1Eq k} := Ideal.Quotient.eq.mp h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h'
    refine ⟨c, ?_⟩
    rw [← hq, hc]
    congr 1
    ring
  obtain ⟨c₀, h₀⟩ := hgen 0
  obtain ⟨c₁, h₁⟩ := hgen 1
  obtain ⟨c₂, h₂⟩ := hgen 2
  have hrel : s (a1Gen k 0) * s (a1Gen k 1) - s (a1Gen k 2) ^ 2 = 0 := by
    rw [← map_mul, ← map_pow, ← map_sub, a1Gen_mul k, sub_self, map_zero]
  rw [h₀, h₁, h₂, ← map_mul, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hrel
  have hfac : (MvPolynomial.X 0 + c₀ * a1Eq k) * (MvPolynomial.X 1 + c₁ * a1Eq k) -
      (MvPolynomial.X 2 + c₂ * a1Eq k) ^ 2 =
      a1Eq k * (1 + (c₀ * MvPolynomial.X 1 + c₁ * MvPolynomial.X 0 + c₀ * c₁ * a1Eq k -
        2 * c₂ * MvPolynomial.X 2 - c₂ ^ 2 * a1Eq k)) := by
    rw [a1Eq]
    ring
  rw [hfac, a1Thick, Ideal.mem_span_singleton_mul] at hrel
  obtain ⟨m', hm', hmul⟩ := hrel
  have heq := mul_left_cancel₀ (a1Eq_ne_zero k) hmul
  have hm0 : MvPolynomial.constantCoeff m' = 0 := hm'
  have h0 := congrArg MvPolynomial.constantCoeff heq
  rw [hm0] at h0
  have hf0 : MvPolynomial.constantCoeff (a1Eq k) = 0 := a1Eq_mem_a1Max k
  simp [hf0] at h0

/-- Target for `Spec.A1ConeNotSmooth`. -/
theorem a1ConeNotSmooth : Spec.A1ConeNotSmooth.{u} := by
  intro k _ h
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  have h' : (algebraMap k (A1Cone k)).Smooth := h
  rw [RingHom.smooth_algebraMap] at h'
  exact not_formallySmooth_a1Cone k h'.formallySmooth

end QHKernels.Examples

end
