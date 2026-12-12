module

/-
TopForms/Hypersurface/Residue.lean — `Spec.HypersurfaceResidueMap`: the residue map
`⋀^M Ω_{R/k} → R` of a hypersurface `R = k[x_0..x_M]/(f)`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace QHKernels.RationalOmega

universe u

section Abstract

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] {M : ℕ}

/-- The alternating map `w ↦ det (v, w₁, …, w_M)`. -/
noncomputable def detCons (v : Fin (M + 1) → R) : (Fin (M + 1) → R) [⋀^Fin M]→ₗ[R] R :=
  (Matrix.detRowAlternating (R := R) (n := Fin (M + 1))).curryLeft v

theorem detCons_apply (v : Fin (M + 1) → R) (w : Fin M → Fin (M + 1) → R) :
    detCons v w = Matrix.det (Matrix.of (Matrix.vecCons v w)) :=
  rfl

theorem detCons_single_succAbove (v : Fin (M + 1) → R) (i : Fin (M + 1)) :
    detCons v (fun j : Fin M => Pi.single (i.succAbove j) (1 : R)) = (-1) ^ (i : ℕ) * v i := by
  rw [detCons_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single i]
  · have h1 : (Matrix.of (Matrix.vecCons v fun j : Fin M =>
        Pi.single (i.succAbove j) (1 : R))).submatrix Fin.succ i.succAbove = 1 := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1]
    simp
  · intro j _ hj
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    rw [Matrix.det_eq_zero_of_column_eq_zero b, mul_zero]
    intro a
    simp [hb]
  · simp

theorem detCons_congr (π : (Fin (M + 1) → R) →ₗ[R] N) (v : Fin (M + 1) → R)
    (hker : ∀ u, π u = 0 → u ∈ Submodule.span R {v}) (w w' : Fin M → Fin (M + 1) → R)
    (h : ∀ j, π (w j) = π (w' j)) : detCons v w = detCons v w' := by
  have hc : ∀ j, ∃ c : R, c • v = w j - w' j := fun j =>
    Submodule.mem_span_singleton.1 (hker _ (by rw [map_sub, h j, sub_self]))
  choose c hc using hc
  rw [detCons_apply, detCons_apply]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Matrix.vecCons 0 c) 0 rfl fun a b => ?_
  refine Fin.cases ?_ (fun a => ?_) a
  · simp
  · have h2 := congrFun (hc a) b
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2
    simp only [Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
    rw [h2]
    ring

theorem detCons_update_congr (π : (Fin (M + 1) → R) →ₗ[R] N) (v : Fin (M + 1) → R)
    (hker : ∀ u, π u = 0 → u ∈ Submodule.span R {v}) (W : Fin M → Fin (M + 1) → R) (i : Fin M)
    (x y : Fin (M + 1) → R) (h : π x = π y) :
    detCons v (Function.update W i x) = detCons v (Function.update W i y) := by
  refine detCons_congr π v hker _ _ fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using h
  · simp [Function.update_of_ne hj]

/-- The alternating map on `N` obtained by descending `detCons v` along the surjection `π`. -/
noncomputable def descDet (π : (Fin (M + 1) → R) →ₗ[R] N) (hπ : Function.Surjective π)
    (v : Fin (M + 1) → R) (hker : ∀ u, π u = 0 → u ∈ Submodule.span R {v}) :
    N [⋀^Fin M]→ₗ[R] R where
  toFun ω := detCons v (Function.surjInv hπ ∘ ω)
  map_update_add' := by
    intro inst ω i a b
    obtain rfl : inst = instDecidableEqFin M := Subsingleton.elim _ _
    rw [Function.comp_update, Function.comp_update, Function.comp_update,
      ← AlternatingMap.map_update_add]
    refine detCons_update_congr π v hker _ _ _ _ ?_
    rw [map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
  map_update_smul' := by
    intro inst ω i c a
    obtain rfl : inst = instDecidableEqFin M := Subsingleton.elim _ _
    rw [Function.comp_update, Function.comp_update, ← AlternatingMap.map_update_smul]
    refine detCons_update_congr π v hker _ _ _ _ ?_
    rw [map_smul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, RingHom.id_apply]
  map_eq_zero_of_eq' ω i j h hij :=
    (detCons v).map_eq_zero_of_eq _ (by simp [h]) hij

theorem descDet_comp (π : (Fin (M + 1) → R) →ₗ[R] N) (hπ : Function.Surjective π)
    (v : Fin (M + 1) → R) (hker : ∀ u, π u = 0 → u ∈ Submodule.span R {v})
    (w : Fin M → Fin (M + 1) → R) :
    descDet π hπ v hker (fun j => π (w j)) = detCons v w :=
  detCons_congr π v hker _ _ fun _ => Function.surjInv_eq hπ _

/-- Auxiliary alternating map in `M + 1` variables used for the Cramer-type identity. -/
noncomputable def cramerAlt (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1)) :
    (Fin (M + 1) → R) [⋀^Fin (M + 1)]→ₗ[R] ⋀[R]^M N :=
  AlternatingMap.alternatizeUncurryFin
    ((LinearMap.proj i : (Fin (M + 1) → R) →ₗ[R] R).smulRight
      ((exteriorPower.ιMulti R M).compLinearMap π))

theorem cramerAlt_apply (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1))
    (u : Fin (M + 1) → Fin (M + 1) → R) :
    cramerAlt π i u = ∑ l : Fin (M + 1), (-1) ^ (l : ℕ) •
      (u l i • exteriorPower.ιMulti R M fun j => π (u (l.succAbove j))) := by
  rw [cramerAlt, AlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem cramerAlt_vecCons (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1))
    (v : Fin (M + 1) → R) (hv : π v = 0) (w : Fin M → Fin (M + 1) → R) :
    cramerAlt π i (Matrix.vecCons v w) = v i • exteriorPower.ιMulti R M fun j => π (w j) := by
  rw [cramerAlt_apply, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp
  · intro a _
    have h0 : (exteriorPower.ιMulti R M fun j =>
        π (Matrix.vecCons v w (a.succ.succAbove j))) = 0 := by
      refine AlternatingMap.map_coord_zero _ (⟨0, a.pos⟩ : Fin M) ?_
      have h1 : a.succ.succAbove (⟨0, a.pos⟩ : Fin M) = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos a)
      rw [h1]
      simpa using hv
    rw [h0, smul_zero, smul_zero]

theorem cramerAlt_basis (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1)) :
    cramerAlt π i (fun l => Pi.single l (1 : R)) = (-1 : R) ^ (i : ℕ) •
      exteriorPower.ιMulti R M fun j => π (Pi.single (i.succAbove j) (1 : R)) := by
  rw [cramerAlt_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  · intro l _ hl
    simp [Pi.single_eq_of_ne (Ne.symm hl)]
  · simp

theorem cramerAlt_eq (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1)) :
    cramerAlt π i = (Matrix.detRowAlternating (R := R) (n := Fin (M + 1))).smulRight
      (cramerAlt π i (fun l => Pi.single l (1 : R))) := by
  refine Module.Basis.ext_alternating (Pi.basisFun R (Fin (M + 1))) fun τ hτ => ?_
  let σ : Equiv.Perm (Fin (M + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have h1 : (fun l => Pi.basisFun R (Fin (M + 1)) (τ l)) =
      (fun l => Pi.single l (1 : R)) ∘ σ := by
    ext l
    simp [σ]
  rw [h1, AlternatingMap.map_perm, AlternatingMap.smulRight_apply, AlternatingMap.map_perm]
  have h2 : Matrix.detRowAlternating (fun l : Fin (M + 1) => Pi.single l (1 : R)) = 1 := by
    rw [show (fun l : Fin (M + 1) => Pi.single l (1 : R)) =
      (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) from by
        ext a b
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]]
    exact Matrix.det_one
  rw [h2, smul_assoc, one_smul]

theorem smul_ιMulti_eq (π : (Fin (M + 1) → R) →ₗ[R] N) (i : Fin (M + 1))
    (v : Fin (M + 1) → R) (hv : π v = 0) (w : Fin M → Fin (M + 1) → R) :
    v i • exteriorPower.ιMulti R M (fun j => π (w j)) = ((-1) ^ (i : ℕ) * detCons v w) •
      exteriorPower.ιMulti R M fun j => π (Pi.single (i.succAbove j) (1 : R)) := by
  rw [← cramerAlt_vecCons π i v hv w, cramerAlt_eq, AlternatingMap.smulRight_apply,
    cramerAlt_basis, smul_smul, mul_comm]
  rfl

theorem exists_residue_of_surjective (π : (Fin (M + 1) → R) →ₗ[R] N)
    (hπ : Function.Surjective π) (v : Fin (M + 1) → R) (hv : π v = 0)
    (hker : ∀ u, π u = 0 → u ∈ Submodule.span R {v}) :
    ∃ ρ : ⋀[R]^M N →ₗ[R] R,
      (∀ w : Fin M → Fin (M + 1) → R,
        ρ (exteriorPower.ιMulti R M fun j => π (w j)) = detCons v w) ∧
      ∀ (i : Fin (M + 1)) (y : ⋀[R]^M N), ρ y = 0 → v i • y = 0 := by
  refine ⟨exteriorPower.alternatingMapLinearEquiv (descDet π hπ v hker), fun w => ?_,
    fun i y hy0 => ?_⟩
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, descDet_comp]
  · suffices h : v i • y =
        ((-1) ^ (i : ℕ) * exteriorPower.alternatingMapLinearEquiv (descDet π hπ v hker) y) •
        exteriorPower.ιMulti R M fun j => π (Pi.single (i.succAbove j) (1 : R)) by
      rw [h, hy0, mul_zero, zero_smul]
    clear hy0
    have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R M (M := N))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, rfl⟩ := hy
      have hω : ω = fun j => π (Function.surjInv hπ (ω j)) :=
        funext fun j => (Function.surjInv_eq hπ _).symm
      rw [hω, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, descDet_comp]
      exact smul_ιMulti_eq π i v hv _
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add, map_add, mul_add, add_smul, ha, hb]
    | smul c a _ ha => rw [smul_comm, ha, map_smul, smul_smul, smul_eq_mul, mul_left_comm]

end Abstract

section Hypersurface

open MvPolynomial

variable {k : Type u} [CommRing k] {M : ℕ} (f : MvPolynomial (Fin (M + 1)) k)

/-- The gradient of a polynomial, read modulo `f`. -/
noncomputable def grad (p : MvPolynomial (Fin (M + 1)) k) :
    Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f} :=
  fun l => Ideal.Quotient.mk (Ideal.span {f}) (pderiv l p)

theorem grad_add (p q : MvPolynomial (Fin (M + 1)) k) :
    grad f (p + q) = grad f p + grad f q := by
  ext l
  simp [grad]

theorem grad_smul (c : k) (p : MvPolynomial (Fin (M + 1)) k) :
    grad f (c • p) = c • grad f p := by
  ext l
  rw [Pi.smul_apply, grad, grad, Derivation.map_smul]
  exact map_smul (Ideal.Quotient.mkₐ k (Ideal.span {f})) c _

theorem grad_mul (p q : MvPolynomial (Fin (M + 1)) k) :
    grad f (p * q) = Ideal.Quotient.mk (Ideal.span {f}) p • grad f q +
      Ideal.Quotient.mk (Ideal.span {f}) q • grad f p := by
  ext l
  simp [grad, Derivation.leibniz]

theorem grad_one : grad f 1 = 0 := by
  ext l
  simp [grad]

theorem grad_C (a : k) : grad f (C a) = 0 := by
  ext l
  simp [grad]

theorem grad_X (l : Fin (M + 1)) : grad f (X l) = Pi.single l 1 := by
  ext l'
  rw [grad, pderiv_X, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem mk_self_eq_zero : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)

theorem mk_grad_congr (p q : MvPolynomial (Fin (M + 1)) k)
    (h : Ideal.Quotient.mk (Ideal.span {f}) p = Ideal.Quotient.mk (Ideal.span {f}) q) :
    (Submodule.Quotient.mk (grad f p) :
      (Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) ⧸
        Submodule.span (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) {grad f f}) =
      Submodule.Quotient.mk (grad f q) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  have hp : p = a * f + q := by
    rw [ha]
    ring
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
  refine ⟨Ideal.Quotient.mk (Ideal.span {f}) a, ?_⟩
  have h0 : (0 : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) • grad f a = 0 :=
    zero_smul (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) (grad f a)
  rw [hp, grad_add, grad_mul, mk_self_eq_zero, h0, add_zero, add_sub_cancel_right]

/-- The gradient as a function on the quotient ring with values in `Rⁿ⁺¹ ⧸ R·∇f`. -/
noncomputable def gradFun (r : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) :
    (Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) ⧸
      Submodule.span (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) {grad f f} :=
  Submodule.Quotient.mk (grad f (Function.surjInv Ideal.Quotient.mk_surjective r))

theorem gradFun_mk (p : MvPolynomial (Fin (M + 1)) k) :
    gradFun f (Ideal.Quotient.mk (Ideal.span {f}) p) = Submodule.Quotient.mk (grad f p) :=
  mk_grad_congr f _ _ (Function.surjInv_eq Ideal.Quotient.mk_surjective _)

/-- The gradient as a derivation of the quotient ring with values in `Rⁿ⁺¹ ⧸ R·∇f`. -/
noncomputable def gradDer : Derivation k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
    ((Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) ⧸
      Submodule.span (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) {grad f f}) where
  toFun := gradFun f
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, gradFun_mk, gradFun_mk, gradFun_mk, grad_add, Submodule.Quotient.mk_add]
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : c • Ideal.Quotient.mk (Ideal.span {f}) p =
      Ideal.Quotient.mk (Ideal.span {f}) (c • p) :=
      (map_smul (Ideal.Quotient.mkₐ k (Ideal.span {f})) c p).symm
    rw [h, gradFun_mk, gradFun_mk, grad_smul, Submodule.Quotient.mk_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    have h : (1 : MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) =
      Ideal.Quotient.mk (Ideal.span {f}) 1 := rfl
    change gradFun f 1 = 0
    rw [h, gradFun_mk, grad_one, Submodule.Quotient.mk_zero]
  leibniz' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    change gradFun f _ = _ • gradFun f _ + _ • gradFun f _
    rw [← map_mul, gradFun_mk, gradFun_mk, gradFun_mk, grad_mul, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

theorem gradDer_mk (p : MvPolynomial (Fin (M + 1)) k) :
    gradDer f (Ideal.Quotient.mk (Ideal.span {f}) p) = Submodule.Quotient.mk (grad f p) :=
  gradFun_mk f p

/-- The presentation `Rⁿ⁺¹ → Ω_{R/k}`, `e_l ↦ d x_l`. -/
noncomputable def dxMap : (Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) →ₗ[
    MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}]
    Ω[(MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})⁄k] :=
  Fintype.linearCombination (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) fun l =>
    KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f}) (X l))

theorem dxMap_single (l : Fin (M + 1)) :
    dxMap f (Pi.single l 1) = KaehlerDifferential.D k
      (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f}) (X l)) := by
  rw [dxMap, Fintype.linearCombination_apply_single, one_smul]

theorem D_mk (p : MvPolynomial (Fin (M + 1)) k) :
    KaehlerDifferential.D k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f}) p) = dxMap f (grad f p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : Ideal.Quotient.mk (Ideal.span {f}) (C a) =
      algebraMap k (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) a := rfl
    rw [h, Derivation.map_algebraMap, grad_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, grad_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, grad_mul, map_add, map_smul, map_smul, grad_X,
      dxMap_single]

theorem dxMap_surjective : Function.Surjective (dxMap f) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← KaehlerDifferential.span_range_derivation,
    Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨grad f p, (D_mk f p).symm⟩

theorem dxMap_grad_self : dxMap f (grad f f) = 0 := by
  rw [← D_mk, mk_self_eq_zero, map_zero]

theorem lift_comp_dxMap :
    (gradDer f).liftKaehlerDifferential ∘ₗ dxMap f = Submodule.mkQ _ := by
  refine LinearMap.pi_ext fun l x => ?_
  have h : (Pi.single l x : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) =
      x • Pi.single l 1 := by
    ext l'
    simp [Pi.single_apply]
  rw [h, map_smul, map_smul, LinearMap.comp_apply, dxMap_single,
    Derivation.liftKaehlerDifferential_comp_D, gradDer_mk, grad_X, Submodule.mkQ_apply]

theorem mem_span_of_dxMap_eq_zero
    (u : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) (h : dxMap f u = 0) :
    u ∈ Submodule.span (MvPolynomial (Fin (M + 1)) k ⧸ Ideal.span {f}) {grad f f} := by
  have h1 := congr($(lift_comp_dxMap f) u)
  rw [LinearMap.comp_apply, h, map_zero, Submodule.mkQ_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

end Hypersurface

theorem hypersurfaceResidueMap : QHKernels.Spec.HypersurfaceResidueMap.{u} := by
  intro k _ M f
  obtain ⟨ρ, h1, h2⟩ := exists_residue_of_surjective (dxMap f) (dxMap_surjective f) (grad f f)
    (dxMap_grad_self f) (mem_span_of_dxMap_eq_zero f)
  refine ⟨ρ, fun i => ?_, fun i x hx => ?_⟩
  · have h3 := h1 fun j => Pi.single (i.succAbove j) 1
    simp only [dxMap_single] at h3
    rw [h3, detCons_single_succAbove]
    rfl
  · exact h2 i x hx

end QHKernels.RationalOmega
