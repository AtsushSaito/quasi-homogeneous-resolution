module

/-
TopForms/ProjStart/ProjUnitsDefs.lean — the map `Θ : ⋀^D Ω_{C/k} → ⋀^{D+n} Ω_{B/k}`,
`η ↦ η ∧ dlog u_1 ∧ … ∧ dlog u_n`, of `Spec.GradedUnitsTopForm` (`B` graded, `C = B_0`, `u_i`
homogeneous units in the degrees of a ℤ-basis), its formula on generators and its injectivity
(Euler derivations, contraction, retraction `B → C`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjUnitsExt
public import QHKernels.Resolution.FreeSmooth
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.RouteC

section KaehlerSL

variable {k P Q : Type*} [CommRing k] [CommRing P] [CommRing Q] [Algebra k P] [Algebra k Q]

/-- The map `Ω_{P/k} → Ω_{Q/k}` induced by a `k`-algebra map `r : P → Q`, as an `r`-semilinear
map. -/
noncomputable def kaehlerMapSL (r : P →ₐ[k] Q) : Ω[P⁄k] →ₛₗ[r.toRingHom] Ω[Q⁄k] :=
  letI : Algebra P Q := r.toRingHom.toAlgebra
  haveI : IsScalarTower k P Q := IsScalarTower.of_algebraMap_eq (fun x => (r.commutes x).symm)
  { toFun := KaehlerDifferential.map k k P Q
    map_add' := fun x y => map_add _ x y
    map_smul' := fun a m => by
      rw [map_smul]
      exact (algebraMap_smul Q a _).symm }

theorem kaehlerMapSL_D (r : P →ₐ[k] Q) (x : P) :
    kaehlerMapSL r (KaehlerDifferential.D k P x) = KaehlerDifferential.D k Q (r x) := by
  let _ : Algebra P Q := r.toRingHom.toAlgebra
  have : IsScalarTower k P Q := IsScalarTower.of_algebraMap_eq (fun x => (r.commutes x).symm)
  exact KaehlerDifferential.map_D k k P Q x

theorem kaehlerMapSL_smul (r : P →ₐ[k] Q) (a : P) (m : Ω[P⁄k]) :
    kaehlerMapSL r (a • m) = r a • kaehlerMapSL r m :=
  (kaehlerMapSL r).map_smulₛₗ a m

theorem kaehlerMapSL_leftInverse (i : P →ₐ[k] Q) (r : Q →ₐ[k] P) (h : ∀ x, r (i x) = x)
    (m : Ω[P⁄k]) : kaehlerMapSL r (kaehlerMapSL i m) = m := by
  have hm : m ∈ Submodule.span P (Set.range (KaehlerDifferential.D k P)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [kaehlerMapSL_D, kaehlerMapSL_D, h]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [kaehlerMapSL_smul, kaehlerMapSL_smul, hx, h]

end KaehlerSL

section Dlog

variable {k B ι : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup ι]
  (U : Multiplicative ι →* Bˣ)

/-- `dlog U(m) = U(m)⁻¹ dU(m)`, additive in `m`. -/
noncomputable def dlogHom : ι →+ Ω[B⁄k] :=
  AddMonoidHom.mk' (fun m => (((U (.ofAdd m))⁻¹ : Bˣ) : B) •
      KaehlerDifferential.D k B ((U (.ofAdd m) : Bˣ) : B)) (fun m m' => by
    rw [ofAdd_add, map_mul, Units.val_mul, Derivation.leibniz, smul_add, smul_smul, smul_smul,
      mul_inv, Units.val_mul]
    have h1 : ((U (.ofAdd m))⁻¹ : Bˣ) * ((U (.ofAdd m'))⁻¹ : Bˣ) * (U (.ofAdd m) : Bˣ) =
        ((U (.ofAdd m'))⁻¹ : Bˣ) := by
      rw [mul_comm ((U (.ofAdd m))⁻¹ : Bˣ), mul_assoc, inv_mul_cancel, mul_one]
    have h2 : ((U (.ofAdd m))⁻¹ : Bˣ) * ((U (.ofAdd m'))⁻¹ : Bˣ) * (U (.ofAdd m') : Bˣ) =
        ((U (.ofAdd m))⁻¹ : Bˣ) := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    simp only [← Units.val_mul]
    rw [h1, h2, add_comm])

theorem dlogHom_apply (m : ι) : dlogHom (k := k) U m = (((U (.ofAdd m))⁻¹ : Bˣ) : B) •
    KaehlerDifferential.D k B ((U (.ofAdd m) : Bˣ) : B) := rfl

end Dlog

section Graded

variable {k B ι : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup ι]
  [DecidableEq ι] (ℬ : ι → Submodule k B) [GradedAlgebra ℬ] {n : ℕ}
  (b : Module.Basis (Fin n) ℤ ι)

/-- The `i`-th Euler operator `x ↦ Σ_m (i-th coordinate of m) · x_m`, as a `k`-linear map. -/
noncomputable def eulerLin (i : Fin n) : B →ₗ[k] B :=
  (DirectSum.toModule k ι B (fun m => (b.repr m i) • (ℬ m).subtype)) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

theorem eulerLin_of_mem (i : Fin n) {m : ι} {x : B} (hx : x ∈ ℬ m) :
    eulerLin ℬ b i x = (b.repr m i) • x := by
  lift x to ℬ m using hx
  change DirectSum.toModule k ι B _ (DirectSum.decompose ℬ (x : B)) = _
  rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

theorem eulerLin_mul (i : Fin n) (x y : B) :
    eulerLin ℬ b i (x * y) = x • eulerLin ℬ b i y + y • eulerLin ℬ b i x := by
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | homogeneous x =>
    rename_i m
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp
    | homogeneous y =>
      rename_i m'
      rw [eulerLin_of_mem ℬ b i (SetLike.mul_mem_graded x.2 y.2), eulerLin_of_mem ℬ b i x.2,
        eulerLin_of_mem ℬ b i y.2, map_add, Finsupp.add_apply, add_smul, smul_eq_mul, smul_eq_mul,
        mul_smul_comm, mul_smul_comm, mul_comm (y : B) (x : B), add_comm]
    | add y y' hy hy' =>
      rw [mul_add, map_add, hy, hy', map_add, smul_add, add_smul]
      abel
  | add x x' hx hx' =>
    rw [add_mul, map_add, hx, hx', map_add, smul_add, add_smul]
    abel

/-- The `i`-th Euler derivation of `B`. -/
noncomputable def eulerDer (i : Fin n) : Derivation k B B :=
  Derivation.mk' (eulerLin ℬ b i) (eulerLin_mul ℬ b i)

/-- The linear form on `Ω_{B/k}` given by the `i`-th Euler derivation. -/
noncomputable def eulerForm (i : Fin n) : Module.Dual B Ω[B⁄k] :=
  (eulerDer ℬ b i).liftKaehlerDifferential

theorem eulerForm_D (i : Fin n) (x : B) :
    eulerForm ℬ b i (KaehlerDifferential.D k B x) = eulerLin ℬ b i x :=
  (eulerDer ℬ b i).liftKaehlerDifferential_comp_D x

variable (U : Multiplicative ι →* Bˣ)

theorem eulerForm_dlogHom (hU : ∀ m, ((U (.ofAdd m) : Bˣ) : B) ∈ ℬ m) (i : Fin n) (m : ι) :
    eulerForm ℬ b i (dlogHom (k := k) U m) = ((b.repr m i : ℤ) : B) := by
  rw [dlogHom_apply, map_smul, eulerForm_D, eulerLin_of_mem ℬ b i (hU m), smul_eq_mul,
    mul_smul_comm, Units.inv_mul, zsmul_eq_mul, mul_one]

theorem eulerForm_dlogHom_basis (hU : ∀ m, ((U (.ofAdd m) : Bˣ) : B) ∈ ℬ m) (i j : Fin n) :
    eulerForm ℬ b i (dlogHom (k := k) U (b j)) = if i = j then 1 else 0 := by
  rw [eulerForm_dlogHom ℬ b U hU, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ j = i := fun e => h e.symm
    simp [h, h']

theorem eulerForm_kaehlerMapSL (i : Fin n) (m : Ω[SetLike.GradeZero.subalgebra ℬ⁄k]) :
    eulerForm ℬ b i (kaehlerMapSL (SetLike.GradeZero.subalgebra ℬ).val m) = 0 := by
  have hm : m ∈ Submodule.span (SetLike.GradeZero.subalgebra ℬ)
      (Set.range (KaehlerDifferential.D k (SetLike.GradeZero.subalgebra ℬ))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have hc : (c : B) ∈ ℬ 0 := c.2
    rw [kaehlerMapSL_D, eulerForm_D]
    change eulerLin ℬ b i (c : B) = 0
    rw [eulerLin_of_mem ℬ b i hc, map_zero, Finsupp.zero_apply, zero_smul]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [kaehlerMapSL_smul, map_smul, hx, smul_zero]

/-- `J : ⋀_C Ω_{C/k} → ⋀_B Ω_{B/k}`, induced by the inclusion `C = B_0 ⊆ B`. -/
noncomputable def extIncl : ExteriorAlgebra (SetLike.GradeZero.subalgebra ℬ)
    Ω[SetLike.GradeZero.subalgebra ℬ⁄k] →+* ExteriorAlgebra B Ω[B⁄k] :=
  extMap (SetLike.GradeZero.subalgebra ℬ).val.toRingHom
    (kaehlerMapSL (SetLike.GradeZero.subalgebra ℬ).val)

/-- `dlog u_1 ∧ … ∧ dlog u_n`, `u_i = U (b i)`. -/
noncomputable def wForm : ExteriorAlgebra B Ω[B⁄k] :=
  ExteriorAlgebra.ιMulti B n (fun i => dlogHom (k := k) U (b i))

theorem extIncl_mem_kerR (i : Fin n) (x : ExteriorAlgebra (SetLike.GradeZero.subalgebra ℬ)
    Ω[SetLike.GradeZero.subalgebra ℬ⁄k]) : extIncl ℬ x ∈ KerR (eulerForm ℬ b i) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [extIncl, extMap_algebraMap]; exact kerR_algebraMap _ _
  | ι m => rw [extIncl, extMap_ι]; exact kerR_ι _ (eulerForm_kaehlerMapSL ℬ b i m)
  | mul x y hx hy => rw [map_mul]; exact kerR_mul _ hx hy
  | add x y hx hy => rw [map_add]; exact kerR_add _ hx hy

/-- `η ↦ η ∧ dlog u_1 ∧ … ∧ dlog u_n` is injective on the whole exterior algebra. -/
theorem extIncl_mul_wForm_eq_zero (hU : ∀ m, ((U (.ofAdd m) : Bˣ) : B) ∈ ℬ m)
    (x : ExteriorAlgebra (SetLike.GradeZero.subalgebra ℬ) Ω[SetLike.GradeZero.subalgebra ℬ⁄k])
    (hx : extIncl ℬ x * wForm (k := k) b U = 0) : x = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_strip n (fun i => dlogHom (k := k) U (b i)) (eulerForm ℬ b)
    (eulerForm_dlogHom_basis ℬ b U hU)
  have h1 := hΨ (extIncl ℬ x) (fun i => extIncl_mem_kerR ℬ b i x)
  change Ψ (extIncl ℬ x * wForm (k := k) b U) = _ at h1
  rw [hx, map_zero] at h1
  have h2 := extMap_leftInverse (SetLike.GradeZero.subalgebra ℬ).val.toRingHom
    (kaehlerMapSL (SetLike.GradeZero.subalgebra ℬ).val) (gradeZeroRetraction ℬ U hU).toRingHom
    (kaehlerMapSL (gradeZeroRetraction ℬ U hU))
    (fun a => congrArg (fun f => f a) (gradeZeroRetraction_comp_val ℬ U hU))
    (kaehlerMapSL_leftInverse _ _
      (fun a => congrArg (fun f => f a) (gradeZeroRetraction_comp_val ℬ U hU))) x
  change extMap _ _ (extIncl ℬ x) = x at h2
  rw [← h2, ← h1, map_zero]

theorem extIncl_mul_wForm_mem (D : ℕ) {x : ExteriorAlgebra (SetLike.GradeZero.subalgebra ℬ)
    Ω[SetLike.GradeZero.subalgebra ℬ⁄k]}
    (hx : x ∈ ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k]) :
    extIncl ℬ x * wForm (k := k) b U ∈ ⋀[B]^(D + n) Ω[B⁄k] :=
  SetLike.mul_mem_graded (extMap_mem _ _ D hx) (ExteriorAlgebra.ιMulti_range B n ⟨_, rfl⟩)

/-- The map `Θ` of `Spec.GradedUnitsTopForm`. -/
noncomputable def theta (D : ℕ) :
    ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k] →+
      ⋀[B]^(D + n) Ω[B⁄k] where
  toFun η := ⟨extIncl ℬ (η : ExteriorAlgebra _ _) * wForm (k := k) b U,
    extIncl_mul_wForm_mem ℬ b U D η.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' η η' := Subtype.ext (by simp [add_mul])

theorem theta_coe (D : ℕ)
    (η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k]) :
    (theta ℬ b U D η : ExteriorAlgebra B Ω[B⁄k]) =
      extIncl ℬ (η : ExteriorAlgebra _ _) * wForm (k := k) b U := rfl

theorem theta_injective (hU : ∀ m, ((U (.ofAdd m) : Bˣ) : B) ∈ ℬ m) (D : ℕ) :
    Function.Injective (theta (k := k) ℬ b U D) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  have h := congrArg Subtype.val hη
  rw [theta_coe] at h
  exact Subtype.ext (extIncl_mul_wForm_eq_zero ℬ b U hU _ h)

theorem theta_smul_ιMulti (D : ℕ) (γ : SetLike.GradeZero.subalgebra ℬ)
    (c : Fin D → SetLike.GradeZero.subalgebra ℬ) :
    theta ℬ b U D (γ • exteriorPower.ιMulti (SetLike.GradeZero.subalgebra ℬ) D
        (fun j => KaehlerDifferential.D k (SetLike.GradeZero.subalgebra ℬ) (c j))) =
      (γ : B) • exteriorPower.ιMulti B (D + n)
        (Fin.append (fun j => KaehlerDifferential.D k B (c j : B))
          (fun i => dlogHom (k := k) U (b i))) := by
  apply Subtype.ext
  rw [theta_coe, Submodule.coe_smul, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, extIncl, extMap_smul, extMap_ιMulti, smul_mul_assoc, wForm,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  simp only [kaehlerMapSL_D]
  rfl

end Graded

end QHKernels.RationalOmega3

end
