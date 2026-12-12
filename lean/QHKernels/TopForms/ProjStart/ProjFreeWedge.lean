module

/-
TopForms/ProjStart/ProjFreeWedge.lean — tools for `Spec.FreeTopForm`: for a `k`-algebra map `C → R`
the map of exterior algebras of Kähler differentials, its restriction `algExtMap` to the exterior
powers, the maps `wedgeTop : η ↦ η ∧ θ_1 ∧ … ∧ θ_n`, an induction principle on the generators
`β · dv_1 ∧ … ∧ dv_m`, and the local formula (`wedgeTop_local`): if `⋀^{D+1} Ω_{C/k} = 0`, then
`η ∧ (g_1 dx_1 + s_1 w_1) ∧ … ∧ (g_n dx_n + s_n w_n) = (∏ s_i) · η ∧ w_1 ∧ … ∧ w_n` for
`η ∈ ⋀^D Ω_{C/k}` and `x_i ∈ Ω_{C/k}`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjFreeNatural

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

/-- Induction on the additive generators `β · dv_1 ∧ … ∧ dv_m` of `⋀^m Ω_{B/k}`. -/
theorem gen_induction (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B] (m : ℕ)
    {P : ⋀[B]^m Ω[B⁄k] → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (β : B) (v : Fin m → B),
      P (β • exteriorPower.ιMulti B m (fun j => KaehlerDifferential.D k B (v j))))
    (y : ⋀[B]^m Ω[B⁄k]) : P y := by
  have hy : y ∈ (⊤ : Submodule B (⋀[B]^m Ω[B⁄k])) := trivial
  rw [← exteriorPower.ιMulti_span_of_span B m _ (KaehlerDifferential.span_range_derivation k B)]
    at hy
  have key : ∀ β : B, P (β • y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      intro β
      obtain ⟨v, hv, rfl⟩ := hy
      choose w hw using fun j : Fin m => hv ⟨j, rfl⟩
      have hv' : v = fun j => KaehlerDifferential.D k B (w j) := funext fun j => (hw j).symm
      rw [hv']
      exact hgen β w
    | zero => intro β; rw [smul_zero]; exact h0
    | add y z _ _ hy hz => intro β; rw [smul_add]; exact hadd _ _ (hy β) (hz β)
    | smul a y _ hy => intro β; rw [smul_smul]; exact hy _
  have := key 1
  rwa [one_smul] at this

/-- Two additive maps which agree on the generators are equal. -/
theorem addMonoidHom_ext_gen (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
    (m : ℕ) {N : Type*} [AddCommGroup N] (F G : ⋀[B]^m Ω[B⁄k] →+ N)
    (h : ∀ (β : B) (v : Fin m → B),
      F (β • exteriorPower.ιMulti B m (fun j => KaehlerDifferential.D k B (v j))) =
        G (β • exteriorPower.ιMulti B m (fun j => KaehlerDifferential.D k B (v j))))
    (y : ⋀[B]^m Ω[B⁄k]) : F y = G y :=
  gen_induction k m (P := fun y => F y = G y) (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) h y

section Wedge
variable (k C R : Type*) [CommRing k] [CommRing C] [CommRing R] [Algebra k C] [Algebra k R]
  [Algebra C R] [IsScalarTower k C R]

/-- The map of exterior algebras induced by `C → R`. -/
noncomputable def extAlgHom : ExteriorAlgebra C Ω[C⁄k] →ₐ[C] ExteriorAlgebra R Ω[R⁄k] :=
  ExteriorAlgebra.lift C ⟨((ExteriorAlgebra.ι R).restrictScalars C).comp
    (KaehlerDifferential.map k k C R), fun _ => ExteriorAlgebra.ι_sq_zero _⟩

theorem extAlgHom_ι (x : Ω[C⁄k]) : extAlgHom k C R (ExteriorAlgebra.ι C x) =
    ExteriorAlgebra.ι R (KaehlerDifferential.map k k C R x) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

theorem extAlgHom_ιMulti (m : ℕ) (v : Fin m → Ω[C⁄k]) :
    extAlgHom k C R (ExteriorAlgebra.ιMulti C m v) =
      ExteriorAlgebra.ιMulti R m (fun i => KaehlerDifferential.map k k C R (v i)) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact extAlgHom_ι k C R (v i)

theorem extAlgHom_mem (m : ℕ) (x : ExteriorAlgebra C Ω[C⁄k]) (hx : x ∈ ⋀[C]^m Ω[C⁄k]) :
    extAlgHom k C R x ∈ ⋀[R]^m Ω[R⁄k] := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [extAlgHom_ιMulti]
    exact ExteriorAlgebra.ιMulti_range R m ⟨_, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [map_smul, ← algebraMap_smul R a]
    exact Submodule.smul_mem _ _ hy

/-- `η ↦ (image of η) ∧ θ_1 ∧ … ∧ θ_n`. -/
noncomputable def wedgeTop (D n : ℕ) (θ : Fin n → Ω[R⁄k]) :
    ⋀[C]^D Ω[C⁄k] →ₗ[C] ⋀[R]^(D + n) Ω[R⁄k] where
  toFun η := ⟨extAlgHom k C R η * ExteriorAlgebra.ιMulti R n θ, by
    have h := Submodule.mul_mem_mul (extAlgHom_mem k C R D _ η.2)
      (ExteriorAlgebra.ιMulti_range R n ⟨θ, rfl⟩)
    rwa [← pow_add] at h⟩
  map_add' η η' := by
    ext
    simp [add_mul]
  map_smul' g η := by
    ext
    simp


theorem wedgeTop_coe (D n : ℕ) (θ : Fin n → Ω[R⁄k]) (η : ⋀[C]^D Ω[C⁄k]) :
    (wedgeTop k C R D n θ η : ExteriorAlgebra R Ω[R⁄k]) =
      extAlgHom k C R η * ExteriorAlgebra.ιMulti R n θ := rfl

/-- `wedgeTop` on a generator. -/
theorem wedgeTop_gen (D n : ℕ) (θ : Fin n → Ω[R⁄k]) (γ : C) (cc : Fin D → C) :
    wedgeTop k C R D n θ (γ • exteriorPower.ιMulti C D
        (fun j => KaehlerDifferential.D k C (cc j))) =
      algebraMap C R γ • exteriorPower.ιMulti R (D + n)
        (Fin.append (fun j => KaehlerDifferential.D k R (algebraMap C R (cc j))) θ) := by
  rw [map_smul, ← algebraMap_smul R γ]
  congr 1
  apply Subtype.ext
  rw [wedgeTop_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    extAlgHom_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]
  simp only [KaehlerDifferential.map_D]

/-- The map `⋀^m Ω_{C/k} → ⋀^m Ω_{R/k}` induced by `C → R`. -/
noncomputable def algExtMap (m : ℕ) : ⋀[C]^m Ω[C⁄k] →ₗ[C] ⋀[R]^m Ω[R⁄k] where
  toFun η := ⟨extAlgHom k C R η, extAlgHom_mem k C R m _ η.2⟩
  map_add' η η' := by
    ext
    simp
  map_smul' g η := by
    ext
    simp

theorem algExtMap_coe (m : ℕ) (η : ⋀[C]^m Ω[C⁄k]) :
    (algExtMap k C R m η : ExteriorAlgebra R Ω[R⁄k]) = extAlgHom k C R η := rfl

theorem algExtMap_ιMulti (m : ℕ) (v : Fin m → Ω[C⁄k]) :
    algExtMap k C R m (exteriorPower.ιMulti C m v) =
      exteriorPower.ιMulti R m (fun i => KaehlerDifferential.map k k C R (v i)) := by
  apply Subtype.ext
  rw [algExtMap_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    extAlgHom_ιMulti]

/-- `algExtMap` on a generator. -/
theorem algExtMap_gen (m : ℕ) (γ : C) (cc : Fin m → C) :
    algExtMap k C R m (γ • exteriorPower.ιMulti C m (fun j => KaehlerDifferential.D k C (cc j))) =
      algebraMap C R γ • exteriorPower.ιMulti R m
        (fun j => KaehlerDifferential.D k R (algebraMap C R (cc j))) := by
  rw [map_smul, ← algebraMap_smul R γ, algExtMap_ιMulti]
  simp only [KaehlerDifferential.map_D]

/-- Right multiplication by `ι w` preserves the property "killed by all `ι (dx)`, `x` from `C`",
and a product of factors `g dx + s w` acts as `(∏ s) · ∏ w` on such an element. -/
theorem mul_prod_ofFn_local (n : ℕ) : ∀ (y : ExteriorAlgebra R Ω[R⁄k]),
    (∀ x : Ω[C⁄k], y * ExteriorAlgebra.ι R (KaehlerDifferential.map k k C R x) = 0) →
    ∀ (g s : Fin n → R) (x : Fin n → Ω[C⁄k]) (w : Fin n → Ω[R⁄k]),
      y * (List.ofFn fun i => ExteriorAlgebra.ι R
          (g i • KaehlerDifferential.map k k C R (x i) + s i • w i)).prod =
        (∏ i, s i) • (y * (List.ofFn fun i => ExteriorAlgebra.ι R (w i)).prod) := by
  induction n with
  | zero => intro y _ g s x w; simp
  | succ n ih =>
    intro y hy g s x w
    have hy' : ∀ x' : Ω[C⁄k], y * ExteriorAlgebra.ι R (w 0) *
        ExteriorAlgebra.ι R (KaehlerDifferential.map k k C R x') = 0 := by
      intro x'
      rw [mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (w 0)
        (KaehlerDifferential.map k k C R x')), mul_neg, ← mul_assoc, hy, zero_mul, neg_zero]
    have h0 : y * ExteriorAlgebra.ι R
        (g 0 • KaehlerDifferential.map k k C R (x 0) + s 0 • w 0) =
        s 0 • (y * ExteriorAlgebra.ι R (w 0)) := by
      rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, hy, smul_zero,
        zero_add]
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, h0, smul_mul_assoc,
      ih _ hy' (fun i => g i.succ) (fun i => s i.succ) (fun i => x i.succ) (fun i => w i.succ),
      smul_smul, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, mul_assoc]

/-- (Local formula.)  If `⋀^{D+1} Ω_{C/k} = 0`, then for `η ∈ ⋀^D Ω_{C/k}`:
`η ∧ (g_1 dx_1 + s_1 w_1) ∧ … ∧ (g_n dx_n + s_n w_n) = (∏ s_i) · η ∧ w_1 ∧ … ∧ w_n`. -/
theorem wedgeTop_local (D n : ℕ) (hvan : ∀ y : ⋀[C]^(D + 1) Ω[C⁄k], y = 0)
    (g s : Fin n → R) (x : Fin n → Ω[C⁄k]) (w : Fin n → Ω[R⁄k]) (η : ⋀[C]^D Ω[C⁄k]) :
    wedgeTop k C R D n (fun i => g i • KaehlerDifferential.map k k C R (x i) + s i • w i) η =
      (∏ i, s i) • wedgeTop k C R D n w η := by
  apply Subtype.ext
  rw [Submodule.coe_smul, wedgeTop_coe, wedgeTop_coe, ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.ιMulti_apply]
  refine mul_prod_ofFn_local k C R n _ (fun x' => ?_) g s x w
  rw [← extAlgHom_ι, ← map_mul]
  have hmem : (η : ExteriorAlgebra C Ω[C⁄k]) * ExteriorAlgebra.ι C x' ∈ ⋀[C]^(D + 1) Ω[C⁄k] := by
    have h := Submodule.mul_mem_mul η.2 (LinearMap.mem_range_self (ExteriorAlgebra.ι C) x')
    rwa [← pow_succ] at h
  have h0 := congrArg Subtype.val (hvan ⟨_, hmem⟩)
  change (η : ExteriorAlgebra C Ω[C⁄k]) * ExteriorAlgebra.ι C x' = 0 at h0
  rw [h0, map_zero]

end Wedge

end QHKernels.RationalOmega3

end
