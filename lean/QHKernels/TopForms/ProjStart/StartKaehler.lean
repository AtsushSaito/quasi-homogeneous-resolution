module

/-
TopForms/ProjStart/StartKaehler.lean — the top Kähler differentials of `B = R[s]` over `k`
(Proposition 5.2 of docs/notes-ja/rationality-route-c-2026-12-10.md, module level):
`Ω^{D+1}_{B/k} = (Ω^{D+1}_{R/k})[s] ⊕ (Ω^D_{R/k})[s] ∧ ds`, in the form of two maps.

* `piMap : ⋀^{D+1} Ω_{B/k} → (⋀^D Ω_{R/k})[s]` (`B`-linear; "the coefficient of `ds`": the
  alternating map `(v_0, …, v_D) ↦ Σ_i (-1)^i (∂/∂s)(v_i) · δ(v_0) ∧ … (omit i) … ∧ δ(v_D)`,
  `δ` the coefficientwise differential) and
  `iotaMap : (⋀^D Ω_{R/k})[s] → ⋀^{D+1} Ω_{B/k}`, `ω s^a ↦ s^a • ds ∧ ω`.
* `piMap_iotaMap`: `π ∘ ι = id`.
* `sub_iotaMap_piMap_torsion`: `y - ι(π y)` is killed by powers of the `f j` when
  `⋀^{D+1} Ω_{R/k}` is (it lies in the image of `B ⊗ ⋀^{D+1} Ω_{R/k}`).
* `kaehlerTopTorsion_poly`: `⋀^{D+2} Ω_{B/k}` is killed by powers of the `f j`.
* `coeffMap a`, `monoMap a`: the `R`-linear components `π_a`, `ι_a`.

ORIENTATION: `ds` is put in the FIRST place (`ds ∧ dr_1 ∧ … ∧ dr_D`); the note writes
`ω ∧ ds`.  The two differ by the sign `(-1)^D`; the statements proved do not depend on it.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Algebra.Polynomial.Module.TensorProduct

@[expose] public section

namespace QHKernels.RationalOmega3

open Polynomial TensorProduct

universe u

noncomputable section

section Helper

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  {M M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module B M'] [Module R M']
  [IsScalarTower R B M'] [AddCommGroup N'] [Module B N'] [Module R N'] [IsScalarTower R B N']
  {n : ℕ}

/-- A `B`-alternating map composed with an `R`-linear map, as an `R`-alternating map. -/
def altComp (F : M' [⋀^Fin n]→ₗ[B] N') (φ : M →ₗ[R] M') : M [⋀^Fin n]→ₗ[R] N' where
  toFun v := F (φ ∘ v)
  map_update_add' v j x y := by
    simp only [Function.comp_update, map_add, F.map_update_add]
  map_update_smul' v j r x := by
    simp only [Function.comp_update, map_smul]
    rw [← algebraMap_smul B r (φ x), F.map_update_smul, algebraMap_smul]
    rfl
  map_eq_zero_of_eq' v i j hij hne :=
    F.map_eq_zero_of_eq _ (by simp only [Function.comp_apply, hij]) hne

theorem altComp_apply (F : M' [⋀^Fin n]→ₗ[B] N') (φ : M →ₗ[R] M') (v : Fin n → M) :
    altComp F φ v = F (fun j => φ (v j)) := rfl

/-- The elements killed by a power of `c`. -/
def powTorsion (c : B) (N : Type*) [AddCommGroup N] [Module B N] : Submodule B N where
  carrier := {y | ∃ n : ℕ, c ^ n • y = 0}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hm, smul_comm, hn, smul_zero, smul_zero, add_zero]
  zero_mem' := ⟨0, smul_zero _⟩
  smul_mem' := by
    rintro b y ⟨n, hn⟩
    exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

theorem mem_powTorsion {c : B} {N : Type*} [AddCommGroup N] [Module B N] {y : N} :
    y ∈ powTorsion c N ↔ ∃ n : ℕ, c ^ n • y = 0 := Iff.rfl

end Helper

section Maps

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] (D : ℕ)

/-- The coefficient of `ds`: the `R[s]`-linear map `Ω_{R[s]/k} → R[s]`, `db ↦ ∂b/∂s`. -/
def dsCoeff : Ω[R[X]⁄k] →ₗ[R[X]] R[X] :=
  ((derivative' (R := R)).restrictScalars k).liftKaehlerDifferential

theorem dsCoeff_D (b : R[X]) : dsCoeff k R (KaehlerDifferential.D k R[X] b) = derivative b :=
  Derivation.liftKaehlerDifferential_comp_D _ b

/-- `p ⊗ m ↦ p • (m s^0)`. -/
abbrev polyEquiv (Q : Type u) [AddCommGroup Q] [Module R Q] :
    R[X] ⊗[R] Q ≃ₗ[R[X]] PolynomialModule R Q :=
  PolynomialModule.polynomialTensorProductLEquivPolynomialModule R Q

theorem polyEquiv_tmul (Q : Type u) [AddCommGroup Q] [Module R Q] (p : R[X]) (m : Q) :
    polyEquiv R Q (p ⊗ₜ m) = p • PolynomialModule.single R 0 m := by
  change LinearMap.liftBaseChange R[X] (PolynomialModule.lsingle R 0) (p ⊗ₜ m) = _
  rw [LinearMap.liftBaseChange_tmul]
  rfl

theorem X_pow_smul_single (Q : Type u) [AddCommGroup Q] [Module R Q] (l : ℕ) (m : Q) :
    (X : R[X]) ^ l • PolynomialModule.single R 0 m = PolynomialModule.single R l m := by
  rw [X_pow_eq_monomial, PolynomialModule.monomial_smul_single, add_zero, one_smul]

theorem polyEquiv_symm_single (Q : Type u) [AddCommGroup Q] [Module R Q] (l : ℕ) (m : Q) :
    (polyEquiv R Q).symm (PolynomialModule.single R l m) = ((X : R[X]) ^ l) ⊗ₜ[R] m := by
  rw [LinearEquiv.symm_apply_eq, polyEquiv_tmul, X_pow_smul_single]

/-- The coefficientwise differential: `Ω_{R[s]/k} → R[s] ⊗_R Ω_{R/k}`, `d(r s^l) ↦ s^l ⊗ dr`. -/
def coeffD : Ω[R[X]⁄k] →ₗ[R[X]] R[X] ⊗[R] Ω[R⁄k] :=
  (polyEquiv R Ω[R⁄k]).symm.toLinearMap ∘ₗ
    ((KaehlerDifferential.D k R).mapCoeffs).liftKaehlerDifferential

theorem coeffD_D_monomial (l : ℕ) (r : R) :
    coeffD k R (KaehlerDifferential.D k R[X] (monomial l r)) =
      ((X : R[X]) ^ l) ⊗ₜ[R] KaehlerDifferential.D k R r := by
  rw [coeffD, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.mapCoeffs_monomial]
  exact polyEquiv_symm_single R _ l _

/-- `(db_1, …, db_D) ↦` the wedge of the coefficientwise differentials, a polynomial with
coefficients in `⋀^D Ω_{R/k}`. -/
def gAlt : Ω[R[X]⁄k] [⋀^Fin D]→ₗ[R[X]] PolynomialModule R (⋀[R]^D Ω[R⁄k]) :=
  (((polyEquiv R (⋀[R]^D Ω[R⁄k])).toLinearMap ∘ₗ
    (exteriorPower.baseChangeEquiv R Ω[R⁄k] R[X] D).symm.toLinearMap).compAlternatingMap
      (exteriorPower.ιMulti R[X] D)).compLinearMap (coeffD k R)

theorem gAlt_apply_tmul (v : Fin D → Ω[R[X]⁄k]) (p : Fin D → R[X]) (ω : Fin D → Ω[R⁄k])
    (h : ∀ j, coeffD k R (v j) = p j ⊗ₜ[R] ω j) :
    gAlt k R D v = (∏ j, p j) • PolynomialModule.single R 0 (exteriorPower.ιMulti R D ω) := by
  have e : (fun j => coeffD k R (v j)) = fun j => p j ⊗ₜ[R] ω j := funext h
  change polyEquiv R _ ((exteriorPower.baseChangeEquiv R Ω[R⁄k] R[X] D).symm
    (exteriorPower.ιMulti R[X] D (fun j => coeffD k R (v j)))) = _
  rw [e, exteriorPower.baseChangeEquiv_symm_ιMulti_tmul, polyEquiv_tmul]

/-- The alternating map behind `piMap`. -/
def piAlt : Ω[R[X]⁄k] [⋀^Fin (D + 1)]→ₗ[R[X]] PolynomialModule R (⋀[R]^D Ω[R⁄k]) :=
  AlternatingMap.alternatizeUncurryFin ((dsCoeff k R).smulRight (gAlt k R D))

/-- "The coefficient of `ds`": `⋀^{D+1} Ω_{R[s]/k} → (⋀^D Ω_{R/k})[s]`. -/
def piMap : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] →ₗ[R[X]] PolynomialModule R (⋀[R]^D Ω[R⁄k]) :=
  exteriorPower.alternatingMapLinearEquiv (piAlt k R D)

theorem piMap_ιMulti (v : Fin (D + 1) → Ω[R[X]⁄k]) :
    piMap k R D (exteriorPower.ιMulti R[X] (D + 1) v) =
      ∑ i : Fin (D + 1), (-1 : ℤ) ^ (i : ℕ) •
        (dsCoeff k R (v i) • gAlt k R D (i.removeNth v)) := by
  rw [piMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, piAlt,
    AlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem map_D_C (r : R) :
    KaehlerDifferential.map k k R R[X] (KaehlerDifferential.D k R r) =
      KaehlerDifferential.D k R[X] (C r) :=
  KaehlerDifferential.map_D k k R R[X] r

/-- `⋀^n Ω_{R/k} → ⋀^n Ω_{R[s]/k}`. -/
def wedgeR (n : ℕ) : ⋀[R]^n Ω[R⁄k] →ₗ[R] ⋀[R[X]]^n Ω[R[X]⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    (altComp (exteriorPower.ιMulti R[X] n) (KaehlerDifferential.map k k R R[X]))

theorem wedgeR_ιMulti (n : ℕ) (ω : Fin n → Ω[R⁄k]) :
    wedgeR k R n (exteriorPower.ιMulti R n ω) =
      exteriorPower.ιMulti R[X] n (fun j => KaehlerDifferential.map k k R R[X] (ω j)) := by
  rw [wedgeR, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- `⋀^n Ω_{R/k} → ⋀^{n+1} Ω_{R[s]/k}`, `ω ↦ v₀ ∧ ω`. -/
def wedgeR1 (v₀ : Ω[R[X]⁄k]) (n : ℕ) : ⋀[R]^n Ω[R⁄k] →ₗ[R] ⋀[R[X]]^(n + 1) Ω[R[X]⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    (altComp ((exteriorPower.ιMulti R[X] (n + 1)).curryLeft v₀)
      (KaehlerDifferential.map k k R R[X]))

theorem wedgeR1_ιMulti (v₀ : Ω[R[X]⁄k]) (n : ℕ) (ω : Fin n → Ω[R⁄k]) :
    wedgeR1 k R v₀ n (exteriorPower.ιMulti R n ω) =
      exteriorPower.ιMulti R[X] (n + 1)
        (Fin.cons v₀ fun j => KaehlerDifferential.map k k R R[X] (ω j)) := by
  rw [wedgeR1, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- `ω s^a ↦ s^a • ds ∧ ω`: `(⋀^D Ω_{R/k})[s] → ⋀^{D+1} Ω_{R[s]/k}`. -/
def iotaMap : PolynomialModule R (⋀[R]^D Ω[R⁄k]) →ₗ[R[X]] ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] :=
  (wedgeR1 k R (KaehlerDifferential.D k R[X] X) D).liftBaseChange R[X] ∘ₗ
    (polyEquiv R (⋀[R]^D Ω[R⁄k])).symm.toLinearMap

theorem iotaMap_single (a : ℕ) (q : ⋀[R]^D Ω[R⁄k]) :
    iotaMap k R D (PolynomialModule.single R a q) =
      (X : R[X]) ^ a • wedgeR1 k R (KaehlerDifferential.D k R[X] X) D q := by
  change LinearMap.liftBaseChange R[X] (wedgeR1 k R (KaehlerDifferential.D k R[X] X) D)
    ((polyEquiv R (⋀[R]^D Ω[R⁄k])).symm (PolynomialModule.single R a q)) = _
  rw [polyEquiv_symm_single, LinearMap.liftBaseChange_tmul]

theorem dsCoeff_map (ω : Ω[R⁄k]) :
    dsCoeff k R (KaehlerDifferential.map k k R R[X] ω) = 0 := by
  have h : (dsCoeff k R).restrictScalars R ∘ₗ KaehlerDifferential.map k k R R[X] = 0 :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun r => by
      change dsCoeff k R (KaehlerDifferential.map k k R R[X] (KaehlerDifferential.D k R r)) = 0
      rw [map_D_C, dsCoeff_D, derivative_C])
  exact LinearMap.congr_fun h ω

theorem coeffD_map (ω : Ω[R⁄k]) :
    coeffD k R (KaehlerDifferential.map k k R R[X] ω) = (1 : R[X]) ⊗ₜ[R] ω := by
  have h : (coeffD k R).restrictScalars R ∘ₗ KaehlerDifferential.map k k R R[X] =
      TensorProduct.mk R R[X] Ω[R⁄k] 1 :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun r => by
      change coeffD k R (KaehlerDifferential.map k k R R[X] (KaehlerDifferential.D k R r)) =
        (1 : R[X]) ⊗ₜ[R] KaehlerDifferential.D k R r
      rw [map_D_C, ← monomial_zero_left, coeffD_D_monomial, pow_zero])
  exact LinearMap.congr_fun h ω

theorem piMap_wedgeR1 (q : ⋀[R]^D Ω[R⁄k]) :
    piMap k R D (wedgeR1 k R (KaehlerDifferential.D k R[X] X) D q) =
      PolynomialModule.single R 0 q := by
  have h : (piMap k R D).restrictScalars R ∘ₗ wedgeR1 k R (KaehlerDifferential.D k R[X] X) D =
      PolynomialModule.lsingle R 0 := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun ω => ?_
    change piMap k R D (wedgeR1 k R _ D (exteriorPower.ιMulti R D ω)) =
      PolynomialModule.single R 0 (exteriorPower.ιMulti R D ω)
    rw [wedgeR1_ιMulti, piMap_ιMulti, Fin.sum_univ_succ]
    have h0 : (0 : Fin (D + 1)).removeNth (Fin.cons (KaehlerDifferential.D k R[X] X)
        fun j => KaehlerDifferential.map k k R R[X] (ω j) : Fin (D + 1) → Ω[R[X]⁄k]) =
        fun j => KaehlerDifferential.map k k R R[X] (ω j) := by
      funext j
      simp [Fin.removeNth]
    have h1 : ∀ i : Fin D, (-1 : ℤ) ^ ((i.succ : Fin (D + 1)) : ℕ) •
        (dsCoeff k R ((Fin.cons (KaehlerDifferential.D k R[X] X)
          fun j => KaehlerDifferential.map k k R R[X] (ω j) : Fin (D + 1) → Ω[R[X]⁄k]) i.succ) •
          gAlt k R D (i.succ.removeNth (Fin.cons (KaehlerDifferential.D k R[X] X)
            fun j => KaehlerDifferential.map k k R R[X] (ω j) : Fin (D + 1) → Ω[R[X]⁄k]))) = 0 := by
      intro i
      rw [Fin.cons_succ, dsCoeff_map, zero_smul, smul_zero]
    rw [Finset.sum_eq_zero fun i _ => h1 i, add_zero, Fin.val_zero, pow_zero, one_smul,
      Fin.cons_zero, dsCoeff_D, derivative_X, one_smul, h0,
      gAlt_apply_tmul k R D _ (fun _ => 1) ω (fun j => coeffD_map k R (ω j)),
      Finset.prod_const_one, one_smul]
  exact LinearMap.congr_fun h q

theorem piMap_iotaMap (t : PolynomialModule R (⋀[R]^D Ω[R⁄k])) :
    piMap k R D (iotaMap k R D t) = t := by
  refine PolynomialModule.induction_linear t ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro p q hp hq
    rw [map_add, map_add, hp, hq]
  · intro a q
    rw [iotaMap_single, map_smul, piMap_wedgeR1, X_pow_smul_single]

theorem span_D_gens : Submodule.span R[X] (insert (KaehlerDifferential.D k R[X] X)
    (Set.range fun r : R => KaehlerDifferential.D k R[X] (C r))) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    exact add_mem (Submodule.smul_mem _ _ (nsmul_mem (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert _ _))) _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a, rfl⟩)))

/-- `⋀^{n+1} Ω_{R[s]/k}` is generated by the `ds ∧ dr_1 ∧ … ∧ dr_n` and the
`dr_0 ∧ … ∧ dr_n`, `r_i ∈ R`. -/
theorem span_ιMulti_gens (n : ℕ) :
    Submodule.span R[X]
      ({y | ∃ r : Fin n → R, y = exteriorPower.ιMulti R[X] (n + 1)
          (Fin.cons (KaehlerDifferential.D k R[X] X)
            fun j => KaehlerDifferential.D k R[X] (C (r j)))} ∪
        {y | ∃ r : Fin (n + 1) → R, y = exteriorPower.ιMulti R[X] (n + 1)
          (fun j => KaehlerDifferential.D k R[X] (C (r j)))}) = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span R[X] (n + 1) _ (span_D_gens k R),
    Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ∀ j, v j = KaehlerDifferential.D k R[X] X ∨
      ∃ r : R, KaehlerDifferential.D k R[X] (C r) = v j := fun j => hv ⟨j, rfl⟩
  by_cases h1 : ∃ i, v i = KaehlerDifferential.D k R[X] X
  · obtain ⟨i, hi⟩ := h1
    by_cases h2 : ∃ j, j ≠ i ∧ v j = KaehlerDifferential.D k R[X] X
    · obtain ⟨j, hj, hvj⟩ := h2
      rw [SetLike.mem_coe,
        (exteriorPower.ιMulti R[X] (n + 1)).map_eq_zero_of_eq v (hvj.trans hi.symm) hj]
      exact zero_mem _
    · have h3 : ∀ j : Fin n, ∃ r : R, KaehlerDifferential.D k R[X] (C r) = v (i.succAbove j) :=
        fun j => (hv' _).resolve_left fun h => h2 ⟨_, Fin.succAbove_ne i j, h⟩
      choose r hr using h3
      have e2 : i.removeNth v = fun j => KaehlerDifferential.D k R[X] (C (r j)) :=
        funext fun j => (hr j).symm
      have e : v = i.insertNth (KaehlerDifferential.D k R[X] X)
          (fun j => KaehlerDifferential.D k R[X] (C (r j))) := by
        rw [← e2, ← hi, Fin.insertNth_self_removeNth]
      rw [SetLike.mem_coe, e, AlternatingMap.map_insertNth]
      exact zsmul_mem (Submodule.subset_span (Or.inl ⟨r, rfl⟩)) _
  · have h3 : ∀ j, ∃ r : R, KaehlerDifferential.D k R[X] (C r) = v j :=
      fun j => (hv' j).resolve_left fun h => h1 ⟨j, h⟩
    choose r hr using h3
    have e : v = fun j => KaehlerDifferential.D k R[X] (C (r j)) := funext fun j => (hr j).symm
    rw [e]
    exact Submodule.subset_span (Or.inr ⟨r, rfl⟩)

end Maps

section Torsion

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

theorem map_mem_powTorsion {Q N : Type*} [AddCommGroup Q] [Module R Q] [AddCommGroup N]
    [Module R[X] N] [Module R N] [IsScalarTower R R[X] N] (L : Q →ₗ[R] N) (c : R) (q : Q)
    (h : ∃ n : ℕ, c ^ n • q = 0) : L q ∈ powTorsion (C c) N := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← C_pow, C_eq_algebraMap, algebraMap_smul, ← map_smul, hn, map_zero]⟩

/-- `⋀^{D+2} Ω_{R[s]/k}` is killed by powers of the `f j` if `⋀^{D+1} Ω_{R/k}` is. -/
theorem kaehlerTopTorsion_poly {J : Type} (f : J → R) (D : ℕ)
    (h : Spec.KaehlerTopTorsion k (D + 1) f) :
    Spec.KaehlerTopTorsion k (D + 2) (fun j => C (f j)) := by
  intro j y
  have hW : powTorsion (C (f j)) (⋀[R[X]]^(D + 2) Ω[R[X]⁄k]) = ⊤ := by
    rw [eq_top_iff, ← span_ιMulti_gens k R (D + 1), Submodule.span_le]
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have e : exteriorPower.ιMulti R[X] (D + 1 + 1)
          (Fin.cons (KaehlerDifferential.D k R[X] X)
            fun j => KaehlerDifferential.D k R[X] (C (r j))) =
          wedgeR1 k R (KaehlerDifferential.D k R[X] X) (D + 1)
            (exteriorPower.ιMulti R (D + 1) fun j => KaehlerDifferential.D k R (r j)) := by
        rw [wedgeR1_ιMulti]
        simp only [map_D_C]
      rw [SetLike.mem_coe, e]
      exact map_mem_powTorsion _ _ _ (h j _)
    · have e : exteriorPower.ιMulti R[X] (D + 1 + 1)
          (fun j => KaehlerDifferential.D k R[X] (C (r j))) =
          wedgeR1 k R (KaehlerDifferential.D k R[X] (C (r 0))) (D + 1)
            (exteriorPower.ιMulti R (D + 1) fun j => KaehlerDifferential.D k R (r j.succ)) := by
        rw [wedgeR1_ιMulti]
        simp only [map_D_C]
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [Fin.cons_zero]
        · rw [Fin.cons_succ]
      rw [SetLike.mem_coe, e]
      exact map_mem_powTorsion _ _ _ (h j _)
  have hy : y ∈ powTorsion (C (f j)) (⋀[R[X]]^(D + 2) Ω[R[X]⁄k]) := by
    rw [hW]
    trivial
  exact hy

/-- `y - ι(π y)` is killed by powers of the `f j` if `⋀^{D+1} Ω_{R/k}` is. -/
theorem sub_iotaMap_piMap_torsion {J : Type} (f : J → R) (D : ℕ)
    (h : Spec.KaehlerTopTorsion k (D + 1) f) (j : J) (y : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k]) :
    ∃ n : ℕ, C (f j) ^ n • (y - iotaMap k R D (piMap k R D y)) = 0 := by
  let E : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] →ₗ[R[X]] ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] :=
    LinearMap.id - iotaMap k R D ∘ₗ piMap k R D
  have hW : (powTorsion (C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])).comap E = ⊤ := by
    rw [eq_top_iff, ← span_ιMulti_gens k R D, Submodule.span_le]
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have e : exteriorPower.ιMulti R[X] (D + 1)
          (Fin.cons (KaehlerDifferential.D k R[X] X)
            fun j => KaehlerDifferential.D k R[X] (C (r j))) =
          iotaMap k R D (PolynomialModule.single R 0
            (exteriorPower.ιMulti R D fun j => KaehlerDifferential.D k R (r j))) := by
        rw [iotaMap_single, pow_zero, one_smul, wedgeR1_ιMulti]
        simp only [map_D_C]
      have key : ∀ t, iotaMap k R D t ∈
          (powTorsion (C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])).comap E := fun t => by
        change iotaMap k R D t - iotaMap k R D (piMap k R D (iotaMap k R D t)) ∈
          powTorsion (C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])
        rw [piMap_iotaMap, sub_self]
        exact zero_mem _
      rw [SetLike.mem_coe, e]
      exact key _
    · have e : exteriorPower.ιMulti R[X] (D + 1)
          (fun j => KaehlerDifferential.D k R[X] (C (r j))) =
          wedgeR k R (D + 1)
            (exteriorPower.ιMulti R (D + 1) fun j => KaehlerDifferential.D k R (r j)) := by
        rw [wedgeR_ιMulti]
        simp only [map_D_C]
      obtain ⟨n, hn⟩ := map_mem_powTorsion (wedgeR k R (D + 1)) (f j) _ (h j
        (exteriorPower.ιMulti R (D + 1) fun j => KaehlerDifferential.D k R (r j)))
      rw [SetLike.mem_coe, e]
      exact ⟨n, by rw [← map_smul, hn, map_zero]⟩
  have hy : y ∈ (powTorsion (C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])).comap E := by
    rw [hW]
    trivial
  exact hy

end Torsion

section Coeff

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] (D : ℕ)

/-- The coefficient of `s^a`. -/
def coeffL (Q : Type u) [AddCommGroup Q] [Module R Q] (a : ℕ) : PolynomialModule R Q →ₗ[R] Q where
  toFun t := t.coeff a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeffL_single (Q : Type u) [AddCommGroup Q] [Module R Q] (a n : ℕ) (x : Q) :
    coeffL R Q a (PolynomialModule.single R n x) = if n = a then x else 0 := by
  change (Finsupp.single n x : ℕ →₀ Q) a = _
  rw [Finsupp.single_apply]

/-- `π_a`: the coefficient of `s^a ds`, `⋀^{D+1} Ω_{R[s]/k} → ⋀^D Ω_{R/k}`. -/
def coeffMap (a : ℕ) : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] →ₗ[R] ⋀[R]^D Ω[R⁄k] :=
  coeffL R (⋀[R]^D Ω[R⁄k]) a ∘ₗ (piMap k R D).restrictScalars R

/-- `ι_a`: `ω ↦ s^a • ds ∧ ω`, `⋀^D Ω_{R/k} → ⋀^{D+1} Ω_{R[s]/k}`. -/
def monoMap (a : ℕ) : ⋀[R]^D Ω[R⁄k] →ₗ[R] ⋀[R[X]]^(D + 1) Ω[R[X]⁄k] :=
  (iotaMap k R D).restrictScalars R ∘ₗ PolynomialModule.lsingle R a

theorem coeffMap_apply (a : ℕ) (y : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k]) :
    coeffMap k R D a y = coeffL R _ a (piMap k R D y) := rfl

theorem monoMap_apply (a : ℕ) (q : ⋀[R]^D Ω[R⁄k]) :
    monoMap k R D a q = iotaMap k R D (PolynomialModule.single R a q) := rfl

theorem coeffMap_monoMap (a : ℕ) (q : ⋀[R]^D Ω[R⁄k]) :
    coeffMap k R D a (monoMap k R D a q) = q := by
  rw [coeffMap_apply, monoMap_apply, piMap_iotaMap, coeffL_single, ite_eq_left rfl]

theorem sum_single_coeffL (Q : Type u) [AddCommGroup Q] [Module R Q] (t : PolynomialModule R Q) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      ∑ a ∈ Finset.range M, PolynomialModule.single R a (coeffL R Q a t) = t := by
  refine PolynomialModule.induction_linear t ⟨0, fun M _ => ?_⟩ ?_ ?_
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_zero, PolynomialModule.single_zero]
  · rintro p q ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun M hM => ?_⟩
    have e : ∀ a ∈ Finset.range M, PolynomialModule.single R a (coeffL R Q a (p + q)) =
        PolynomialModule.single R a (coeffL R Q a p) +
          PolynomialModule.single R a (coeffL R Q a q) := fun a _ => by
      rw [map_add, PolynomialModule.single_add]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hN M (le_trans (le_max_left _ _) hM),
      hN' M (le_trans (le_max_right _ _) hM)]
  · intro n x
    refine ⟨n + 1, fun M hM => ?_⟩
    rw [Finset.sum_eq_single n]
    · rw [coeffL_single, ite_eq_left rfl]
    · intro a _ ha
      rw [coeffL_single, ite_eq_right (Ne.symm ha), PolynomialModule.single_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

theorem sum_monoMap_coeffMap (y : ⋀[R[X]]^(D + 1) Ω[R[X]⁄k]) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      ∑ a ∈ Finset.range M, monoMap k R D a (coeffMap k R D a y) =
        iotaMap k R D (piMap k R D y) := by
  obtain ⟨N, hN⟩ := sum_single_coeffL R _ (piMap k R D y)
  refine ⟨N, fun M hM => ?_⟩
  have e : ∀ a ∈ Finset.range M, monoMap k R D a (coeffMap k R D a y) =
      iotaMap k R D (PolynomialModule.single R a (coeffL R _ a (piMap k R D y))) :=
    fun a _ => rfl
  rw [Finset.sum_congr rfl e, ← map_sum, hN M hM]

end Coeff

end

end QHKernels.RationalOmega3

end
