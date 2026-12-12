module

/-
TopForms/StepRoot/StepKPsiEuler.lean — the Euler derivation `T d/dT` of `A′ = weightedReesAdjoin 𝒜 1`
and the evaluation `T ↦ 1`; the map `ψτ` of `Spec.ReesOmegaPsiDegreeZero` and its injectivity.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepKPsiMap
public import QHKernels.TopForms.StepRoot.StepKModel

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3

universe u

noncomputable section

section Euler

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]

/-- `T d/dT` on `A[T;T⁻¹]`. -/
def eulerL : A[T;T⁻¹] →ₗ[k] A[T;T⁻¹] :=
  (Finsupp.lsum k (fun m : ℤ => m • (AddMonoidAlgebra.lsingle m : A →ₗ[k] A[T;T⁻¹]))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem eulerL_apply (z : A[T;T⁻¹]) :
    eulerL (k := k) z = z.coeff.sum (fun m a => m • (C a * T m : A[T;T⁻¹])) := by
  simp only [← single_eq_C_mul_T]
  rfl

theorem eulerL_C_mul_T (a : A) (n : ℤ) :
    eulerL (k := k) (C a * T n) = n • (C a * T n : A[T;T⁻¹]) := by
  rw [eulerL_apply, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index]
  · rw [single_eq_C_mul_T]
  · simp

theorem eulerL_mul (x y : A[T;T⁻¹]) :
    eulerL (k := k) (x * y) = x * eulerL (k := k) y + y * eulerL (k := k) x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add]; ring
  | C_mul_T m a =>
    induction y using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]; ring
    | C_mul_T n b =>
      have e : (C a * T m : A[T;T⁻¹]) * (C b * T n) = C (a * b) * T (m + n) := by
        rw [T_add, map_mul]; ring
      rw [e, eulerL_C_mul_T, eulerL_C_mul_T, eulerL_C_mul_T, ← e]
      simp only [zsmul_eq_mul]
      push_cast
      ring

end Euler

section Rees

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
  (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

theorem eulerL_mem {z : A[T;T⁻¹]} (hz : z ∈ weightedReesAdjoin 𝒜 1) :
    eulerL (k := k) z ∈ weightedReesAdjoin 𝒜 1 := by
  rw [eulerL_apply, Finsupp.sum]
  exact sum_mem fun m _ => zsmul_mem ((mem_reesI 𝒜).mp (coeff_mem_reesI 𝒜 hz m)) _

/-- `T d/dT` on `A′`, as a linear map. -/
def eulerLin : weightedReesAdjoin 𝒜 1 →ₗ[k] weightedReesAdjoin 𝒜 1 where
  toFun z := ⟨eulerL (k := k) z, eulerL_mem 𝒜 z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

/-- `T d/dT` on `A′`. -/
def reesEuler : Derivation k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin 𝒜 1) :=
  Derivation.mk' (eulerLin 𝒜) (fun a b => Subtype.ext (by
    change eulerL (k := k) ((a : A[T;T⁻¹]) * (b : A[T;T⁻¹])) =
      (a : A[T;T⁻¹]) * eulerL (k := k) (b : A[T;T⁻¹]) +
        (b : A[T;T⁻¹]) * eulerL (k := k) (a : A[T;T⁻¹])
    exact eulerL_mul _ _))

theorem reesEuler_coe (z : weightedReesAdjoin 𝒜 1) :
    ((reesEuler 𝒜 z : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = eulerL (k := k) z := rfl

/-- The linear form `dz ↦ T dz/dT` on `Ω_{A′/k}`. -/
def eulerForm : Ω[weightedReesAdjoin 𝒜 1⁄k] →ₗ[weightedReesAdjoin 𝒜 1] weightedReesAdjoin 𝒜 1 :=
  (reesEuler 𝒜).liftKaehlerDifferential

theorem eulerForm_D (z : weightedReesAdjoin 𝒜 1) :
    eulerForm 𝒜 (D k _ z) = reesEuler 𝒜 z :=
  Derivation.liftKaehlerDifferential_comp_D _ _

theorem eulerForm_reesC (a : A) : eulerForm 𝒜 (D k _ (reesC 𝒜 a)) = 0 := by
  rw [eulerForm_D]
  refine Subtype.ext ?_
  rw [reesEuler_coe, reesC_coe]
  have h := eulerL_C_mul_T (k := k) a 0
  simpa using h

theorem eulerForm_tau (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1)) :
    eulerForm 𝒜 (D k _ τ) = -τ := by
  rw [eulerForm_D]
  refine Subtype.ext ?_
  rw [reesEuler_coe, hτ]
  have h := eulerL_C_mul_T (k := k) (1 : A) (-1)
  simpa [hτ] using h

/-- `T ↦ 1`: `A′ → A`. -/
def reesEv : weightedReesAdjoin 𝒜 1 →+* A :=
  (LaurentPolynomial.eval₂ (RingHom.id A) 1).comp (weightedReesAdjoin 𝒜 1).val.toRingHom

omit [GradedAlgebra 𝒜] in
theorem reesEv_apply (z : weightedReesAdjoin 𝒜 1) :
    reesEv 𝒜 z = LaurentPolynomial.eval₂ (RingHom.id A) 1 (z : A[T;T⁻¹]) := rfl

theorem reesEv_reesC (a : A) : reesEv 𝒜 (reesC 𝒜 a) = a := by
  rw [reesEv_apply, reesC_coe, eval₂_C, RingHom.id_apply]

theorem reesEv_algebraMap (c : k) :
    reesEv 𝒜 (algebraMap k (weightedReesAdjoin 𝒜 1) c) = algebraMap k A c :=
  reesEv_reesC 𝒜 (algebraMap k A c)

omit [GradedAlgebra 𝒜] in
theorem reesEv_tau (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1)) :
    reesEv 𝒜 τ = 1 := by
  rw [reesEv_apply, hτ, eval₂_T]
  simp

/-- `ψτ = (·) ∧ dτ : ⋀^d Ω_{A/k} → ⋀^{d+1} Ω_{A′/k}`. -/
def reesPsi (τ : weightedReesAdjoin 𝒜 1) (d : ℕ) :
    ⋀[A]^d Ω[A⁄k] →+ ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k] :=
  letI : Algebra A (weightedReesAdjoin 𝒜 1) := (reesC 𝒜).toAlgebra
  haveI : IsScalarTower k A (weightedReesAdjoin 𝒜 1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  psiT k τ d

theorem reesPsi_smul (τ : weightedReesAdjoin 𝒜 1) (d : ℕ) (c : A) (η : ⋀[A]^d Ω[A⁄k]) :
    reesPsi 𝒜 τ d (c • η) = reesC 𝒜 c • reesPsi 𝒜 τ d η := by
  let : Algebra A (weightedReesAdjoin 𝒜 1) := (reesC 𝒜).toAlgebra
  have : IsScalarTower k A (weightedReesAdjoin 𝒜 1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact psiT_smul k τ d c η

theorem reesPsi_smul_ιMulti (τ : weightedReesAdjoin 𝒜 1) (d : ℕ) (a : A) (b : Fin d → A) :
    reesPsi 𝒜 τ d (a • exteriorPower.ιMulti A d (fun j => D k A (b j))) =
      reesC 𝒜 a • exteriorPower.ιMulti (weightedReesAdjoin 𝒜 1) (d + 1) (fun j =>
        D k (weightedReesAdjoin 𝒜 1) (Fin.lastCases τ (fun i => reesC 𝒜 (b i)) j)) := by
  let : Algebra A (weightedReesAdjoin 𝒜 1) := (reesC 𝒜).toAlgebra
  have : IsScalarTower k A (weightedReesAdjoin 𝒜 1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact psiT_smul_ιMulti k τ d a b

theorem reesPsi_injective (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1)) (d : ℕ) :
    Function.Injective (reesPsi 𝒜 τ d) := by
  let : Algebra A (weightedReesAdjoin 𝒜 1) := (reesC 𝒜).toAlgebra
  have : IsScalarTower k A (weightedReesAdjoin 𝒜 1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (weightedReesAdjoin 𝒜 1) A := (reesEv 𝒜).toAlgebra
  have : IsScalarTower k (weightedReesAdjoin 𝒜 1) A :=
    IsScalarTower.of_algebraMap_eq fun c => (reesEv_algebraMap 𝒜 c).symm
  refine psiT_injective k (reesEv_reesC 𝒜) (eulerForm 𝒜) (eulerForm_reesC 𝒜) τ ?_ d
  rw [eulerForm_tau 𝒜 τ hτ]
  change IsUnit (reesEv 𝒜 (-τ))
  rw [map_neg, reesEv_tau 𝒜 τ hτ]
  exact isUnit_one.neg

theorem reesPsi_mem (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1)) (d : ℕ)
    (η : ⋀[A]^d Ω[A⁄k]) :
    reesPsi 𝒜 τ d η ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) (-1) := by
  induction η using top_induction k d with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
  | hgen a b =>
    rw [reesPsi_smul_ιMulti]
    refine AddSubgroup.subset_closure ⟨0, reesC 𝒜 a, Fin.lastCases (-1) (fun _ => 0), _,
      (mem_reesTPiece 𝒜).mpr ⟨a, by simp [reesC_coe]⟩, fun j => ?_, ?_, rfl⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.lastCases_last]
        exact (mem_reesTPiece 𝒜).mpr ⟨1, by simp [hτ]⟩
      · simp only [Fin.lastCases_castSucc]
        exact (mem_reesTPiece 𝒜).mpr ⟨b i, by simp [reesC_coe]⟩
    · rw [Fin.sum_univ_castSucc]
      simp

end Rees

end

end QHKernels.RationalOmega4

end
