module

/-
Witness/CechGeneral.lean — non-vacuity witnesses for the statements of Spec/CechGeneral.lean and
for `CechTupleIffAlternating` of Spec/CechCompare.lean.
Instance: the Čech complex of `ℤ` on the elements `2, 3, 5`, inside `ℚ`
(`cechA cechX3 σ = ℤ[1/∏_{i ∈ σ} x i]`, Witness/CechGeneralLib.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CechGeneralLib
public import QHKernels.Spec.CechCompare
public import QHKernels.Foundations.CechRees.GeneralRadical
public import QHKernels.Foundations.CechRees.GeneralFlat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.NumDen

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-- Witness for `Spec.LocCechExactIffAmb`: `R = M = ℤ`, `x = (2, 3, 5)`, `G σ = ⊤`, `K = K′ = ℚ`,
`U` = everything, `φ σ : ℤ[1/x_σ] → ℚ` the embedding, `ψ = id`, `S σ = ℤ[1/x_σ] ⊆ ℚ`. -/
theorem locCechExactIffAmb :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (J : Type) (_ : LinearOrder J) (x : J → R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
      (K : Type) (_ : AddCommGroup K) (K' : Type) (_ : AddCommGroup K') (U : Finset J)
      (φ : ∀ σ : Finset J, LocCechObj x M σ →+ K') (ψ : K →+ K') (S : Finset J → AddSubgroup K)
      (_ : ∀ σ, σ ⊆ U → Function.Injective (φ σ))
      (_ : ∀ σ τ : Finset J, σ ⊆ τ → τ ⊆ U → ∀ z, φ τ (locCechRes x M σ τ z) = φ σ z)
      (_ : ∀ σ : Finset J, ¬ σ ⊆ U → ∀ z : LocCechObj x M σ, z = 0)
      (_ : Function.Injective ψ)
      (_ : ∀ σ, σ ⊆ U → (G σ).map (φ σ) = (S σ).map ψ) (_ : ℕ), True) :=
  ⟨⟨ℤ, inferInstance, Fin 3, inferInstance, cechX3, ℤ, inferInstance, inferInstance,
    fun _ => ⊤, ℚ, inferInstance, ℚ, inferInstance, Finset.univ, cechLocPhi,
    AddMonoidHom.id ℚ, cechA cechX3,
    fun σ _ => cechLocPhi_injective σ,
    fun _ _ h _ z => cechLocPhi_res h z,
    fun σ h => absurd (Finset.subset_univ σ) h,
    fun _ _ h => h,
    fun σ _ => (cechLocPhi_map σ).trans (AddSubgroup.map_id _).symm,
    1, trivial⟩⟩

/-- For every prime `q` of `ℤ`, `2 ∉ q` or `3 ∉ q`. -/
theorem cechPrime_not_mem (q : Ideal ℤ) (hq : q.IsPrime) : (2 : ℤ) ∉ q ∨ (3 : ℤ) ∉ q := by
  by_contra h
  push Not at h
  refine hq.ne_top ((Ideal.eq_top_iff_one q).mpr ?_)
  have : (1 : ℤ) = 3 - 2 := by norm_num
  rw [this]
  exact sub_mem h.2 h.1

/-- Witness for `Spec.AmbCechExactOfLocal`: `R₀ = ℤ`, `K = ℚ`, the family `ℤ[1/x_σ]` for
`x = (2, 3, 5)`, `U` = everything, `p = 1`; for a prime `q` the element `u` is `2` or `3`. -/
theorem ambCechExactOfLocal :
    Nonempty (Σ' (R₀ : Type) (_ : CommRing R₀) (K : Type) (_ : AddCommGroup K) (_ : Module R₀ K)
      (J : Type) (_ : LinearOrder J) (U : Finset J) (A : Finset J → AddSubgroup K) (p : ℕ)
      (_ : ∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ)
      (_ : ∀ q : Ideal R₀, q.IsPrime → ∃ u : R₀, u ∉ q ∧
        ∀ c : Finset J → K, (∀ σ, c σ ∈ A σ) → (∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c σ = 0) →
          (∀ τ, τ ⊆ U → ambCechD c τ = 0) →
          ∃ (m : ℕ) (b : Finset J → K), (∀ σ, b σ ∈ A σ) ∧
            (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
            ∀ τ, τ ⊆ U → ambCechD b τ = u ^ m • c τ), True) := by
  refine ⟨⟨ℤ, inferInstance, ℚ, inferInstance, inferInstance, Fin 3, inferInstance, Finset.univ,
    cechA cechX3, 1, cechA_smul_mem cechX3, fun q hq => ?_, trivial⟩⟩
  rcases cechPrime_not_mem q hq with h | h
  · exact ⟨2, h, CechRees.ambCechUnitHomotopy.{0, 0} ℤ ℚ (Fin 3) Finset.univ (cechA cechX3) 1 0 2
      (Finset.mem_univ _) (cechA_smul_mem cechX3)
      (fun _ _ hi _ hz => cechA_pow_smul cechX3 hi hz)⟩
  · exact ⟨3, h, CechRees.ambCechUnitHomotopy.{0, 0} ℤ ℚ (Fin 3) Finset.univ (cechA cechX3) 1 1 3
      (Finset.mem_univ _) (cechA_smul_mem cechX3)
      (fun _ _ hi _ hz => cechA_pow_smul cechX3 hi hz)⟩

/-- Witness for `Spec.AmbCechUnitHomotopy`: `R₀ = ℤ`, `K = ℚ`, the family `ℤ[1/x_σ]` for
`x = (2, 3, 5)`, `U` = everything, `p = 1`, `i = 0`, `u = 2`, and the non-zero cocycle
`cechCocycle` (value `1` on the one-element sets). -/
theorem ambCechUnitHomotopy :
    Nonempty (Σ' (R₀ : Type) (_ : CommRing R₀) (K : Type) (_ : AddCommGroup K) (_ : Module R₀ K)
      (J : Type) (_ : LinearOrder J) (_ : Fintype J) (U : Finset J)
      (A : Finset J → AddSubgroup K) (p : ℕ) (i : J) (u : R₀) (_ : i ∈ U)
      (_ : ∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ)
      (_ : ∀ σ : Finset J, σ ⊆ U → i ∉ σ → ∀ z ∈ A (insert i σ), ∃ k : ℕ, u ^ k • z ∈ A σ)
      (c : Finset J → K) (_ : ∀ σ, c σ ∈ A σ)
      (_ : ∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c σ = 0)
      (_ : ∀ τ, τ ⊆ U → ambCechD c τ = 0), True) :=
  ⟨⟨ℤ, inferInstance, ℚ, inferInstance, inferInstance, Fin 3, inferInstance, inferInstance,
    Finset.univ, cechA cechX3, 1, 0, 2, Finset.mem_univ _, cechA_smul_mem cechX3,
    fun _ _ hi _ hz => cechA_pow_smul cechX3 hi hz,
    cechCocycle, cechCocycle_mem,
    fun σ h => cechCocycle_eq_zero σ fun h1 => h ⟨Finset.subset_univ σ, h1⟩,
    fun τ _ => cechCocycle_closed τ, trivial⟩⟩

/-- Witness for `Spec.AmbCechExactOfUnitIdeal`: `R₀ = ℤ`, `K = ℚ`, the family `ℤ[1/x_σ]` for
`u = x = (2, 3, 5)`, `U` = everything, `p = 2`. -/
theorem ambCechExactOfUnitIdeal :
    Nonempty (Σ' (R₀ : Type) (_ : CommRing R₀) (K : Type) (_ : AddCommGroup K) (_ : Module R₀ K)
      (J : Type) (_ : LinearOrder J) (_ : Fintype J) (U : Finset J)
      (A : Finset J → AddSubgroup K) (u : J → R₀)
      (_ : ∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ)
      (_ : Ideal.span (u '' (U : Set J)) = ⊤)
      (_ : ∀ i ∈ U, ∀ σ : Finset J, σ ⊆ U → i ∉ σ → ∀ z ∈ A (insert i σ),
        ∃ k : ℕ, u i ^ k • z ∈ A σ) (_ : ℕ), True) :=
  ⟨⟨ℤ, inferInstance, ℚ, inferInstance, inferInstance, Fin 3, inferInstance, inferInstance,
    Finset.univ, cechA cechX3, cechX3, cechA_smul_mem cechX3,
    cechX3_span (Finset.mem_univ _) (Finset.mem_univ _),
    fun _ _ _ _ hi _ hz => cechA_pow_smul cechX3 hi hz, 2, trivial⟩⟩

/-- Witness for `Spec.AmbCechInsert`: `K = ℚ`, the family `ℤ[1/x_σ]` for `x = (2, 3, 5)`,
`U = {0, 1}` (the elements `2, 3`), `j₀ = 2` (the element `5`), `p = 2`. -/
theorem ambCechInsert :
    Nonempty (Σ' (K : Type) (_ : AddCommGroup K) (J : Type) (_ : LinearOrder J) (U : Finset J)
      (A : Finset J → AddSubgroup K) (j₀ : J) (p : ℕ) (_ : j₀ ∉ U)
      (_ : ∀ ρ : Finset J, ρ ⊆ U → A ρ ≤ A (insert j₀ ρ))
      (_ : AmbCechExactOn U A p)
      (_ : ∀ q : ℕ, q + 1 = p → AmbCechExactOn U (fun ρ => A (insert j₀ ρ)) q), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, inferInstance, cechU2, cechA cechX3, 2, 2, cechU2_not_mem,
    fun _ _ => cechA_mono cechX3 (Finset.subset_insert _ _),
    cechA_exact (by decide) (by decide) 2,
    fun q _ => cechA_exact_shift q, trivial⟩⟩

/-- Witness for `Spec.AmbCechErase`: the same instance as for `ambCechInsert`. -/
theorem ambCechErase :
    Nonempty (Σ' (K : Type) (_ : AddCommGroup K) (J : Type) (_ : LinearOrder J) (U : Finset J)
      (A : Finset J → AddSubgroup K) (j₀ : J) (p : ℕ) (_ : j₀ ∉ U)
      (_ : ∀ ρ : Finset J, ρ ⊆ U → A ρ ≤ A (insert j₀ ρ))
      (_ : AmbCechExactOn (insert j₀ U) A p)
      (_ : AmbCechExactOn U (fun ρ => A (insert j₀ ρ)) p), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, inferInstance, cechU2, cechA cechX3, 2, 2, cechU2_not_mem,
    fun _ _ => cechA_mono cechX3 (Finset.subset_insert _ _),
    cechA_exact (by decide) (by decide) 2,
    cechA_exact_shift 2, trivial⟩⟩

/-- The elements `u i = x i / 5` of `ℤ[1/5]`: `2/5 + 3/5 = 1`. -/
def cechU5 : Fin 3 → ℚ := fun i => (cechX3 i : ℚ) / ((5 : ℤ) : ℚ)

theorem cechU5_mem (i : Fin 3) : cechU5 i ∈ cechA cechX3 {2} := by
  have e : (∏ j ∈ ({2} : Finset (Fin 3)), cechX3 j) = 5 := by simp [cechX3]
  unfold cechA
  rw [e]
  exact cechZInv_div_mem 5 (cechX3 i) (by norm_num)

theorem cechU5_one_mem : ((1 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) ∈ cechA cechX3 {2} := by
  have e : (∏ j ∈ ({2} : Finset (Fin 3)), cechX3 j) = 5 := by simp [cechX3]
  unfold cechA
  rw [e]
  exact cechZInv_div_mem 5 1 (by norm_num)

theorem cechU5_sum : ∑ i ∈ cechU2, cechU5 i = 1 := by
  simp [cechU2, cechU5, cechX3]
  norm_num

theorem cechU5_pow_mul (i : Fin 3) (hi : i ∈ cechU2) (ρ : Finset (Fin 3)) (hiρ : i ∉ ρ) (z : ℚ)
    (hz : z ∈ cechA cechX3 (insert 2 (insert i ρ))) :
    ∃ k : ℕ, cechU5 i ^ k * z ∈ cechA cechX3 (insert 2 ρ) := by
  have hi2 : i ≠ 2 := fun h => cechU2_not_mem (h ▸ hi)
  rw [Finset.insert_comm] at hz
  obtain ⟨k, hk⟩ := cechA_pow_mul cechX3 (i := i) (σ := insert 2 ρ) (by simp [hi2, hiρ]) hz
  refine ⟨k, ?_⟩
  have h5 : ((1 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) ∈ cechA cechX3 (insert 2 ρ) :=
    cechA_mono cechX3 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 2 ρ))
      (cechU5_one_mem)
  have h5k : ∀ n : ℕ, (((1 : ℤ) : ℚ) / ((5 : ℤ) : ℚ)) ^ n ∈ cechA cechX3 (insert 2 ρ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact cechA_one_mem cechX3 (insert 2 ρ)
    | succ n ih =>
      rw [pow_succ]
      exact cechZInv_mul_mem ih h5
  have e : cechU5 i ^ k * z =
      (((1 : ℤ) : ℚ) / ((5 : ℤ) : ℚ)) ^ k * ((cechX3 i : ℚ) ^ k * z) := by
    unfold cechU5
    rw [div_pow, div_pow]
    push_cast
    ring
  rw [e]
  exact cechZInv_mul_mem (h5k k) hk

/-- Witness for `Spec.AmbCechInsertIff`: `K = ℚ`, the family `ℤ[1/x_σ]` for `x = (2, 3, 5)`,
`U = {0, 1}`, `j₀ = 2`, `u = (2/5, 3/5, ·)` (`5 = 2 + 3`), `p = 2`. -/
theorem ambCechInsertIff :
    Nonempty (Σ' (K : Type) (_ : CommRing K) (J : Type) (_ : LinearOrder J) (_ : Fintype J)
      (U : Finset J) (A : Finset J → AddSubgroup K) (j₀ : J) (u : J → K) (_ : j₀ ∉ U)
      (_ : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ)
      (_ : ∀ σ τ : Finset J, ∀ z ∈ A σ, ∀ z' ∈ A τ, z * z' ∈ A (σ ∪ τ))
      (_ : (1 : K) ∈ A ∅) (_ : ∀ i ∈ U, u i ∈ A {j₀}) (_ : ∑ i ∈ U, u i = 1)
      (_ : ∀ i ∈ U, ∀ ρ : Finset J, ρ ⊆ U → i ∉ ρ → ∀ z ∈ A (insert j₀ (insert i ρ)),
        ∃ k : ℕ, u i ^ k * z ∈ A (insert j₀ ρ)) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, inferInstance, inferInstance, cechU2, cechA cechX3, 2, cechU5,
    cechU2_not_mem, fun _ _ h => cechA_mono cechX3 h, cechA_mul_mem cechX3,
    cechA_one_mem cechX3 ∅, fun i _ => cechU5_mem i, cechU5_sum,
    fun i hi ρ _ hiρ z hz => cechU5_pow_mul i hi ρ hiρ z hz, 2, trivial⟩⟩

/-- Witness for `Spec.AmbCechReindex`: `f : Fin 2 → Fin 3` the inclusion, `U` = everything, the
family `ℤ[1/x_σ]` for `x = (2, 3, 5)`, `p = 1`. -/
theorem ambCechReindex :
    Nonempty (Σ' (K : Type) (_ : AddCommGroup K) (J : Type) (J' : Type) (_ : LinearOrder J)
      (_ : LinearOrder J') (f : J → J') (_ : StrictMono f) (_ : Finset J)
      (_ : Finset J' → AddSubgroup K) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Fin 2, Fin 3, inferInstance, inferInstance, Fin.castSucc,
    Fin.strictMono_castSucc, Finset.univ, cechA cechX3, 1, trivial⟩⟩

/-- `ℚ` is flat over `ℤ` (a localisation). -/
theorem cechFlat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- Witness for `Spec.AmbCechFlatBaseChange`: `R = ℤ`, `B = ℚ`, `KP = KB = ℚ`, `Φ = id`,
`SP σ = ℤ[1/x_σ]` for `x = (2, 3, 5)`, `SB σ` its `ℚ`-span, `U = {0, 1}`, `p = 2`. -/
theorem ambCechFlatBaseChange :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (KP : Type) (_ : AddCommGroup KP) (_ : Module R KP)
      (KB : Type) (_ : AddCommGroup KB) (_ : Module B KB) (_ : Module R KB)
      (_ : IsScalarTower R B KB) (Φ : KP →ₗ[R] KB) (J : Type) (_ : LinearOrder J)
      (SP : Finset J → Submodule R KP) (SB : Finset J → Submodule B KB)
      (_ : Function.Injective (Φ.liftBaseChange B))
      (_ : ∀ σ, SB σ = Submodule.span B (Φ '' (SP σ : Set KP)))
      (U : Finset J) (p : ℕ)
      (_ : AmbCechExactOn U (fun σ => (SP σ).toAddSubgroup) p), True) :=
  ⟨⟨ℤ, inferInstance, ℚ, inferInstance, inferInstance, cechFlat, ℚ, inferInstance,
    inferInstance, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.id, Fin 3, inferInstance,
    fun σ => AddSubgroup.toIntSubmodule (cechA cechX3 σ),
    fun σ => Submodule.span ℚ ((LinearMap.id : ℚ →ₗ[ℤ] ℚ) ''
      (AddSubgroup.toIntSubmodule (cechA cechX3 σ) : Set ℚ)),
    cechTensor_injective, fun _ => rfl, cechU2, 2,
    cechA_exact (U := cechU2) (by decide) (by decide) 2, trivial⟩⟩

/-- The system `σ ↦ ℤ[1/x_σ]` (as types) with the inclusions (and `0` when `σ ⊄ τ`). -/
def cechRes (σ τ : Finset (Fin 3)) : ↥(cechA cechX3 σ) →+ ↥(cechA cechX3 τ) :=
  if h : σ ⊆ τ then AddSubgroup.inclusion (cechA_mono cechX3 h) else 0

theorem cechRes_self (σ : Finset (Fin 3)) : cechRes σ σ = AddMonoidHom.id _ := by
  unfold cechRes
  simp only [Finset.Subset.refl, ↓reduceDIte]
  rfl

theorem cechRes_comp (σ τ υ : Finset (Fin 3)) (h : σ ⊆ τ) (h' : τ ⊆ υ) :
    (cechRes τ υ).comp (cechRes σ τ) = cechRes σ υ := by
  unfold cechRes
  simp only [h, h', h.trans h', ↓reduceDIte]
  rfl

/-- Witness for `Spec.CechTupleIffAlternating`: `J = Fin 3`, `F σ = ℤ[1/x_σ]` for
`x = (2, 3, 5)`, the inclusions, `p = 0`. -/
theorem cechTupleIffAlternating :
    Nonempty (Σ' (J : Type) (_ : LinearOrder J) (F : Finset J → Type)
      (_ : ∀ σ, AddCommGroup (F σ)) (res : ∀ σ τ : Finset J, F σ →+ F τ)
      (_ : ∀ σ, res σ σ = AddMonoidHom.id (F σ))
      (_ : ∀ σ τ υ : Finset J, σ ⊆ τ → τ ⊆ υ → (res τ υ).comp (res σ τ) = res σ υ) (_ : ℕ),
      True) :=
  ⟨⟨Fin 3, inferInstance, fun σ => ↥(cechA cechX3 σ), fun _ => inferInstance, cechRes,
    cechRes_self, cechRes_comp, 0, trivial⟩⟩

end QHKernels.Witness

end
