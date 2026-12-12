module

/-
Witness/CechGeneralLib.lean — the shared instance of the non-vacuity witnesses for
Spec/CechGeneral.lean and Spec/CechCompare.lean: the Čech complex of `ℤ` on the elements
`2, 3, 5`, inside `ℚ`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `cechZInv a = ℤ[1/a] ⊆ ℚ` (the `q` with `q · a^k ∈ ℤ` for some `k`).
* `cechA x σ = ℤ[1/∏_{i ∈ σ} x i]` for a family `x : J → ℤ`; `cechX3 = (2, 3, 5)`.
* `cechA_exact`, `cechA_exact_shift`: the complex of `cechA cechX3` on a set `U ∋ 0, 1` (and of
  the family `ρ ↦ cechA cechX3 (ρ ∪ {2})` on `{0, 1}`) is exact at every position, by
  `CechRees.ambCechExactOfUnitIdeal` (`3 − 2 = 1`).
* `cechCocycle`: the cocycle `d(1)` of position `1` (value `1` on every one-element set).
* `cechTensor_injective`: `ℚ ⊗_ℤ ℚ → ℚ` is injective.
* `cechLocPhi`: the embeddings `ℤ[1/x_σ] → ℚ` of the localised modules, with image `cechA`.
-/
public import QHKernels.Foundations.CechRees.General
public import QHKernels.Foundations.CechRees.GeneralCone
public import QHKernels.StructureSheaf.LocAmb

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec TensorProduct

/-! ### `ℤ[1/a] ⊆ ℚ` -/

/-- `ℤ[1/a] ⊆ ℚ`: the rationals `q` with `q · a^k ∈ ℤ` for some `k`. -/
def cechZInv (a : ℤ) : AddSubgroup ℚ where
  carrier := {q | ∃ (k : ℕ) (m : ℤ), q * (a : ℚ) ^ k = m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro q q' ⟨k, m, h⟩ ⟨k', m', h'⟩
    refine ⟨k + k', m * a ^ k' + m' * a ^ k, ?_⟩
    push_cast
    rw [← h, ← h']
    ring
  neg_mem' := by
    rintro q ⟨k, m, h⟩
    refine ⟨k, -m, ?_⟩
    push_cast
    rw [← h]
    ring

theorem cechZInv_mem {a : ℤ} {q : ℚ} : q ∈ cechZInv a ↔ ∃ (k : ℕ) (m : ℤ), q * (a : ℚ) ^ k = m :=
  Iff.rfl

theorem cechZInv_one_mem (a : ℤ) : (1 : ℚ) ∈ cechZInv a := ⟨0, 1, by simp⟩

theorem cechZInv_mul_mem {a : ℤ} {q q' : ℚ} (h : q ∈ cechZInv a) (h' : q' ∈ cechZInv a) :
    q * q' ∈ cechZInv a := by
  obtain ⟨k, m, h⟩ := h
  obtain ⟨k', m', h'⟩ := h'
  refine ⟨k + k', m * m', ?_⟩
  push_cast
  rw [← h, ← h']
  ring

theorem cechZInv_int_mul_mem {a : ℤ} (r : ℤ) {q : ℚ} (h : q ∈ cechZInv a) :
    (r : ℚ) * q ∈ cechZInv a := by
  obtain ⟨k, m, h⟩ := h
  refine ⟨k, r * m, ?_⟩
  push_cast
  rw [← h]
  ring

theorem cechZInv_mono {a b : ℤ} (hab : a ∣ b) : cechZInv a ≤ cechZInv b := by
  obtain ⟨c, rfl⟩ := hab
  rintro q ⟨k, m, h⟩
  refine ⟨k, m * c ^ k, ?_⟩
  push_cast
  rw [← h]
  ring

/-- An element of `ℤ[1/(b a)]` is carried into `ℤ[1/a]` by a power of `b`. -/
theorem cechZInv_pow_mul {a b : ℤ} {q : ℚ} (h : q ∈ cechZInv (b * a)) :
    ∃ k : ℕ, (b : ℚ) ^ k * q ∈ cechZInv a := by
  obtain ⟨k, m, h⟩ := h
  refine ⟨k, k, m, ?_⟩
  rw [← h]
  push_cast
  ring

/-- `1/a ∈ ℤ[1/a]`, in the form `c / a`. -/
theorem cechZInv_div_mem (a c : ℤ) (ha : a ≠ 0) : (c : ℚ) / a ∈ cechZInv a := by
  refine ⟨1, c, ?_⟩
  have : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  field_simp

/-! ### The family `σ ↦ ℤ[1/x_σ]` -/

section Family

variable {J : Type} [DecidableEq J] (x : J → ℤ)

/-- `σ ↦ ℤ[1/∏_{i ∈ σ} x i] ⊆ ℚ`. -/
def cechA (σ : Finset J) : AddSubgroup ℚ := cechZInv (∏ i ∈ σ, x i)

omit [DecidableEq J] in
theorem cechA_mono {σ τ : Finset J} (h : σ ⊆ τ) : cechA x σ ≤ cechA x τ :=
  cechZInv_mono (Finset.prod_dvd_prod_of_subset σ τ x h)

omit [DecidableEq J] in
theorem cechA_one_mem (σ : Finset J) : (1 : ℚ) ∈ cechA x σ := cechZInv_one_mem _

theorem cechA_mul_mem (σ τ : Finset J) (z : ℚ) (hz : z ∈ cechA x σ) (z' : ℚ)
    (hz' : z' ∈ cechA x τ) : z * z' ∈ cechA x (σ ∪ τ) :=
  cechZInv_mul_mem (cechA_mono x Finset.subset_union_left hz)
    (cechA_mono x Finset.subset_union_right hz')

omit [DecidableEq J] in
theorem cechA_smul_mem (r : ℤ) (σ : Finset J) (z : ℚ) (hz : z ∈ cechA x σ) :
    r • z ∈ cechA x σ := by
  rw [zsmul_eq_mul]
  exact cechZInv_int_mul_mem r hz

theorem cechA_pow_mul {i : J} {σ : Finset J} (hi : i ∉ σ) {z : ℚ}
    (hz : z ∈ cechA x (insert i σ)) : ∃ k : ℕ, (x i : ℚ) ^ k * z ∈ cechA x σ := by
  unfold cechA at hz
  rw [Finset.prod_insert hi] at hz
  exact cechZInv_pow_mul hz

theorem cechA_pow_smul {i : J} {σ : Finset J} (hi : i ∉ σ) {z : ℚ}
    (hz : z ∈ cechA x (insert i σ)) : ∃ k : ℕ, x i ^ k • z ∈ cechA x σ := by
  obtain ⟨k, hk⟩ := cechA_pow_mul x hi hz
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  exact hk

end Family

/-- The elements `2, 3, 5` of `ℤ`. -/
def cechX3 : Fin 3 → ℤ := ![2, 3, 5]

theorem cechX3_ne_zero (i : Fin 3) : cechX3 i ≠ 0 := by
  fin_cases i <;> simp [cechX3]

theorem cechX3_span {U : Finset (Fin 3)} (h0 : 0 ∈ U) (h1 : 1 ∈ U) :
    Ideal.span (cechX3 '' (U : Set (Fin 3))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have e : (1 : ℤ) = cechX3 1 - cechX3 0 := by simp [cechX3]
  rw [e]
  exact sub_mem (Ideal.subset_span ⟨1, h1, rfl⟩) (Ideal.subset_span ⟨0, h0, rfl⟩)

/-- The complex of `ℤ` on `2, 3 (, 5)` is exact at every position. -/
theorem cechA_exact {U : Finset (Fin 3)} (h0 : 0 ∈ U) (h1 : 1 ∈ U) (p : ℕ) :
    AmbCechExactOn U (cechA cechX3) p :=
  CechRees.ambCechExactOfUnitIdeal.{0, 0} ℤ ℚ (Fin 3) U (cechA cechX3) cechX3
    (cechA_smul_mem cechX3) (cechX3_span h0 h1)
    (fun _ _ _ _ hi _ hz => cechA_pow_smul cechX3 hi hz) p

/-- The set `{0, 1} ⊆ Fin 3` (the elements `2, 3`). -/
def cechU2 : Finset (Fin 3) := {0, 1}

theorem cechU2_not_mem : (2 : Fin 3) ∉ cechU2 := by decide

/-- The complex on `2, 3` of the family `ρ ↦ ℤ[1/(5 x_ρ)]` is exact at every position. -/
theorem cechA_exact_shift (p : ℕ) :
    AmbCechExactOn cechU2 (fun ρ => cechA cechX3 (insert 2 ρ)) p := by
  refine CechRees.ambCechExactOfUnitIdeal.{0, 0} ℤ ℚ (Fin 3) cechU2
    (fun ρ => cechA cechX3 (insert 2 ρ)) cechX3
    (fun r σ => cechA_smul_mem cechX3 r _) (cechX3_span (by decide) (by decide)) ?_ p
  intro i hi σ _ hiσ z hz
  have hi2 : i ≠ 2 := fun h => cechU2_not_mem (h ▸ hi)
  refine cechA_pow_smul cechX3 (i := i) (σ := insert 2 σ) ?_ ?_
  · simp [hi2, hiσ]
  · rw [Finset.insert_comm]
    exact hz

/-! ### A non-zero cocycle of position `1` -/

/-- The cochain of position `0` with value `1`. -/
def cechOne : Finset (Fin 3) → ℚ := fun σ => if σ = ∅ then 1 else 0

/-- The cocycle `d(1)` of position `1`: value `1` on every one-element set. -/
def cechCocycle : Finset (Fin 3) → ℚ := ambCechD cechOne

theorem cechCocycle_mem (σ : Finset (Fin 3)) : cechCocycle σ ∈ cechA cechX3 σ := by
  refine sum_mem fun i _ => zsmul_mem ?_ _
  unfold cechOne
  split
  · exact cechA_one_mem cechX3 σ
  · exact zero_mem _

theorem cechCocycle_eq_zero (σ : Finset (Fin 3)) (h : σ.card ≠ 1) : cechCocycle σ = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have : σ.erase i ≠ ∅ := by
    intro he
    have h1 := Finset.card_erase_of_mem hi
    rw [he, Finset.card_empty] at h1
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  simp [cechOne, this]

theorem cechCocycle_closed (τ : Finset (Fin 3)) : ambCechD cechCocycle τ = 0 :=
  congrFun (CechRees.ambCechD_ambCechD cechOne) τ

theorem cechCocycle_singleton : cechCocycle {0} = 1 := by
  simp [cechCocycle, ambCechD, cechOne, locCechSign]

/-! ### `ℚ ⊗_ℤ ℚ → ℚ` is injective -/

theorem cechTensor_eq (t : ℚ ⊗[ℤ] ℚ) :
    t = (1 : ℚ) ⊗ₜ[ℤ] ((LinearMap.id : ℚ →ₗ[ℤ] ℚ).liftBaseChange ℚ t) := by
  refine TensorProduct.inductionOn t (fun a b => ?_) (fun s t hs ht => ?_)
  swap
  · rw [map_add, TensorProduct.tmul_add, ← hs, ← ht]
  · rw [LinearMap.liftBaseChange_tmul, LinearMap.id_apply, smul_eq_mul]
    have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    have hb : b = (a.den : ℤ) • (b / a.den) := by
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    have ha : (a.den : ℤ) • a = a.num • (1 : ℚ) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      rw [mul_one, mul_comm]
      exact Rat.mul_den_eq_num a
    have hab : a.num • (b / a.den) = a * b := by
      rw [zsmul_eq_mul, ← mul_div_assoc, mul_comm (a.num : ℚ), mul_div_assoc, Rat.num_div_den,
        mul_comm]
    calc a ⊗ₜ[ℤ] b = a ⊗ₜ[ℤ] ((a.den : ℤ) • (b / a.den)) := by rw [← hb]
      _ = ((a.den : ℤ) • a) ⊗ₜ[ℤ] (b / a.den) := (TensorProduct.smul_tmul _ _ _).symm
      _ = (a.num • (1 : ℚ)) ⊗ₜ[ℤ] (b / a.den) := by rw [ha]
      _ = (1 : ℚ) ⊗ₜ[ℤ] (a.num • (b / a.den)) := TensorProduct.smul_tmul _ _ _
      _ = (1 : ℚ) ⊗ₜ[ℤ] (a * b) := by rw [hab]

theorem cechTensor_injective :
    Function.Injective ((LinearMap.id : ℚ →ₗ[ℤ] ℚ).liftBaseChange ℚ) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  rw [cechTensor_eq t, ht, TensorProduct.tmul_zero]

/-! ### The localised modules `ℤ[1/x_σ]` -/

theorem cechX3_isUnit (σ : Finset (Fin 3)) :
    IsUnit (Int.castRingHom ℚ (∏ i ∈ σ, cechX3 i)) :=
  isUnit_iff_ne_zero.mpr fun h => by
    have h1 : (∏ i ∈ σ, cechX3 i) = 0 := Int.cast_injective (h.trans Int.cast_zero.symm)
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => cechX3_ne_zero i) h1

/-- The embedding `ℤ[1/x_σ] → ℚ` of the localised module of Spec/CechRees.lean. -/
noncomputable def cechLocPhi (σ : Finset (Fin 3)) : LocCechObj cechX3 ℤ σ →+ ℚ :=
  RationalO.locPhi (Int.castRingHom ℚ) cechX3 σ (cechX3_isUnit σ)

theorem cechLocPhi_injective (σ : Finset (Fin 3)) : Function.Injective (cechLocPhi σ) :=
  RationalO.locPhi_injective _ _ Int.cast_injective σ _

theorem cechLocPhi_res {σ τ : Finset (Fin 3)} (h : σ ⊆ τ) (z : LocCechObj cechX3 ℤ σ) :
    cechLocPhi τ (locCechRes cechX3 ℤ σ τ z) = cechLocPhi σ z :=
  RationalO.locPhi_res _ _ h _ _ z

/-- The image of `ℤ[1/x_σ]` in `ℚ` is `cechA cechX3 σ`. -/
theorem cechLocPhi_map (σ : Finset (Fin 3)) :
    (⊤ : AddSubgroup (LocCechObj cechX3 ℤ σ)).map (cechLocPhi σ) = cechA cechX3 σ := by
  apply le_antisymm
  · rintro _ ⟨z, -, rfl⟩
    obtain ⟨j, m, hz⟩ := CechRees.locPow_exists (∏ i ∈ σ, cechX3 i) z
    have h1 := RationalO.locPhi_mul (Int.castRingHom ℚ) cechX3 σ (cechX3_isUnit σ) j z m hz
    refine ⟨j, m, ?_⟩
    rw [mul_comm]
    exact h1
  · rintro q ⟨k, m, hq⟩
    refine ⟨LocalizedModule.mk m
      (⟨(∏ i ∈ σ, cechX3 i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (∏ i ∈ σ, cechX3 i)),
      AddSubgroup.mem_top _, ?_⟩
    have h1 := RationalO.locPhi_mul (Int.castRingHom ℚ) cechX3 σ (cechX3_isUnit σ) k _ m
      (CechRees.locPow_smul_mk (∏ i ∈ σ, cechX3 i) k m)
    refine ((cechX3_isUnit σ).pow k).mul_left_cancel (h1.trans ?_)
    rw [mul_comm]
    exact hq.symm

end QHKernels.Witness

end
