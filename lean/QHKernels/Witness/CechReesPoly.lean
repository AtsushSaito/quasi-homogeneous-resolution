module

/-
Witness/CechReesPoly.lean — non-vacuity witnesses for the polynomial statements of
Spec/CechRees.lean (`PolyCechExactBelowTop`, `PolyCechExactTop`, `KMonoExact`, `KMonoDegreeZero`,
`PolyCechTopNotExact`).
Instance: `B = ℚ`, variables `x, y, τ` (`κ = Fin 3`) of weights `(1, 1, -1)`, Čech complex on
`x, y` (`J = Fin 2`, `ι = Fin.castSucc`), degree `0`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.CechRees

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec

/-- The weights `(1, 1, -1)` of `x, y, τ`. -/
def cechReesWt : Fin 3 → ℤ := ![1, 1, -1]

/-- The inverted variables `x, y` among `x, y, τ`. -/
def cechReesIota : Fin 2 → Fin 3 := Fin.castSucc

theorem cechReesIota_injective : Function.Injective cechReesIota :=
  Fin.castSucc_injective 2

theorem cechReesWt_pos (j : Fin 2) : 0 < cechReesWt (cechReesIota j) := by
  fin_cases j <;> simp [cechReesWt, cechReesIota]

theorem cechReesWt_nonpos (k : Fin 3) (hk : k ∉ Set.range cechReesIota) : cechReesWt k ≤ 0 := by
  fin_cases k
  · exact absurd ⟨0, rfl⟩ hk
  · exact absurd ⟨1, rfl⟩ hk
  · simp [cechReesWt]

theorem cechReesWt_sum : -(∑ j, cechReesWt (cechReesIota j)) < 0 := by
  simp [Fin.sum_univ_two, cechReesWt, cechReesIota]

/-- No Laurent monomial `x^a y^b τ^c` with `a, b ≤ -1`, `c ≥ 0` has degree `0`: its degree is
`a + b - c ≤ -2`. -/
theorem cechReesNoTop (a : Fin 3 →₀ ℤ) (h1 : ∀ j, a (cechReesIota j) ≤ -1)
    (h2 : ∀ k, k ∉ Set.range cechReesIota → 0 ≤ a k) :
    (a.sum fun k m => m * cechReesWt k) ≠ 0 := by
  have h0 := h1 0
  have h1' := h1 1
  have h2' : 0 ≤ a 2 := h2 2 (by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [cechReesIota] at hj)
  have e0 : cechReesWt 0 = 1 := rfl
  have e1 : cechReesWt 1 = 1 := rfl
  have e2 : cechReesWt 2 = -1 := rfl
  have h0' : a 0 ≤ -1 := h0
  have h1'' : a 1 ≤ -1 := h1'
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three, e0, e1, e2]
  omega

/-- Witness for `Spec.PolyCechExactBelowTop`: `ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on
`x, y`, degree `0`, position `1 ≠ 2`. -/
theorem polyCechExactBelowTop :
    Nonempty (Σ' (B : Type) (_ : CommRing B) (κ : Type) (_ : κ → ℤ) (J : Type)
      (_ : LinearOrder J) (_ : Fintype J) (ι : J → κ) (_ : Function.Injective ι) (_ : ℤ)
      (p : ℕ) (_ : p ≠ Fintype.card J), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, cechReesWt, Fin 2, inferInstance, inferInstance, cechReesIota,
    cechReesIota_injective, 0, 1, by simp, trivial⟩⟩

/-- Witness for `Spec.PolyCechExactTop`: `ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on
`x, y`, degree `0`. -/
theorem polyCechExactTop :
    Nonempty (Σ' (B : Type) (_ : CommRing B) (κ : Type) (wt : κ → ℤ) (J : Type)
      (_ : LinearOrder J) (_ : Fintype J) (ι : J → κ) (_ : Function.Injective ι) (n : ℤ)
      (_ : ∀ a : κ →₀ ℤ, (∀ j, a (ι j) ≤ -1) → (∀ k, k ∉ Set.range ι → 0 ≤ a k) →
        (a.sum fun k m => m * wt k) ≠ n), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, cechReesWt, Fin 2, inferInstance, inferInstance, cechReesIota,
    cechReesIota_injective, 0, cechReesNoTop, trivial⟩⟩

/-- Witness for `Spec.KMonoExact`: `ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on `x, y`,
degree `0 > -2`, position `1`. -/
theorem kMonoExact :
    Nonempty (Σ' (B : Type) (_ : CommRing B) (κ : Type) (wt : κ → ℤ) (J : Type)
      (_ : LinearOrder J) (_ : Fintype J) (ι : J → κ) (_ : Function.Injective ι)
      (_ : ∀ j, 0 < wt (ι j)) (_ : ∀ k, k ∉ Set.range ι → wt k ≤ 0) (n : ℤ)
      (_ : -(∑ j, wt (ι j)) < n) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, cechReesWt, Fin 2, inferInstance, inferInstance, cechReesIota,
    cechReesIota_injective, cechReesWt_pos, cechReesWt_nonpos, 0, cechReesWt_sum, 1, trivial⟩⟩

/-- Witness for `Spec.KMonoDegreeZero`: `ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on
`x, y`, position `1`. -/
theorem kMonoDegreeZero :
    Nonempty (Σ' (B : Type) (_ : CommRing B) (κ : Type) (wt : κ → ℤ) (J : Type)
      (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J) (ι : J → κ)
      (_ : Function.Injective ι) (_ : ∀ j, 0 < wt (ι j))
      (_ : ∀ k, k ∉ Set.range ι → wt k ≤ 0) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, Fin 3, cechReesWt, Fin 2, inferInstance, inferInstance, inferInstance,
    cechReesIota, cechReesIota_injective, cechReesWt_pos, cechReesWt_nonpos, 1, trivial⟩⟩

/-- Witness for `Spec.PolyCechTopNotExact`: `ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on
`x, y`. -/
theorem polyCechTopNotExact :
    Nonempty (Σ' (B : Type) (_ : CommRing B) (_ : Nontrivial B) (κ : Type) (_ : κ → ℤ)
      (J : Type) (_ : LinearOrder J) (_ : Fintype J) (ι : J → κ) (_ : Function.Injective ι),
      True) :=
  ⟨⟨ℚ, inferInstance, inferInstance, Fin 3, cechReesWt, Fin 2, inferInstance, inferInstance,
    cechReesIota, cechReesIota_injective, trivial⟩⟩

end QHKernels.Witness

end
