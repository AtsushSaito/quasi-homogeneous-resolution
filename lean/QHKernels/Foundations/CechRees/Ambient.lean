module

/-
Foundations/CechRees/Ambient.lean — the alternating Čech complex with values in subgroups of one ambient
abelian group (the case where all localisations `M[1/x_σ]` embed into a common group, e.g. a
Laurent polynomial ring), its contracting homotopies, and the transport of exactness to the
complex of Spec/CechRees.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `ambD`: `(d c) τ = Σ_{i ∈ τ} ± c (τ ∖ {i})` on functions `Finset J → K`.
* `ambH π`, `ambD_ambH_add`: for additive maps `π j : K → K` the cone homotopy
  `(h c) σ = Σ_{j ∉ σ} ± π j (c (σ ∪ {j}))` satisfies `(d h + h d) c σ = Σ_j π j (c σ)`.
* `ambExactAt_of_homotopy`: exactness from such a family.
* `locCechExactAt_of_embedding`: exactness of `LocCechExactAt` from exactness of the images
  under compatible injective maps `φ σ : M[1/x_σ] → K`.
-/
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe u v

variable {K : Type*} [AddCommGroup K] {J : Type} [LinearOrder J]

/-- The alternating Čech differential on families indexed by finite subsets, with values in one
group. -/
def ambD (c : Finset J → K) : Finset J → K :=
  fun τ => ∑ i ∈ τ, locCechSign i τ • c (τ.erase i)

/-- Exactness at the position `p` of the complex of the families `c σ ∈ A σ`. -/
def AmbExactAt (A : Finset J → AddSubgroup K) (p : ℕ) : Prop :=
  ∀ c : Finset J → K, (∀ σ, c σ ∈ A σ) → (∀ σ, σ.card ≠ p → c σ = 0) → ambD c = 0 →
    ∃ b : Finset J → K, (∀ σ, b σ ∈ A σ) ∧ (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧ ambD b = c

section Homotopy

variable [Fintype J] (π : J → K →+ K)

/-- The cone homotopy `(h c) σ = Σ_{j ∉ σ} ± π j (c (σ ∪ {j}))`. -/
def ambH (c : Finset J → K) : Finset J → K :=
  fun σ => ∑ j ∈ σᶜ, locCechSign j (insert j σ) • π j (c (insert j σ))

theorem ambD_ambH_add (c : Finset J → K) (σ : Finset J) :
    ambD (ambH π c) σ + ambH π (ambD c) σ = ∑ j, π j (c σ) := by
  classical
  have hH : ambH π (ambD c) σ = ∑ j ∈ σᶜ, π j (c σ) + ∑ j ∈ σᶜ, ∑ i ∈ σ,
      (locCechSign j (insert j σ) * locCechSign i (insert j σ)) •
        π j (c ((insert j σ).erase i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ σ := Finset.mem_compl.mp hj
    change locCechSign j (insert j σ) • π j (∑ i ∈ insert j σ,
      locCechSign i (insert j σ) • c ((insert j σ).erase i)) = _
    rw [Finset.sum_insert hj', Finset.erase_insert hj', map_add, smul_add, map_zsmul, smul_smul,
      locCechSign_sq, one_smul, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_smul]
  have hD : ambD (ambH π c) σ = ∑ i ∈ σ, π i (c σ) + ∑ i ∈ σ, ∑ j ∈ σᶜ,
      (locCechSign i σ * locCechSign j (insert j (σ.erase i))) •
        π j (c (insert j (σ.erase i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    change locCechSign i σ • ∑ j ∈ (σ.erase i)ᶜ,
      locCechSign j (insert j (σ.erase i)) • π j (c (insert j (σ.erase i))) = _
    rw [Finset.compl_erase, Finset.sum_insert (by simpa using hi), Finset.insert_erase hi,
      smul_add, smul_smul, locCechSign_sq, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  have hS : (∑ i ∈ σ, ∑ j ∈ σᶜ, (locCechSign i σ * locCechSign j (insert j (σ.erase i))) •
        π j (c (insert j (σ.erase i)))) +
      ∑ j ∈ σᶜ, ∑ i ∈ σ, (locCechSign j (insert j σ) * locCechSign i (insert j σ)) •
        π j (c ((insert j σ).erase i)) = 0 := by
    rw [Finset.sum_comm (s := σᶜ) (t := σ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ∉ σ := Finset.mem_compl.mp hj
    have hji : j ≠ i := fun e => hj' (e ▸ hi)
    have e1 := locCechSign_mul_erase (υ := insert j σ) (Finset.mem_insert_self j σ)
      (Finset.mem_insert_of_mem hi) hji
    rw [Finset.erase_insert hj'] at e1
    rw [Finset.erase_insert_of_ne hji] at e1 ⊢
    rw [← add_smul]
    have e2 := locCechSign_sq i σ
    have e3 := locCechSign_sq i (insert j σ)
    have : locCechSign i σ * locCechSign j (insert j (σ.erase i)) +
        locCechSign j (insert j σ) * locCechSign i (insert j σ) = 0 := by
      linear_combination (locCechSign i σ * locCechSign i (insert j σ)) * e1
        - (locCechSign j (insert j σ) * locCechSign i (insert j σ)) * e2
        - (locCechSign i σ * locCechSign j (insert j (σ.erase i))) * e3
    rw [this, zero_smul]
  rw [hD, hH, add_add_add_comm, hS, add_zero, Finset.sum_add_sum_compl]

/-- Exactness from a family of maps `π j`: `π j` sends `A (σ ∪ {j})` to `A σ` for `j ∉ σ`, and
`Σ_j π j` is the identity on `A σ` for `σ` of cardinality `p`. -/
theorem ambExactAt_of_homotopy {A : Finset J → AddSubgroup K} {p : ℕ}
    (h1 : ∀ (σ : Finset J) (j : J), j ∉ σ → ∀ z ∈ A (insert j σ), π j z ∈ A σ)
    (h2 : ∀ σ : Finset J, σ.card = p → ∀ z ∈ A σ, ∑ j, π j z = z) : AmbExactAt A p := by
  classical
  intro c hcA hcp hdc
  refine ⟨ambH π c, fun σ => ?_, fun σ hσ => ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ fun j hj => AddSubgroup.zsmul_mem _ ?_ _
    exact h1 σ j (Finset.mem_compl.mp hj) _ (hcA _)
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [hcp (insert j σ) (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]; exact hσ),
      map_zero, smul_zero]
  · funext σ
    have h := ambD_ambH_add π c σ
    have h0 : ambH π (ambD c) σ = 0 := by
      rw [hdc]
      exact Finset.sum_eq_zero fun j _ => by rw [Pi.zero_apply, map_zero, smul_zero]
    rw [h0, add_zero] at h
    rw [h]
    by_cases hσ : σ.card = p
    · exact h2 σ hσ _ (hcA σ)
    · rw [hcp σ hσ]
      exact Finset.sum_eq_zero fun j _ => map_zero _

end Homotopy

/-! ### Transport to the complex of localisations -/

section Transport

variable {R : Type u} [CommRing R] (x : J → R) (M : Type v) [AddCommGroup M] [Module R M]

theorem map_locCechD (φ : ∀ σ : Finset J, LocCechObj x M σ →+ K)
    (hφ : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z, φ τ (locCechRes x M σ τ z) = φ σ z)
    (c : LocCechCochain x M) (τ : Finset J) :
    φ τ (locCechD x M c τ) = ambD (fun σ => φ σ (c σ)) τ := by
  rw [locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hφ _ _ (Finset.erase_subset _ _)]

/-- If compatible injective maps `φ σ : M[1/x_σ] → K` are given, exactness of the complex of
the images `φ σ (G σ) ⊆ K` gives exactness of the complex of the `G σ`. -/
theorem locCechExactAt_of_embedding (φ : ∀ σ : Finset J, LocCechObj x M σ →+ K)
    (hinj : ∀ σ, Function.Injective (φ σ))
    (hφ : ∀ σ τ : Finset J, σ ⊆ τ → ∀ z, φ τ (locCechRes x M σ τ z) = φ σ z)
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)) (p : ℕ)
    (h : AmbExactAt (fun σ => (G σ).map (φ σ)) p) : LocCechExactAt x M G p := by
  intro c hcG hcp hdc
  obtain ⟨b', hb1, hb2, hb3⟩ := h (fun σ => φ σ (c σ))
    (fun σ => AddSubgroup.mem_map_of_mem _ (hcG σ))
    (fun σ hσ => by rw [hcp σ hσ, map_zero])
    (by
      funext τ
      rw [← map_locCechD x M φ hφ, hdc, Pi.zero_apply, Pi.zero_apply, map_zero])
  choose b hbG hb using hb1
  refine ⟨b, hbG, fun σ hσ => hinj σ ?_, ?_⟩
  · rw [hb, hb2 σ hσ, map_zero]
  · funext τ
    apply hinj τ
    rw [map_locCechD x M φ hφ]
    have : (fun σ => φ σ (b σ)) = b' := funext hb
    rw [this, hb3]

end Transport

end QHKernels.CechRees

end
