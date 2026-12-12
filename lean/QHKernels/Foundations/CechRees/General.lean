module

/-
Foundations/CechRees/General.lean — general facts on the ambient alternating Čech complex of
Spec/CechGeneral.lean: comparison with the complex of localised modules, the local-to-global
principle, and the unit ideal case (T1-a of docs/notes-ja/rationality-route-c-2026-12-10.md).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `locCechExactIffAmb`: exactness of the complex of localised modules iff exactness of an ambient
  complex, given compatible embeddings.
* `ambCechExactOfLocal`: the ideal of the `r` with `r • c` a coboundary is the unit ideal.
* `ambCechUnitHomotopy`: the cone homotopy of Ambient.lean for the single map `z ↦ u^m • z`.
* `ambCechExactOfUnitIdeal`: the two together.
-/
public import QHKernels.Spec.CechGeneral
public import QHKernels.Foundations.CechRees.Ambient

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe u v w w'

section Basic

variable {K : Type*} [AddCommGroup K] {J : Type} [LinearOrder J]

theorem ambCechD_eq_ambD (c : Finset J → K) : ambCechD c = ambD c := rfl

theorem ambCechD_add (b b' : Finset J → K) (τ : Finset J) :
    ambCechD (b + b') τ = ambCechD b τ + ambCechD b' τ := by
  simp only [ambCechD, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem ambCechD_sub (b b' : Finset J → K) (τ : Finset J) :
    ambCechD (b - b') τ = ambCechD b τ - ambCechD b' τ := by
  simp only [ambCechD, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem ambCechD_smul {R₀ : Type*} [CommRing R₀] [Module R₀ K] (r : R₀) (b : Finset J → K)
    (τ : Finset J) : ambCechD (r • b) τ = r • ambCechD b τ := by
  simp only [ambCechD, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem ambCechExactOn_univ [Fintype J] (A : Finset J → AddSubgroup K) (p : ℕ) :
    AmbCechExactOn Finset.univ A p ↔ AmbExactAt A p := by
  constructor
  · intro h c hcA hcp hdc
    obtain ⟨b, hb1, hb2, hb3⟩ := h c hcA (fun σ hσ => hcp σ fun e => hσ ⟨Finset.subset_univ _, e⟩)
      (fun τ _ => congrFun hdc τ)
    exact ⟨b, hb1, fun σ hσ => hb2 σ fun e => hσ e.2, funext fun τ => hb3 τ (Finset.subset_univ _)⟩
  · intro h c hcA hcp hdc
    obtain ⟨b, hb1, hb2, hb3⟩ := h c hcA (fun σ hσ => hcp σ fun e => hσ e.2)
      (funext fun τ => hdc τ (Finset.subset_univ _))
    exact ⟨b, hb1, fun σ hσ => hb2 σ fun e => hσ ⟨Finset.subset_univ _, e⟩,
      fun τ _ => congrFun hb3 τ⟩

end Basic

/-! ### Comparison with the complex of localised modules -/

theorem locCechExactIffAmb : LocCechExactIffAmb.{u, v, w, w'} := by
  intro R _ J _ x M _ _ G K _ K' _ U φ ψ S hinj hφ hzero hψ hGS p
  classical
  have hd : ∀ (c : LocCechCochain x M) (τ : Finset J), τ ⊆ U →
      φ τ (locCechD x M c τ) = ∑ i ∈ τ, locCechSign i τ • φ (τ.erase i) (c (τ.erase i)) := by
    intro c τ hτ
    rw [locCechD_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hφ _ _ (Finset.erase_subset _ _) hτ]
  have hψd : ∀ (c : Finset J → K) (τ : Finset J),
      ψ (ambCechD c τ) = ∑ i ∈ τ, locCechSign i τ • ψ (c (τ.erase i)) := by
    intro c τ
    simp only [ambCechD, map_sum, map_zsmul]
  have toS : ∀ (σ : Finset J) (z : LocCechObj x M σ), z ∈ G σ →
      ∃ s ∈ S σ, (σ ⊆ U → ψ s = φ σ z) ∧ (¬ σ ⊆ U → s = 0) := by
    intro σ z hz
    by_cases hσ : σ ⊆ U
    · have h1 : φ σ z ∈ (S σ).map ψ := hGS σ hσ ▸ AddSubgroup.mem_map_of_mem _ hz
      obtain ⟨s, hs, e⟩ := AddSubgroup.mem_map.mp h1
      exact ⟨s, hs, fun _ => e, fun h => absurd hσ h⟩
    · exact ⟨0, (S σ).zero_mem, fun h => absurd h hσ, fun _ => rfl⟩
  have toG : ∀ (σ : Finset J) (s : K), s ∈ S σ →
      ∃ z ∈ G σ, (σ ⊆ U → φ σ z = ψ s) ∧ (¬ σ ⊆ U → z = 0) := by
    intro σ s hs
    by_cases hσ : σ ⊆ U
    · have h1 : ψ s ∈ (G σ).map (φ σ) := (hGS σ hσ).symm ▸ AddSubgroup.mem_map_of_mem _ hs
      obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h1
      exact ⟨z, hz, fun _ => e, fun h => absurd hσ h⟩
    · exact ⟨0, (G σ).zero_mem, fun h => absurd h hσ, fun _ => rfl⟩
  constructor
  · intro hex c' hc'S hc'p hdc'
    choose c hcG hcφ hc0 using fun σ => toG σ (c' σ) (hc'S σ)
    have hcp : ∀ σ : Finset J, σ.card ≠ p → c σ = 0 := by
      intro σ hσ
      by_cases hσU : σ ⊆ U
      · refine hinj σ hσU ?_
        rw [hcφ σ hσU, hc'p σ fun h => hσ h.2, map_zero, map_zero]
      · exact hc0 σ hσU
    have hdc : locCechD x M c = 0 := by
      funext τ
      by_cases hτ : τ ⊆ U
      · refine hinj τ hτ ?_
        rw [hd c τ hτ, Pi.zero_apply, map_zero, ← map_zero ψ, ← hdc' τ hτ, hψd]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hcφ _ ((Finset.erase_subset _ _).trans hτ)]
      · exact hzero τ hτ _
    obtain ⟨b, hbG, hbp, hdb⟩ := hex c hcG hcp hdc
    choose b' hb'S hb'ψ hb'0 using fun σ => toS σ (b σ) (hbG σ)
    refine ⟨b', hb'S, fun σ hσ => ?_, fun τ hτ => hψ ?_⟩
    · by_cases hσU : σ ⊆ U
      · refine hψ ?_
        rw [hb'ψ σ hσU, hbp σ fun h => hσ ⟨hσU, h⟩, map_zero, map_zero]
      · exact hb'0 σ hσU
    · rw [hψd, ← hcφ τ hτ, ← hdb, hd b τ hτ]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hb'ψ _ ((Finset.erase_subset _ _).trans hτ)]
  · intro hex c hcG hcp hdc
    choose c' hc'S hc'ψ hc'0 using fun σ => toS σ (c σ) (hcG σ)
    have hc'p : ∀ σ : Finset J, ¬ (σ ⊆ U ∧ σ.card = p) → c' σ = 0 := by
      intro σ hσ
      by_cases hσU : σ ⊆ U
      · refine hψ ?_
        rw [hc'ψ σ hσU, hcp σ fun h => hσ ⟨hσU, h⟩, map_zero, map_zero]
      · exact hc'0 σ hσU
    have hdc' : ∀ τ : Finset J, τ ⊆ U → ambCechD c' τ = 0 := by
      intro τ hτ
      refine hψ ?_
      rw [hψd, map_zero, ← map_zero (φ τ), ← Pi.zero_apply (ι := Finset J) τ, ← hdc, hd c τ hτ]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hc'ψ _ ((Finset.erase_subset _ _).trans hτ)]
    obtain ⟨b', hb'S, hb'p, hdb'⟩ := hex c' hc'S hc'p hdc'
    choose b hbG hbφ hb0 using fun σ => toG σ (b' σ) (hb'S σ)
    refine ⟨b, hbG, fun σ hσ => ?_, funext fun τ => ?_⟩
    · by_cases hσU : σ ⊆ U
      · refine hinj σ hσU ?_
        rw [hbφ σ hσU, hb'p σ fun h => hσ h.2, map_zero, map_zero]
      · exact hb0 σ hσU
    · by_cases hτ : τ ⊆ U
      · refine hinj τ hτ ?_
        rw [hd b τ hτ, ← hc'ψ τ hτ, ← hdb' τ hτ, hψd]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hbφ _ ((Finset.erase_subset _ _).trans hτ)]
      · exact (hzero τ hτ _).trans (hzero τ hτ _).symm

/-! ### Local-to-global -/

theorem ambCechExactOfLocal : AmbCechExactOfLocal.{u, v} := by
  intro R₀ _ K _ _ J _ U A p hA hloc c hcA hcp hdc
  let I : Ideal R₀ :=
    { carrier := {a | ∃ b : Finset J → K, (∀ σ, b σ ∈ A σ) ∧
        (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧ ∀ τ, τ ⊆ U → ambCechD b τ = a • c τ}
      zero_mem' := ⟨0, fun σ => (A σ).zero_mem, fun _ _ => rfl, fun τ _ => by
        rw [zero_smul]
        exact Finset.sum_eq_zero fun i _ => smul_zero _⟩
      add_mem' := by
        rintro a a' ⟨b, hb1, hb2, hb3⟩ ⟨b', hb1', hb2', hb3'⟩
        refine ⟨b + b', fun σ => (A σ).add_mem (hb1 σ) (hb1' σ), fun σ hσ => ?_, fun τ hτ => ?_⟩
        · rw [Pi.add_apply, hb2 σ hσ, hb2' σ hσ, add_zero]
        · rw [ambCechD_add, hb3 τ hτ, hb3' τ hτ, add_smul]
      smul_mem' := by
        rintro a' a ⟨b, hb1, hb2, hb3⟩
        refine ⟨a' • b, fun σ => hA a' σ _ (hb1 σ), fun σ hσ => ?_, fun τ hτ => ?_⟩
        · rw [Pi.smul_apply, hb2 σ hσ, smul_zero]
        · rw [ambCechD_smul, hb3 τ hτ, smul_smul, smul_eq_mul] }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨u, hu, hex⟩ := hloc 𝔪 hmax.isPrime
    obtain ⟨m, b, hb1, hb2, hb3⟩ := hex c hcA hcp hdc
    have hmem : u ^ m ∈ I := ⟨b, hb1, hb2, hb3⟩
    exact hu (hmax.isPrime.mem_of_pow_mem m (hle hmem))
  have h1 : (1 : R₀) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨b, hb1, hb2, hb3⟩ := h1
  exact ⟨b, hb1, hb2, fun τ hτ => by rw [hb3 τ hτ, one_smul]⟩

/-! ### The unit ideal case -/

theorem ambCechUnitHomotopy : AmbCechUnitHomotopy.{u, v} := by
  intro R₀ _ K _ _ J _ _ U A p i u hi hA hu c hcA hcp hdc
  classical
  have hk : ∀ σ : Finset J, ∃ k : ℕ, σ ⊆ U → i ∉ σ → ∀ k', k ≤ k' →
      u ^ k' • c (insert i σ) ∈ A σ := by
    intro σ
    by_cases h : σ ⊆ U ∧ i ∉ σ
    · obtain ⟨k, hk⟩ := hu σ h.1 h.2 _ (hcA (insert i σ))
      refine ⟨k, fun _ _ k' hk' => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
      rw [pow_add, mul_comm, mul_smul]
      exact hA _ _ _ hk
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose kf hkf using hk
  set m : ℕ := ∑ σ ∈ U.powerset, kf σ with hm
  let π : J → K →+ K := fun j =>
    if j = i then DistribSMul.toAddMonoidHom K (u ^ m) else 0
  have hπi : ∀ z : K, π i z = u ^ m • z := fun z => by
    change (if i = i then DistribSMul.toAddMonoidHom K (u ^ m) else 0) z = _
    rw [ite_eq_left rfl]
    rfl
  have hπj : ∀ j, j ≠ i → ∀ z : K, π j z = 0 := fun j hj z => by
    change (if j = i then DistribSMul.toAddMonoidHom K (u ^ m) else 0) z = _
    rw [ite_eq_right hj]
    rfl
  have hH : ∀ (c' : Finset J → K) (σ : Finset J), ambH π c' σ =
      if i ∈ σ then 0 else locCechSign i (insert i σ) • u ^ m • c' (insert i σ) := by
    intro c' σ
    change ∑ j ∈ σᶜ, locCechSign j (insert j σ) • π j (c' (insert j σ)) = _
    by_cases hiσ : i ∈ σ
    · rw [ite_eq_left hiσ]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hπj j (fun e => Finset.mem_compl.mp hj (e ▸ hiσ)), smul_zero]
    · rw [ite_eq_right hiσ, Finset.sum_eq_single i (fun j _ hj => by rw [hπj j hj, smul_zero])
        (fun h => absurd (Finset.mem_compl.mpr hiσ) h), hπi]
  refine ⟨m, ambH π c, fun σ => ?_, fun σ hσ => ?_, fun τ hτ => ?_⟩
  · rw [hH]
    by_cases hiσ : i ∈ σ
    · rw [ite_eq_left hiσ]
      exact (A σ).zero_mem
    · rw [ite_eq_right hiσ]
      refine AddSubgroup.zsmul_mem _ ?_ _
      by_cases hσU : σ ⊆ U
      · exact hkf σ hσU hiσ m (Finset.single_le_sum (f := kf) (fun _ _ => Nat.zero_le _)
          (Finset.mem_powerset.mpr hσU))
      · rw [hcp (insert i σ) fun h => hσU ((Finset.subset_insert i σ).trans h.1), smul_zero]
        exact (A σ).zero_mem
  · rw [hH]
    by_cases hiσ : i ∈ σ
    · rw [ite_eq_left hiσ]
    · rw [ite_eq_right hiσ, hcp (insert i σ) fun h => hσ ⟨(Finset.subset_insert i σ).trans h.1, by
        rw [← h.2, Finset.card_insert_of_notMem hiσ]⟩, smul_zero, smul_zero]
  · have h := ambD_ambH_add π c τ
    have h0 : ambH π (ambD c) τ = 0 := by
      rw [hH]
      by_cases hiτ : i ∈ τ
      · rw [ite_eq_left hiτ]
      · rw [ite_eq_right hiτ]
        have : ambD c (insert i τ) = 0 := hdc (insert i τ) (Finset.insert_subset hi hτ)
        rw [this, smul_zero, smul_zero]
    rw [h0, add_zero] at h
    rw [ambCechD_eq_ambD, h, Finset.sum_eq_single i (fun j _ hj => hπj j hj _)
      (fun h => absurd (Finset.mem_univ i) h), hπi]

theorem ambCechExactOfUnitIdeal : AmbCechExactOfUnitIdeal.{u, v} := by
  intro R₀ _ K _ _ J _ _ U A u hA hspan hu p
  refine ambCechExactOfLocal R₀ K J U A p hA fun q hq => ?_
  have hex : ∃ i ∈ U, u i ∉ q := by
    by_contra h
    push Not at h
    have hle : Ideal.span (u '' (U : Set J)) ≤ q :=
      Ideal.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
    exact hq.ne_top (top_le_iff.mp (hspan ▸ hle))
  obtain ⟨i, hi, hiq⟩ := hex
  exact ⟨u i, hiq, ambCechUnitHomotopy R₀ K J U A p i (u i) hi hA (hu i hi)⟩

end QHKernels.CechRees

end
