module

/-
TopForms/StepRoot/StepKUnit.lean — (T1-a, one element) for the graded pieces of the Čech complex of
localised modules, torsion allowed: the one-element homotopy on the full complex.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: `PieceCompat 𝒜' 𝒢 x e` (TopForms/ProjStart/RadicalPiece.lean), a finite index type.

* `exists_cob_pow_full`: for `v = a · x i` homogeneous of degree `q` and a cocycle `c` of degree
  `n` at the position `p`, some `v^k • c` is the differential of a cochain of degree `n + k q` at
  the position `p - 1`.  (The version of `exists_cob_pow` of TopForms/ProjStart/RadicalUnit.lean
  without the distinguished index `j₀`; same proof.)
-/
public import QHKernels.TopForms.ProjStart.RadicalUnit

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v

variable {R : Type u} [CommRing R] {J : Type} {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M]
  {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M} {e : J → ℤ}

variable [LinearOrder J] [Fintype J]

/-- The one-element homotopy on the full complex; see the file header. -/
theorem exists_cob_pow_full (hC : PieceCompat 𝒜' 𝒢 x e) (i : J) {q n : ℤ} {a : R}
    (ha : a ∈ 𝒜' (q - e i)) {p : ℕ} (c : LocCechCochain x M)
    (hc : ∀ σ, c σ ∈ locCechPiece x M 𝒢 e n σ)
    (hsupp : ∀ σ : Finset J, σ.card ≠ p → c σ = 0)
    (hcoc : locCechD x M c = 0) :
    ∃ (k : ℕ) (b : LocCechCochain x M), (∀ σ, b σ ∈ locCechPiece x M 𝒢 e (n + k * q) σ) ∧
      (∀ σ : Finset J, σ.card + 1 ≠ p → b σ = 0) ∧
      locCechD x M b = (a * x i) ^ k • c := by
  classical
  have hv : a * x i ∈ 𝒜' q := mem_of_deg_eq (hC.mul_mem _ _ _ _ ha (hC.x_mem i)) (by ring)
  have hcoc' : ∀ τ : Finset J, locCechD x M c τ = 0 := fun τ => by rw [hcoc]; rfl
  -- Step 1: lift `v^K • c (σ ∪ {i})` to `M[1/x_σ]`, with one `K` for all `σ`.
  have h1 : ∀ σ : Finset J, ∃ k : ℕ, ∀ d : ℕ, ∃ w : LocCechObj x M σ,
      w ∈ locCechPiece x M 𝒢 e (n + (k + d : ℕ) * q) σ ∧
      (i ∉ σ → ∀ τ, insert i σ = τ → locCechRes x M σ τ w = (a * x i) ^ (k + d) • c τ) ∧
      (c (insert i σ) = 0 → w = 0) := by
    intro σ
    by_cases hσ : i ∈ σ ∨ c (insert i σ) = 0
    · refine ⟨0, fun d => ⟨0, zero_mem _, fun hi' τ hτ => ?_, fun _ => rfl⟩⟩
      subst hτ
      rcases hσ with h | h
      · exact absurd h hi'
      · rw [h, map_zero, smul_zero]
    · rw [not_or] at hσ
      obtain ⟨k, hk⟩ := exists_lift_piece hC ha hσ.1 (hc (insert i σ))
      refine ⟨k, fun d => ?_⟩
      obtain ⟨w, hw, hres⟩ := hk d
      exact ⟨w, hw, fun _ τ hτ => by subst hτ; exact hres, fun h => absurd h hσ.2⟩
  choose k hk using h1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ σ, k σ ≤ K :=
    ⟨Finset.univ.sup k, fun σ => Finset.le_sup (Finset.mem_univ σ)⟩
  have h2 : ∀ σ : Finset J, ∃ w : LocCechObj x M σ,
      w ∈ locCechPiece x M 𝒢 e (n + (K : ℕ) * q) σ ∧
      (i ∉ σ → ∀ τ, insert i σ = τ → locCechRes x M σ τ w = (a * x i) ^ K • c τ) ∧
      (c (insert i σ) = 0 → w = 0) := by
    intro σ
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hK σ)
    have h := hk σ d
    rw [← hd] at h
    exact h
  choose w hw hwres hw0 using h2
  let b0 : LocCechCochain x M := fun σ =>
    if i ∈ σ then 0 else locCechSign i (insert i σ) • w σ
  have hb0 : ∀ σ, b0 σ ∈ locCechPiece x M 𝒢 e (n + (K : ℕ) * q) σ := by
    intro σ
    change (if i ∈ σ then 0 else locCechSign i (insert i σ) • w σ) ∈ _
    split_ifs
    · exact zero_mem _
    · exact zsmul_mem (hw σ) _
  -- Step 2: `d b0 = v^K • c` on the `τ ∋ i`, and after restriction to `τ ∪ {i}` otherwise.
  have hA : ∀ τ : Finset J, i ∈ τ → locCechD x M b0 τ = (a * x i) ^ K • c τ := by
    intro τ hiτ
    rw [locCechD_apply, Finset.sum_eq_single i]
    · have e1 : b0 (τ.erase i) = locCechSign i (insert i (τ.erase i)) • w (τ.erase i) :=
        ite_eq_right (Finset.notMem_erase i τ)
      rw [e1, map_zsmul, hwres (τ.erase i) (Finset.notMem_erase i τ) τ (Finset.insert_erase hiτ),
        Finset.insert_erase hiτ, smul_smul, locCechSign_sq, one_smul]
    · intro l _ hl
      have e1 : b0 (τ.erase l) = 0 := ite_eq_left (Finset.mem_erase.mpr ⟨hl.symm, hiτ⟩)
      rw [e1, map_zero, zsmul_zero]
    · intro h
      exact absurd hiτ h
  have hB : ∀ τ : Finset J, i ∉ τ →
      locCechRes x M τ (insert i τ) (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ hiτ
    have hτυ : τ ⊆ insert i τ := Finset.subset_insert i τ
    have hΦ : ∀ σ' σ'' : Finset J, σ' = σ'' →
        locCechRes x M σ' (insert i τ) (c σ') = locCechRes x M σ'' (insert i τ) (c σ'') := by
      rintro _ _ rfl; rfl
    have hco := hcoc' (insert i τ)
    rw [locCechD_apply, Finset.sum_insert hiτ, hΦ _ _ (Finset.erase_insert hiτ)] at hco
    have hsum : ∑ l ∈ τ, locCechSign l (insert i τ) •
        locCechRes x M ((insert i τ).erase l) (insert i τ) (c ((insert i τ).erase l)) =
        -(locCechSign i (insert i τ) • locCechRes x M τ (insert i τ) (c τ)) :=
      eq_neg_of_add_eq_zero_right hco
    have e1 : locCechRes x M τ (insert i τ) (locCechD x M b0 τ) =
        ∑ l ∈ τ, (-(locCechSign i (insert i τ) * locCechSign l (insert i τ))) •
          ((a * x i) ^ K •
            locCechRes x M ((insert i τ).erase l) (insert i τ) (c ((insert i τ).erase l))) := by
      rw [locCechD_apply, map_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hli : l ≠ i := fun h => hiτ (h ▸ hl)
      have hil : i ∉ τ.erase l := fun h => hiτ (Finset.mem_of_mem_erase h)
      have eb : b0 (τ.erase l) = locCechSign i (insert i (τ.erase l)) • w (τ.erase l) :=
        ite_eq_right hil
      have eins : insert i (τ.erase l) = (insert i τ).erase l :=
        (Finset.erase_insert_of_ne hli.symm).symm
      have hsub : insert i (τ.erase l) ⊆ insert i τ :=
        Finset.insert_subset_insert i (Finset.erase_subset l τ)
      have er : locCechRes x M (τ.erase l) (insert i τ) (w (τ.erase l)) =
          (a * x i) ^ K •
            locCechRes x M ((insert i τ).erase l) (insert i τ) (c ((insert i τ).erase l)) := by
        rw [← locCechRes_comp_apply x M (Finset.subset_insert i (τ.erase l)) hsub,
          hwres (τ.erase l) hil _ rfl, map_smul]
        exact congrArg _ (hΦ _ _ eins)
      have hs : locCechSign l τ * locCechSign i (insert i (τ.erase l)) =
          -(locCechSign i (insert i τ) * locCechSign l (insert i τ)) := by
        have h := locCechSign_mul_erase (υ := insert i τ) (Finset.mem_insert_self i τ)
          (Finset.mem_insert_of_mem hl) hli.symm
        rw [Finset.erase_insert hiτ, ← eins] at h
        have hI := locCechSign_sq i (insert i τ)
        have hB := locCechSign_sq i (insert i (τ.erase l))
        linear_combination
          (locCechSign i (insert i τ) * locCechSign i (insert i (τ.erase l))) * h -
          (locCechSign l τ * locCechSign i (insert i (τ.erase l))) * hI -
          (locCechSign i (insert i τ) * locCechSign l (insert i τ)) * hB
      rw [map_zsmul, locCechRes_comp_apply x M (Finset.erase_subset l τ) hτυ, eb, map_zsmul,
        smul_smul, er, hs]
    have e2 : ∑ l ∈ τ, (-(locCechSign i (insert i τ) * locCechSign l (insert i τ))) •
          ((a * x i) ^ K •
            locCechRes x M ((insert i τ).erase l) (insert i τ) (c ((insert i τ).erase l))) =
        (a * x i) ^ K • locCechRes x M τ (insert i τ) (c τ) :=
      sum_sign_smul τ _ _ _ _ _ (locCechSign_sq i (insert i τ)) hsum
    rw [map_sub, e1, e2, map_smul, sub_self]
  -- Step 3: a further power of `v` kills the kernel elements.
  have h3 : ∀ τ : Finset J, ∃ k2 : ℕ, i ∉ τ →
      x i ^ k2 • (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ
    by_cases h : i ∉ τ
    · obtain ⟨k2, hk2⟩ := exists_pow_smul_eq_zero_of_res h (hB τ h)
      exact ⟨k2, fun _ => hk2⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose k2 hk2 using h3
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℕ, ∀ τ, k2 τ ≤ K2 :=
    ⟨Finset.univ.sup k2, fun τ => Finset.le_sup (Finset.mem_univ τ)⟩
  have h4 : ∀ τ : Finset J, i ∉ τ →
      (a * x i) ^ K2 • (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hK2 τ)
    rw [show (a * x i) ^ K2 = (a ^ K2 * x i ^ d) * x i ^ k2 τ by rw [hd]; ring, mul_smul,
      hk2 τ h2, smul_zero]
  refine ⟨K2 + K, fun σ => (a * x i) ^ K2 • b0 σ, fun σ => ?_, fun σ hσ => ?_, ?_⟩
  · exact piece_cast (piece_smul hC (hC.pow_mem hv K2) (hb0 σ)) (by push_cast; ring)
  · have e0 : b0 σ = 0 := by
      by_cases hiσ : i ∈ σ
      · exact ite_eq_left hiσ
      · have hc0 : c (insert i σ) = 0 := hsupp _ (by
          rw [Finset.card_insert_of_notMem hiσ]; exact hσ)
        have e1 : b0 σ = locCechSign i (insert i σ) • w σ := ite_eq_right hiσ
        rw [e1, hw0 σ hc0, zsmul_zero]
    change (a * x i) ^ K2 • b0 σ = 0
    rw [e0, smul_zero]
  · funext τ
    have ed : locCechD x M (fun σ => (a * x i) ^ K2 • b0 σ) τ =
        (a * x i) ^ K2 • locCechD x M b0 τ := by
      have e5 : (fun σ => (a * x i) ^ K2 • b0 σ : LocCechCochain x M) = (a * x i) ^ K2 • b0 := rfl
      rw [e5, map_smul]; rfl
    rw [ed, Pi.smul_apply, pow_add, mul_smul]
    by_cases hiτ : i ∈ τ
    · rw [hA τ hiτ]
    · exact sub_eq_zero.mp (by rw [← smul_sub]; exact h4 τ hiτ)

end QHKernels.RationalOmega4

end
