module

/-
TopForms/StepRoot/StepChainCob.lean — redundancy over a base, for the graded pieces of the Čech
complex of localised modules (torsion allowed).  Generalises `exists_cob_pow` and
`locExactAtOn_of_sum` of TopForms/ProjStart/RadicalUnit.lean from the base `{j₀}` to a base
`σ₀ ∪ {j₀}`, with a relation that holds up to a power of one `x α`, `α` in the base.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `exists_cob_pow_over`: the one-element homotopy of `exists_cob_pow` (the proof is the same;
  the text of the proof is repeated because the statement there does not give the support),
  with the additional conclusion: if `c` is supported on the supersets of `σ₀` and `i ∉ σ₀`, so
  is the cochain constructed.
* `locExactOver_of_sum`: if `x j₀ ^ N · x α ^ K = Σ_{i ∈ S} a i · x i` with `α ∈ σ₀ ∪ {j₀}`,
  `S ⊆ U` disjoint from `σ₀` and homogeneous `a i`, the complex on `U ∪ {j₀}` over `σ₀ ∪ {j₀}`
  is exact in every degree `n` at every position `p`.
* `locExactOver_piece_insert_iff`, `locExactOver_piece_union_iff`: adding such elements does
  not change exactness over `σ₀`.
-/
public import QHKernels.TopForms.ProjStart.RadicalUnit
public import QHKernels.TopForms.StepRoot.StepChainOver

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M]
  {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M} {e : J → ℤ}

/-- `Cob` of RadicalUnit.lean with the additional condition that the cochain is supported on
the supersets of `σ₀`. -/
def CobOver (x : J → R) (M : Type v) [AddCommGroup M] [Module R M] (𝒢 : ℤ → AddSubgroup M)
    (e : J → ℤ) (σ₀ : Finset J) (j₀ : J) (V : Finset J) (n : ℤ) (p : ℕ)
    (c : LocCechCochain x M) (r : R) (q : ℤ) : Prop :=
  ∃ b : LocCechCochain x M, (∀ σ, b σ ∈ locCechPiece x M 𝒢 e (n + q) σ) ∧
    (∀ σ, ¬ (j₀ ∈ σ ∧ σ ⊆ V ∧ σ.card + 1 = p) → b σ = 0) ∧
    (∀ σ, ¬ σ₀ ⊆ σ → b σ = 0) ∧
    ∀ τ, τ ⊆ V → locCechD x M b τ = r • c τ

variable [Fintype J]

/-- The one-element homotopy over a base; see the file header. -/
theorem exists_cob_pow_over (hC : PieceCompat 𝒜' 𝒢 x e) {U σ₀ : Finset J} {j₀ i : J}
    (hj : j₀ ∉ U) (hi : i ∈ U) (hiσ : i ∉ σ₀) {q n : ℤ} {a : R} (ha : a ∈ 𝒜' (q - e i)) {p : ℕ}
    (c : LocCechCochain x M) (hc : ∀ σ, c σ ∈ locCechPiece x M 𝒢 e n σ)
    (hsupp : ∀ σ, ¬ (j₀ ∈ σ ∧ σ ⊆ insert j₀ U ∧ σ.card = p) → c σ = 0)
    (hsupp₀ : ∀ σ, ¬ σ₀ ⊆ σ → c σ = 0)
    (hcoc : ∀ τ, τ ⊆ insert j₀ U → locCechD x M c τ = 0) :
    ∃ k : ℕ, CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c ((a * x i) ^ k) (k * q) := by
  classical
  have hv : a * x i ∈ 𝒜' q := mem_of_deg_eq (hC.mul_mem _ _ _ _ ha (hC.x_mem i)) (by ring)
  have hij : i ≠ j₀ := fun h => hj (h ▸ hi)
  have hiV : i ∈ insert j₀ U := Finset.mem_insert_of_mem hi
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
  have hB : ∀ τ : Finset J, τ ⊆ insert j₀ U → i ∉ τ →
      locCechRes x M τ (insert i τ) (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ hτ hiτ
    have hτυ : τ ⊆ insert i τ := Finset.subset_insert i τ
    have hΦ : ∀ σ' σ'' : Finset J, σ' = σ'' →
        locCechRes x M σ' (insert i τ) (c σ') = locCechRes x M σ'' (insert i τ) (c σ'') := by
      rintro _ _ rfl; rfl
    have hco := hcoc (insert i τ) (Finset.insert_subset hiV hτ)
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
  have h3 : ∀ τ : Finset J, ∃ k2 : ℕ, τ ⊆ insert j₀ U → i ∉ τ →
      x i ^ k2 • (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ
    by_cases h : τ ⊆ insert j₀ U ∧ i ∉ τ
    · obtain ⟨k2, hk2⟩ := exists_pow_smul_eq_zero_of_res h.2 (hB τ h.1 h.2)
      exact ⟨k2, fun _ _ => hk2⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose k2 hk2 using h3
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℕ, ∀ τ, k2 τ ≤ K2 :=
    ⟨Finset.univ.sup k2, fun τ => Finset.le_sup (Finset.mem_univ τ)⟩
  have h4 : ∀ τ : Finset J, τ ⊆ insert j₀ U → i ∉ τ →
      (a * x i) ^ K2 • (locCechD x M b0 τ - (a * x i) ^ K • c τ) = 0 := by
    intro τ h1 h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hK2 τ)
    rw [show (a * x i) ^ K2 = (a ^ K2 * x i ^ d) * x i ^ k2 τ by rw [hd]; ring, mul_smul,
      hk2 τ h1 h2, smul_zero]
  refine ⟨K2 + K, fun σ => (a * x i) ^ K2 • b0 σ, fun σ => ?_, fun σ hσ => ?_, fun σ hσ => ?_,
    fun τ hτ => ?_⟩
  · exact piece_cast (piece_smul hC (hC.pow_mem hv K2) (hb0 σ)) (by push_cast; ring)
  · have e0 : b0 σ = 0 := by
      by_cases hiσ : i ∈ σ
      · exact ite_eq_left hiσ
      · have hc0 : c (insert i σ) = 0 := hsupp _ fun h' => hσ
          ⟨(Finset.mem_insert.mp h'.1).resolve_left fun h => hij h.symm,
            (Finset.subset_insert i σ).trans h'.2.1,
            by rw [← h'.2.2, Finset.card_insert_of_notMem hiσ]⟩
        have e1 : b0 σ = locCechSign i (insert i σ) • w σ := ite_eq_right hiσ
        rw [e1, hw0 σ hc0, zsmul_zero]
    change (a * x i) ^ K2 • b0 σ = 0
    rw [e0, smul_zero]
  · have e0 : b0 σ = 0 := by
      by_cases hiσ' : i ∈ σ
      · exact ite_eq_left hiσ'
      · have hc0 : c (insert i σ) = 0 := hsupp₀ _ fun h' => hσ fun l hl =>
          (Finset.mem_insert.mp (h' hl)).resolve_left fun h => hiσ (h ▸ hl)
        have e1 : b0 σ = locCechSign i (insert i σ) • w σ := ite_eq_right hiσ'
        rw [e1, hw0 σ hc0, zsmul_zero]
    change (a * x i) ^ K2 • b0 σ = 0
    rw [e0, smul_zero]
  · have ed : locCechD x M (fun σ => (a * x i) ^ K2 • b0 σ) τ =
        (a * x i) ^ K2 • locCechD x M b0 τ := by
      have e5 : (fun σ => (a * x i) ^ K2 • b0 σ : LocCechCochain x M) = (a * x i) ^ K2 • b0 := rfl
      rw [e5, map_smul]; rfl
    rw [ed, pow_add, mul_smul]
    by_cases hiτ : i ∈ τ
    · rw [hA τ hiτ]
    · exact sub_eq_zero.mp (by rw [← smul_sub]; exact h4 τ hτ hiτ)

/-- See the file header. -/
theorem locExactOver_of_sum (hC : PieceCompat 𝒜' 𝒢 x e) {U σ₀ S : Finset J} {j₀ α : J}
    (hj : j₀ ∉ U) (hS : S ⊆ U) (hSσ : ∀ i ∈ S, i ∉ σ₀) (hα : α ∈ insert j₀ σ₀) (N K : ℕ)
    (a : J → R) (ha : ∀ i, a i ∈ 𝒜' (N * e j₀ + K * e α - e i))
    (hsum : x j₀ ^ N * x α ^ K = ∑ i ∈ S, a i * x i) (n : ℤ) (p : ℕ) :
    LocExactOver x M (insert j₀ σ₀) (insert j₀ U) (locCechPiece x M 𝒢 e n) p := by
  intro c hc hsupp hcoc
  have hsupp' : ∀ σ, ¬ (j₀ ∈ σ ∧ σ ⊆ insert j₀ U ∧ σ.card = p) → c σ = 0 := fun σ h =>
    hsupp σ fun h' => h ⟨h'.1 (Finset.mem_insert_self j₀ σ₀), h'.2⟩
  have hsupp₀ : ∀ σ, ¬ σ₀ ⊆ σ → c σ = 0 := fun σ h =>
    hsupp σ fun h' => h ((Finset.subset_insert j₀ σ₀).trans h'.1)
  have hC0 : ∀ q, CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c 0 q := fun q =>
    ⟨0, fun σ => zero_mem _, fun σ _ => rfl, fun σ _ => rfl,
      fun τ _ => by rw [map_zero, zero_smul]; rfl⟩
  have hCadd : ∀ r r' q, CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c r q →
      CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c r' q →
      CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c (r + r') q := by
    rintro r r' q ⟨b, hb, hbs, hb0, hbd⟩ ⟨b', hb', hbs', hb0', hbd'⟩
    exact ⟨b + b', fun σ => add_mem (hb σ) (hb' σ),
      fun σ h => by rw [Pi.add_apply, hbs σ h, hbs' σ h, add_zero],
      fun σ h => by rw [Pi.add_apply, hb0 σ h, hb0' σ h, add_zero],
      fun τ hτ => by rw [map_add, Pi.add_apply, hbd τ hτ, hbd' τ hτ, add_smul]⟩
  have hCmul : ∀ a' q' r q, a' ∈ 𝒜' q' → CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c r q →
      CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c (a' * r) (q' + q) := by
    rintro a' q' r q ha' ⟨b, hb, hbs, hb0, hbd⟩
    exact ⟨a' • b, fun σ => piece_cast (piece_smul hC ha' (hb σ)) (by ring),
      fun σ h => by rw [Pi.smul_apply, hbs σ h, smul_zero],
      fun σ h => by rw [Pi.smul_apply, hb0 σ h, smul_zero],
      fun τ hτ => by rw [map_smul, Pi.smul_apply, hbd τ hτ, mul_smul]⟩
  have hv : ∀ i, a i * x i ∈ 𝒜' (N * e j₀ + K * e α) := fun i =>
    mem_of_deg_eq (hC.mul_mem _ _ _ _ (ha i) (hC.x_mem i)) (by ring)
  obtain ⟨k, b, hb, hbs, hbs₀, hbd⟩ := cob_sum_pow hC
    (CobOver x M 𝒢 e σ₀ j₀ (insert j₀ U) n p c) hC0 hCadd
    hCmul (fun i => a i * x i) (N * e j₀ + K * e α) hv S
    (fun i hi => exists_cob_pow_over hC hj (hS hi) (hSσ i hi) (ha i) c hc hsupp' hsupp₀ hcoc)
  rw [← hsum, mul_pow, ← pow_mul, ← pow_mul] at hbd
  have hb0 : ∀ ρ : Finset J, ¬ insert j₀ σ₀ ⊆ ρ → b ρ = 0 := by
    intro ρ h
    by_cases h1 : j₀ ∈ ρ
    · exact hbs₀ ρ fun h2 => h (Finset.insert_subset h1 h2)
    · exact hbs ρ fun h' => h1 h'.1
  have hinj : ∀ (σ : Finset J), insert j₀ σ₀ ⊆ σ → ∀ z z' : LocCechObj x M σ,
      x j₀ ^ (N * k) • x α ^ (K * k) • z = x j₀ ^ (N * k) • x α ^ (K * k) • z' → z = z' := by
    intro σ hσ z z' h
    refine smul_pow_inj (σ := {α}) (Finset.singleton_subset_iff.mpr (hσ hα)) (K * k) ?_
    refine smul_pow_inj (σ := {j₀})
      (Finset.singleton_subset_iff.mpr (hσ (Finset.mem_insert_self j₀ σ₀))) (N * k) ?_
    rw [Finset.prod_singleton, Finset.prod_singleton]
    exact h
  have hdiv : ∀ σ : Finset J, ∃ w : LocCechObj x M σ, w ∈ locCechPiece x M 𝒢 e n σ ∧
      (insert j₀ σ₀ ⊆ σ → x j₀ ^ (N * k) • x α ^ (K * k) • w = b σ) ∧
      (¬ insert j₀ σ₀ ⊆ σ → w = 0) := by
    intro σ
    by_cases hσ : insert j₀ σ₀ ⊆ σ
    · obtain ⟨w1, hw1, hw1'⟩ := exists_div_piece hC (hσ (Finset.mem_insert_self j₀ σ₀)) (N * k)
        (n := n + ((K * k : ℕ) : ℤ) * e α) (piece_cast (hb σ) (by push_cast; ring))
      obtain ⟨w, hw, hw'⟩ := exists_div_piece hC (hσ hα) (K * k) hw1
      exact ⟨w, hw, fun _ => by rw [hw', hw1'], fun h => absurd hσ h⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hσ, fun _ => rfl⟩
  choose w hw hw1 hw2 using hdiv
  refine ⟨w, hw, fun σ h => ?_, fun τ hτ => ?_⟩
  · by_cases hσ : insert j₀ σ₀ ⊆ σ
    · refine hinj σ hσ _ _ ?_
      rw [hw1 σ hσ, hbs σ fun h' => h ⟨hσ, h'.2⟩, smul_zero, smul_zero]
    · exact hw2 σ hσ
  · by_cases hjτ : insert j₀ σ₀ ⊆ τ
    · refine hinj τ hjτ _ _ ?_
      have e1 : locCechD x M (x j₀ ^ (N * k) • x α ^ (K * k) • w) τ = locCechD x M b τ :=
        locCechD_congr fun l _ => by
          rw [Pi.smul_apply, Pi.smul_apply]
          by_cases h : insert j₀ σ₀ ⊆ τ.erase l
          · exact hw1 _ h
          · rw [hw2 _ h, smul_zero, smul_zero, hb0 _ h]
      rw [← mul_smul (x j₀ ^ (N * k)) (x α ^ (K * k)) (c τ), ← hbd τ hτ, ← e1, map_smul, map_smul,
        Pi.smul_apply, Pi.smul_apply]
    · rw [hsupp τ fun h' => hjτ h'.1, locCechD_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hw2 _ fun h => hjτ (h.trans (Finset.erase_subset l τ)), map_zero, zsmul_zero]

/-- One element: adding `j₀` with such a relation does not change exactness over `σ₀`. -/
theorem locExactOver_piece_insert_iff (hC : PieceCompat 𝒜' 𝒢 x e) {U σ₀ S : Finset J}
    {j₀ α : J} (hj : j₀ ∉ U) (hS : S ⊆ U) (hSσ : ∀ i ∈ S, i ∉ σ₀) (hα : α ∈ insert j₀ σ₀)
    (N K : ℕ) (a : J → R) (ha : ∀ i, a i ∈ 𝒜' (N * e j₀ + K * e α - e i))
    (hsum : x j₀ ^ N * x α ^ K = ∑ i ∈ S, a i * x i) (n : ℤ) (p : ℕ) :
    LocExactOver x M σ₀ (insert j₀ U) (locCechPiece x M 𝒢 e n) p ↔
      LocExactOver x M σ₀ U (locCechPiece x M 𝒢 e n) p :=
  locExactOver_insert_iff hj (fun _ _ h _ hz => res_mem_piece hC h hz)
    (fun q => locExactOver_of_sum hC hj hS hSσ hα N K a ha hsum n q) p

/-- "`x j` is redundant on `U` over the base `σ₀`": `x j ^ N · x α ^ K = Σ_{i ∈ S} a i · x i`
with `α ∈ σ₀ ∪ {j}`, `S ⊆ U` disjoint from `σ₀`, and `a i` homogeneous of the right degree. -/
def RedundantOver (𝒜' : ℤ → AddSubgroup R) (x : J → R) (e : J → ℤ) (σ₀ U : Finset J) (j : J) :
    Prop :=
  ∃ (S : Finset J) (α : J) (N K : ℕ) (a : J → R), S ⊆ U ∧ (∀ i ∈ S, i ∉ σ₀) ∧
    α ∈ insert j σ₀ ∧ (∀ i, a i ∈ 𝒜' (N * e j + K * e α - e i)) ∧
    x j ^ N * x α ^ K = ∑ i ∈ S, a i * x i

/-- Adding redundant elements does not change exactness over `σ₀`. -/
theorem locExactOver_piece_union_iff (hC : PieceCompat 𝒜' 𝒢 x e) (σ₀ U W : Finset J)
    (hW : ∀ j ∈ W, RedundantOver 𝒜' x e σ₀ U j) (n : ℤ) (p : ℕ) :
    LocExactOver x M σ₀ (U ∪ W) (locCechPiece x M 𝒢 e n) p ↔
      LocExactOver x M σ₀ U (locCechPiece x M 𝒢 e n) p := by
  classical
  induction W using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert j W hjW ih =>
    have ih' := ih fun j' hj' => hW j' (Finset.mem_insert_of_mem hj')
    rw [Finset.union_insert]
    by_cases hmem : j ∈ U ∪ W
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih'
    · obtain ⟨S, α, N, K, a, hS, hSσ, hα, ha, hsum⟩ := hW j (Finset.mem_insert_self j W)
      exact (locExactOver_piece_insert_iff hC hmem (hS.trans Finset.subset_union_left) hSσ hα
        N K a ha hsum n p).trans ih'

end QHKernels.RationalOmega4

end
