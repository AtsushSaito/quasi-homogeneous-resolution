module

/-
TopForms/StepFine/GUnit.lean — (T1-a) and (T1-b) for the pieces `Spec.locCechPieceG` (indexed by a
commutative group `𝔐`) of the Čech complex of localised modules, torsion allowed: the theorems of
TopForms/ProjStart/RadicalUnit.lean (`cob_sum_pow`, `exists_cob_pow`, `locExactAtOn_of_sum`,
`locExactOn_piece_insert_iff`, `locExactOn_piece_union_iff`, `locExactOn_piece_radical_iff`) with
the index `ℤ` replaced by `𝔐`.  `LocExactOn`, `LocExactAtOn` and the chase are those of
TopForms/ProjStart/RadicalChase.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.RadicalUnit
public import QHKernels.TopForms.StepFine.GCompat

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v w

variable {R : Type u} [CommRing R] {J : Type} {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M] {𝔐 : Type w} [AddCommGroup 𝔐]
  {𝒜' : 𝔐 → AddSubgroup R} {𝒢 : 𝔐 → AddSubgroup M} {e : J → 𝔐}

/-- If a property `C r q` of ring elements and degrees is closed under sums and under
multiplication by homogeneous elements, and holds for a power of each `v i` (`i ∈ S`, `v i`
homogeneous of degree `q`), it holds for a power of `Σ_{i ∈ S} v i`. -/
theorem gCob_sum_pow (hC : GCompat 𝒜' 𝒢 x e) (C : R → 𝔐 → Prop)
    (hC0 : ∀ q, C 0 q) (hCadd : ∀ r r' q, C r q → C r' q → C (r + r') q)
    (hCmul : ∀ a q' r q, a ∈ 𝒜' q' → C r q → C (a * r) (q' + q))
    {I : Type*} (v : I → R) (q : 𝔐) (hv : ∀ i, v i ∈ 𝒜' q) (S : Finset I)
    (hS : ∀ i ∈ S, ∃ k : ℕ, C (v i ^ k) (k • q)) :
    ∃ k : ℕ, C ((∑ i ∈ S, v i) ^ k) (k • q) := by
  classical
  have hcast : ∀ {r : R} {q q' : 𝔐}, C r q → q = q' → C r q' := fun h e => e ▸ h
  have hsum : ∀ (T : Finset ℕ) (f : ℕ → R) (q' : 𝔐), (∀ m ∈ T, C (f m) q') →
      C (∑ m ∈ T, f m) q' := by
    intro T f q' h
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hC0 q'
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact hCadd _ _ _ (h a (Finset.mem_insert_self a T))
        (ih fun m hm => h m (Finset.mem_insert_of_mem hm))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by rw [Finset.sum_empty, pow_one]; exact hC0 _⟩
  | insert i S hi ih =>
    obtain ⟨k1, h1⟩ := hS i (Finset.mem_insert_self i S)
    obtain ⟨k2, h2⟩ := ih fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hs : ∑ j ∈ S, v j ∈ 𝒜' q := sum_mem fun j _ => hv j
    refine ⟨k1 + k2, ?_⟩
    rw [Finset.sum_insert hi, add_pow]
    refine hsum _ _ _ fun m hm => ?_
    have hn : (((k1 + k2).choose m : ℕ) : R) ∈ 𝒜' 0 := by
      rw [← nsmul_one]; exact nsmul_mem hC.one_mem _
    have key : ∀ r : ℕ, m + r = k1 + k2 →
        C (v i ^ m * (∑ j ∈ S, v j) ^ r) ((k1 + k2) • q) := by
      intro r hmr
      by_cases hk : k1 ≤ m
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have h3 := hCmul _ _ _ _
          (hC.mul_mem _ _ _ _ (hC.pow_mem (hv i) d) (hC.pow_mem hs r)) h1
        rw [show v i ^ (k1 + d) * (∑ j ∈ S, v j) ^ r =
          v i ^ d * (∑ j ∈ S, v j) ^ r * v i ^ k1 by ring]
        refine hcast h3 ?_
        have e2 : k2 = d + r := by omega
        rw [e2]; module
      · have hk2 : k2 ≤ r := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
        have h3 := hCmul _ _ _ _
          (hC.mul_mem _ _ _ _ (hC.pow_mem (hv i) m) (hC.pow_mem hs d)) h2
        rw [show v i ^ m * (∑ j ∈ S, v j) ^ (k2 + d) =
          v i ^ m * (∑ j ∈ S, v j) ^ d * (∑ j ∈ S, v j) ^ k2 by ring]
        refine hcast h3 ?_
        have e2 : k1 = m + d := by omega
        rw [e2]; module
    have h4 := hCmul _ _ _ _ hn (key (k1 + k2 - m)
      (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
    rw [mul_comm]
    exact hcast h4 (zero_add _)

variable [LinearOrder J]

/-- "`r • c` is the differential of a cochain of degree `n + q` supported on the subsets of `V`
containing `j₀`, of cardinality `p - 1`". -/
def GCob (x : J → R) (M : Type v) [AddCommGroup M] [Module R M] (𝒢 : 𝔐 → AddSubgroup M)
    (e : J → 𝔐) (j₀ : J) (V : Finset J) (n : 𝔐) (p : ℕ) (c : LocCechCochain x M) (r : R)
    (q : 𝔐) : Prop :=
  ∃ b : LocCechCochain x M, (∀ σ, b σ ∈ locCechPieceG x M 𝒢 e (n + q) σ) ∧
    (∀ σ, ¬ (j₀ ∈ σ ∧ σ ⊆ V ∧ σ.card + 1 = p) → b σ = 0) ∧
    ∀ τ, τ ⊆ V → locCechD x M b τ = r • c τ

variable [Fintype J]

/-- The one-element homotopy; see the file header. -/
theorem gExists_cob_pow (hC : GCompat 𝒜' 𝒢 x e) {U : Finset J} {j₀ i : J} (hj : j₀ ∉ U)
    (hi : i ∈ U) {q n : 𝔐} {a : R} (ha : a ∈ 𝒜' (q - e i)) {p : ℕ} (c : LocCechCochain x M)
    (hc : ∀ σ, c σ ∈ locCechPieceG x M 𝒢 e n σ)
    (hsupp : ∀ σ, ¬ (j₀ ∈ σ ∧ σ ⊆ insert j₀ U ∧ σ.card = p) → c σ = 0)
    (hcoc : ∀ τ, τ ⊆ insert j₀ U → locCechD x M c τ = 0) :
    ∃ k : ℕ, GCob x M 𝒢 e j₀ (insert j₀ U) n p c ((a * x i) ^ k) (k • q) := by
  classical
  have hv : a * x i ∈ 𝒜' q := gMem_of_deg_eq (hC.mul_mem _ _ _ _ ha (hC.x_mem i)) (by module)
  have hij : i ≠ j₀ := fun h => hj (h ▸ hi)
  have hiV : i ∈ insert j₀ U := Finset.mem_insert_of_mem hi
  -- Step 1: lift `v^K • c (σ ∪ {i})` to `M[1/x_σ]`, with one `K` for all `σ`.
  have h1 : ∀ σ : Finset J, ∃ k : ℕ, ∀ d : ℕ, ∃ w : LocCechObj x M σ,
      w ∈ locCechPieceG x M 𝒢 e (n + (k + d : ℕ) • q) σ ∧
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
      obtain ⟨k, hk⟩ := gExists_lift_piece hC ha hσ.1 (hc (insert i σ))
      refine ⟨k, fun d => ?_⟩
      obtain ⟨w, hw, hres⟩ := hk d
      exact ⟨w, hw, fun _ τ hτ => by subst hτ; exact hres, fun h => absurd h hσ.2⟩
  choose k hk using h1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ σ, k σ ≤ K :=
    ⟨Finset.univ.sup k, fun σ => Finset.le_sup (Finset.mem_univ σ)⟩
  have h2 : ∀ σ : Finset J, ∃ w : LocCechObj x M σ,
      w ∈ locCechPieceG x M 𝒢 e (n + (K : ℕ) • q) σ ∧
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
  have hb0 : ∀ σ, b0 σ ∈ locCechPieceG x M 𝒢 e (n + (K : ℕ) • q) σ := by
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
  refine ⟨K2 + K, fun σ => (a * x i) ^ K2 • b0 σ, fun σ => ?_, fun σ hσ => ?_, fun τ hτ => ?_⟩
  · exact gPiece_cast (gPiece_smul hC (hC.pow_mem hv K2) (hb0 σ)) (by module)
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
  · have ed : locCechD x M (fun σ => (a * x i) ^ K2 • b0 σ) τ =
        (a * x i) ^ K2 • locCechD x M b0 τ := by
      have e5 : (fun σ => (a * x i) ^ K2 • b0 σ : LocCechCochain x M) = (a * x i) ^ K2 • b0 := rfl
      rw [e5, map_smul]; rfl
    rw [ed, pow_add, mul_smul]
    by_cases hiτ : i ∈ τ
    · rw [hA τ hiτ]
    · exact sub_eq_zero.mp (by rw [← smul_sub]; exact h4 τ hτ hiτ)

/-- If `x j₀ ^ N = Σ_{i ∈ U} a i · x i` with `a i` homogeneous of degree `N · e j₀ - e i`, the
complex of the cochains supported on the subsets of `U ∪ {j₀}` containing `j₀` is exact in every
degree `n` at every position `p`. -/
theorem gLocExactAtOn_of_sum (hC : GCompat 𝒜' 𝒢 x e) {U : Finset J} {j₀ : J} (hj : j₀ ∉ U)
    (N : ℕ) (a : J → R) (ha : ∀ i, a i ∈ 𝒜' (N • e j₀ - e i))
    (hsum : x j₀ ^ N = ∑ i ∈ U, a i * x i) (n : 𝔐) (p : ℕ) :
    LocExactAtOn x M j₀ (insert j₀ U) (locCechPieceG x M 𝒢 e n) p := by
  intro c hc hsupp hcoc
  have hC0 : ∀ q, GCob x M 𝒢 e j₀ (insert j₀ U) n p c 0 q := fun q =>
    ⟨0, fun σ => zero_mem _, fun σ _ => rfl, fun τ _ => by rw [map_zero, zero_smul]; rfl⟩
  have hCadd : ∀ r r' q, GCob x M 𝒢 e j₀ (insert j₀ U) n p c r q →
      GCob x M 𝒢 e j₀ (insert j₀ U) n p c r' q →
      GCob x M 𝒢 e j₀ (insert j₀ U) n p c (r + r') q := by
    rintro r r' q ⟨b, hb, hbs, hbd⟩ ⟨b', hb', hbs', hbd'⟩
    exact ⟨b + b', fun σ => add_mem (hb σ) (hb' σ),
      fun σ h => by rw [Pi.add_apply, hbs σ h, hbs' σ h, add_zero],
      fun τ hτ => by rw [map_add, Pi.add_apply, hbd τ hτ, hbd' τ hτ, add_smul]⟩
  have hCmul : ∀ a' q' r q, a' ∈ 𝒜' q' → GCob x M 𝒢 e j₀ (insert j₀ U) n p c r q →
      GCob x M 𝒢 e j₀ (insert j₀ U) n p c (a' * r) (q' + q) := by
    rintro a' q' r q ha' ⟨b, hb, hbs, hbd⟩
    exact ⟨a' • b, fun σ => gPiece_cast (gPiece_smul hC ha' (hb σ)) (by module),
      fun σ h => by rw [Pi.smul_apply, hbs σ h, smul_zero],
      fun τ hτ => by rw [map_smul, Pi.smul_apply, hbd τ hτ, mul_smul]⟩
  have hv : ∀ i, a i * x i ∈ 𝒜' (N • e j₀) := fun i =>
    gMem_of_deg_eq (hC.mul_mem _ _ _ _ (ha i) (hC.x_mem i)) (by module)
  obtain ⟨k, b, hb, hbs, hbd⟩ := gCob_sum_pow hC (GCob x M 𝒢 e j₀ (insert j₀ U) n p c) hC0 hCadd
    hCmul (fun i => a i * x i) (N • e j₀) hv U
    (fun i hi => gExists_cob_pow hC hj hi (ha i) c hc hsupp hcoc)
  rw [← hsum, ← pow_mul] at hbd
  have hdiv : ∀ σ : Finset J, ∃ w : LocCechObj x M σ, w ∈ locCechPieceG x M 𝒢 e n σ ∧
      (j₀ ∈ σ → x j₀ ^ (N * k) • w = b σ) ∧ (j₀ ∉ σ → w = 0) := by
    intro σ
    by_cases hσ : j₀ ∈ σ
    · obtain ⟨w, hw, hw'⟩ := gExists_div_piece hC hσ (N * k)
        (gPiece_cast (hb σ) (by module))
      exact ⟨w, hw, fun _ => hw', fun h => absurd hσ h⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hσ, fun _ => rfl⟩
  choose w hw hw1 hw2 using hdiv
  refine ⟨w, hw, fun σ h => ?_, fun τ hτ => ?_⟩
  · by_cases hσ : j₀ ∈ σ
    · refine smul_pow_inj (σ := {j₀}) (Finset.singleton_subset_iff.mpr hσ) (N * k) ?_
      rw [Finset.prod_singleton, hw1 σ hσ, hbs σ h, smul_zero]
    · exact hw2 σ hσ
  · by_cases hjτ : j₀ ∈ τ
    · refine smul_pow_inj (σ := {j₀}) (Finset.singleton_subset_iff.mpr hjτ) (N * k) ?_
      have e1 : locCechD x M (x j₀ ^ (N * k) • w) τ = locCechD x M b τ :=
        locCechD_congr fun l _ => by
          rw [Pi.smul_apply]
          by_cases h : j₀ ∈ τ.erase l
          · exact hw1 _ h
          · rw [hw2 _ h, smul_zero, hbs _ fun h' => h h'.1]
      rw [Finset.prod_singleton, ← hbd τ hτ, ← e1, map_smul, Pi.smul_apply]
    · rw [hsupp τ fun h' => hjτ h'.1, locCechD_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hw2 _ fun h => hjτ (Finset.mem_of_mem_erase h), map_zero, zsmul_zero]

/-- (T1-b, one element.) -/
theorem gLocExactOn_piece_insert_iff (hC : GCompat 𝒜' 𝒢 x e) {U : Finset J} {j₀ : J}
    (hj : j₀ ∉ U) (N : ℕ) (a : J → R) (ha : ∀ i, a i ∈ 𝒜' (N • e j₀ - e i))
    (hsum : x j₀ ^ N = ∑ i ∈ U, a i * x i) (n : 𝔐) (p : ℕ) :
    LocExactOn x M (insert j₀ U) (locCechPieceG x M 𝒢 e n) p ↔
      LocExactOn x M U (locCechPieceG x M 𝒢 e n) p :=
  locExactOn_insert_iff hj (fun _ _ h _ hz => gRes_mem_piece hC h hz)
    (fun q => gLocExactAtOn_of_sum hC hj N a ha hsum n q) p

/-- (T1-b.)  Adding elements a power of which is a combination of the `x i`, `i ∈ U`, with
homogeneous coefficients does not change exactness. -/
theorem gLocExactOn_piece_union_iff (hC : GCompat 𝒜' 𝒢 x e) (U W : Finset J)
    (hW : ∀ j ∈ W, ∃ (N : ℕ) (a : J → R), (∀ i, a i ∈ 𝒜' (N • e j - e i)) ∧
      x j ^ N = ∑ i ∈ U, a i * x i) (n : 𝔐) (p : ℕ) :
    LocExactOn x M (U ∪ W) (locCechPieceG x M 𝒢 e n) p ↔
      LocExactOn x M U (locCechPieceG x M 𝒢 e n) p := by
  classical
  induction W using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert j W hjW ih =>
    have ih' := ih fun j' hj' => hW j' (Finset.mem_insert_of_mem hj')
    rw [Finset.union_insert]
    by_cases hmem : j ∈ U ∪ W
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih'
    · obtain ⟨N, a, ha, hsum⟩ := hW j (Finset.mem_insert_self j W)
      refine (gLocExactOn_piece_insert_iff hC hmem N (fun i => if i ∈ U then a i else 0)
        (fun i => ?_) ?_ n p).trans ih'
      · split_ifs
        · exact ha i
        · exact zero_mem _
      · rw [hsum]
        refine (Finset.sum_congr rfl fun i hi => ?_).trans
          (Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_)
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi, zero_mul]

/-- (T1-b.)  Exactness on `U` and on `U'` agree when a power of every `x j`, `j ∈ U'`, is a
combination of the `x i`, `i ∈ U`, with homogeneous coefficients, and conversely. -/
theorem gLocExactOn_piece_radical_iff (hC : GCompat 𝒜' 𝒢 x e) (U U' : Finset J)
    (h : ∀ j ∈ U', ∃ (N : ℕ) (a : J → R), (∀ i, a i ∈ 𝒜' (N • e j - e i)) ∧
      x j ^ N = ∑ i ∈ U, a i * x i)
    (h' : ∀ j ∈ U, ∃ (N : ℕ) (a : J → R), (∀ i, a i ∈ 𝒜' (N • e j - e i)) ∧
      x j ^ N = ∑ i ∈ U', a i * x i) (n : 𝔐) (p : ℕ) :
    LocExactOn x M U (locCechPieceG x M 𝒢 e n) p ↔
      LocExactOn x M U' (locCechPieceG x M 𝒢 e n) p := by
  rw [← gLocExactOn_piece_union_iff hC U U' h n p, ← gLocExactOn_piece_union_iff hC U' U h' n p,
    Finset.union_comm]

end QHKernels.RationalOmega5

end
