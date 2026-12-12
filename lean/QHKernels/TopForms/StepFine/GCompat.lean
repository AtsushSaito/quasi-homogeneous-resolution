module

/-
TopForms/StepFine/GCompat.lean — the pieces `Spec.locCechPieceG` (pieces indexed by a commutative
group `𝔐`) of the localisations of a module: the lemmas of TopForms/ProjStart/RadicalPiece.lean
(`PieceCompat`, `res_mem_piece`, `exists_lift_piece`, `exists_div_piece`, …) with the index `ℤ`
replaced by `𝔐`.  The index-free lemmas (`lmk`, `smul_pow_inj`, …) are those of that file.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.RadicalPiece
public import QHKernels.Spec.RationalOmega5Step

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v w

/-- Compatibility of the families of subgroups indexed by a commutative group `𝔐`
(`PieceCompat` of TopForms/ProjStart/RadicalPiece.lean with a general index). -/
structure GCompat {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {J : Type} {𝔐 : Type w} [AddCommGroup 𝔐] (𝒜' : 𝔐 → AddSubgroup R) (𝒢 : 𝔐 → AddSubgroup M)
    (x : J → R) (e : J → 𝔐) : Prop where
  one_mem : (1 : R) ∈ 𝒜' 0
  mul_mem : ∀ (p q : 𝔐) (a b : R), a ∈ 𝒜' p → b ∈ 𝒜' q → a * b ∈ 𝒜' (p + q)
  smul_mem : ∀ (p n : 𝔐) (a : R) (y : M), a ∈ 𝒜' p → y ∈ 𝒢 n → a • y ∈ 𝒢 (p + n)
  x_mem : ∀ j, x j ∈ 𝒜' (e j)

section Piece

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M] {𝔐 : Type w} [AddCommGroup 𝔐]
  {𝒜' : 𝔐 → AddSubgroup R} {𝒢 : 𝔐 → AddSubgroup M} {e : J → 𝔐}

omit [AddCommGroup 𝔐] in
theorem gMem_of_deg_eq {N : Type*} [AddCommGroup N] {𝒢 : 𝔐 → AddSubgroup N} {y : N} {a b : 𝔐}
    (h : y ∈ 𝒢 a) (hab : a = b) : y ∈ 𝒢 b := hab ▸ h

omit [LinearOrder J] in
theorem GCompat.pow_mem (hC : GCompat 𝒜' 𝒢 x e) {a : R} {p : 𝔐} (ha : a ∈ 𝒜' p)
    (t : ℕ) : a ^ t ∈ 𝒜' (t • p) := by
  induction t with
  | zero => rw [pow_zero, zero_smul]; exact hC.one_mem
  | succ t ih =>
    rw [pow_succ]
    exact gMem_of_deg_eq (hC.mul_mem _ _ _ _ ih ha) (by module)

omit [LinearOrder J] in
theorem GCompat.prod_mem (hC : GCompat 𝒜' 𝒢 x e) (σ : Finset J) :
    ∏ i ∈ σ, x i ∈ 𝒜' (∑ i ∈ σ, e i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hC.one_mem
  | insert i σ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hC.mul_mem _ _ _ _ (hC.x_mem i) ih

theorem gMem_piece_of_smul {n : 𝔐} {σ : Finset J} {z : LocCechObj x M σ} (t : ℕ) (m : M)
    (hm : m ∈ 𝒢 (n + t • ∑ i ∈ σ, e i)) (hz : (∏ i ∈ σ, x i) ^ t • z = lmk x M σ m) :
    z ∈ locCechPieceG x M 𝒢 e n σ :=
  AddSubgroup.subset_closure ⟨t, m, hm, hz⟩

theorem gPiece_cast {n n' : 𝔐} {σ : Finset J} {z : LocCechObj x M σ}
    (h : z ∈ locCechPieceG x M 𝒢 e n σ) (hn : n = n') : z ∈ locCechPieceG x M 𝒢 e n' σ :=
  hn ▸ h

/-- `𝒜' q · (piece n) ⊆ piece (q + n)`. -/
theorem gPiece_smul (hC : GCompat 𝒜' 𝒢 x e) {q n : 𝔐} {a : R} (ha : a ∈ 𝒜' q)
    {σ : Finset J} {z : LocCechObj x M σ} (hz : z ∈ locCechPieceG x M 𝒢 e n σ) :
    a • z ∈ locCechPieceG x M 𝒢 e (q + n) σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => a • z ∈ locCechPieceG x M 𝒢 e (q + n) σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine gMem_piece_of_smul t (a • m) (gMem_of_deg_eq (hC.smul_mem _ _ _ _ ha hm) (by module)) ?_
    rw [smul_comm, hz, map_smul]
  · rw [smul_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [smul_add]; exact add_mem h h'
  · intro y _ h
    rw [smul_neg]; exact neg_mem h

/-- The restriction maps preserve the pieces. -/
theorem gRes_mem_piece (hC : GCompat 𝒜' 𝒢 x e) {n : 𝔐} {σ τ : Finset J} (h : σ ⊆ τ)
    {z : LocCechObj x M σ} (hz : z ∈ locCechPieceG x M 𝒢 e n σ) :
    locCechRes x M σ τ z ∈ locCechPieceG x M 𝒢 e n τ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => locCechRes x M σ τ z ∈ locCechPieceG x M 𝒢 e n τ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine gMem_piece_of_smul t ((∏ i ∈ τ \ σ, x i) ^ t • m)
      (gMem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem (hC.prod_mem (τ \ σ)) t) hm) ?_) ?_
    · rw [← Finset.sum_sdiff h]; module
    · have e1 : (∏ i ∈ τ, x i) ^ t = (∏ i ∈ τ \ σ, x i) ^ t * (∏ i ∈ σ, x i) ^ t := by
        rw [← mul_pow, Finset.prod_sdiff h]
      rw [e1, mul_smul, ← map_smul, hz, locCechRes_mk x M h, map_smul]
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ h1 h2
    rw [map_add]; exact add_mem h1 h2
  · intro y _ h1
    rw [map_neg]; exact neg_mem h1

/-- For `v = a · x i`, `a ∈ 𝒜' (q - e i)`, `i ∉ σ`: every element `z` of the degree-`n` piece of
`M[1/(x_i x_σ)]` has a `k` such that for all `d` the element `v^(k+d) • z` is the restriction of
an element of the degree-`n + (k+d) q` piece of `M[1/x_σ]`. -/
theorem gExists_lift_piece (hC : GCompat 𝒜' 𝒢 x e) {q n : 𝔐} {a : R} {i : J}
    (ha : a ∈ 𝒜' (q - e i)) {σ : Finset J} (hi : i ∉ σ) {z : LocCechObj x M (insert i σ)}
    (hz : z ∈ locCechPieceG x M 𝒢 e n (insert i σ)) :
    ∃ k : ℕ, ∀ d : ℕ, ∃ w : LocCechObj x M σ, w ∈ locCechPieceG x M 𝒢 e (n + (k + d : ℕ) • q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ (k + d) • z := by
  have hv : a * x i ∈ 𝒜' q := gMem_of_deg_eq (hC.mul_mem _ _ _ _ ha (hC.x_mem i)) (by module)
  have hsub := Finset.subset_insert i σ
  suffices h : ∃ k : ℕ, ∃ w : LocCechObj x M σ, w ∈ locCechPieceG x M 𝒢 e (n + (k : ℕ) • q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ k • z by
    obtain ⟨k, w, hw, hres⟩ := h
    refine ⟨k, fun d => ⟨(a * x i) ^ d • w,
      gPiece_cast (gPiece_smul hC (hC.pow_mem hv d) hw) (by module), ?_⟩⟩
    rw [map_smul, hres, smul_smul, ← pow_add, add_comm]
  refine AddSubgroup.closure_induction
    (p := fun z _ => ∃ k : ℕ, ∃ w : LocCechObj x M σ,
      w ∈ locCechPieceG x M 𝒢 e (n + (k : ℕ) • q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ k • z) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    obtain ⟨w, hw⟩ := exists_pow_smul_eq σ t (lmk x M σ (a ^ t • m))
    refine ⟨t, w, gMem_piece_of_smul t (a ^ t • m)
      (gMem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem ha t) hm) ?_) hw, ?_⟩
    · rw [Finset.sum_insert hi]; module
    · refine smul_pow_inj (Finset.Subset.refl (insert i σ)) t ?_
      have e1 : (∏ j ∈ insert i σ, x j) ^ t = x i ^ t * (∏ j ∈ σ, x j) ^ t := by
        rw [Finset.prod_insert hi, mul_pow]
      rw [smul_comm _ ((a * x i) ^ t), hz, e1, mul_smul,
        ← map_smul (locCechRes x M σ (insert i σ)), hw, locCechRes_mk x M hsub, ← map_smul,
        ← map_smul, smul_smul, mul_pow, mul_comm]
  · exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  · rintro y y' _ _ ⟨k, w, hw, hres⟩ ⟨k', w', hw', hres'⟩
    refine ⟨k + k', (a * x i) ^ k' • w + (a * x i) ^ k • w', add_mem
      (gPiece_cast (gPiece_smul hC (hC.pow_mem hv k') hw) (by module))
      (gPiece_cast (gPiece_smul hC (hC.pow_mem hv k) hw') (by module)), ?_⟩
    rw [map_add, map_smul, map_smul, hres, hres', smul_smul, smul_smul, ← pow_add, ← pow_add,
      smul_add, add_comm k' k]
  · rintro y _ ⟨k, w, hw, hres⟩
    exact ⟨k, -w, neg_mem hw, by rw [map_neg, hres, smul_neg]⟩

/-- Division by `x j₀ ^ t` in `M[1/x_σ]`, `j₀ ∈ σ`, maps the piece of degree `n + t · e j₀` into
the piece of degree `n`. -/
theorem gExists_div_piece (hC : GCompat 𝒜' 𝒢 x e) {n : 𝔐} {j₀ : J} {σ : Finset J}
    (hj : j₀ ∈ σ) (t : ℕ) {z : LocCechObj x M σ}
    (hz : z ∈ locCechPieceG x M 𝒢 e (n + t • e j₀) σ) :
    ∃ w : LocCechObj x M σ, w ∈ locCechPieceG x M 𝒢 e n σ ∧ x j₀ ^ t • w = z := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => ∃ w : LocCechObj x M σ, w ∈ locCechPieceG x M 𝒢 e n σ ∧ x j₀ ^ t • w = z)
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨u, m, hm, hz⟩
    obtain ⟨w, hw⟩ := exists_pow_smul_eq σ (u + t)
      (lmk x M σ ((∏ i ∈ σ.erase j₀, x i) ^ t • m))
    refine ⟨w, gMem_piece_of_smul (u + t) _
      (gMem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem (hC.prod_mem (σ.erase j₀)) t) hm) ?_) hw,
      ?_⟩
    · rw [← Finset.add_sum_erase σ e hj]; module
    · refine smul_pow_inj (Finset.Subset.refl σ) (u + t) ?_
      rw [smul_comm, hw, pow_add, mul_comm, mul_smul, hz, ← map_smul, ← map_smul,
        smul_smul, ← mul_pow, Finset.mul_prod_erase σ x hj]
  · exact ⟨0, zero_mem _, smul_zero _⟩
  · rintro y y' _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', add_mem hw hw', smul_add _ _ _⟩
  · rintro y _ ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem hw, smul_neg _ _⟩

end Piece

end QHKernels.RationalOmega5

end
