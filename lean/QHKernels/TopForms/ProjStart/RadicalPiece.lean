module

/-
TopForms/ProjStart/RadicalPiece.lean — the graded pieces `Spec.locCechPiece` of the localisations of
a module with torsion: lemmas used for (T1-b) for top differentials
(`Spec.RayOmegaRadicalIff` of Spec/RationalOmega2.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting (`PieceCompat`): a ring `R` with subgroups `𝒜' n` (`n : ℤ`; `1 ∈ 𝒜' 0`,
`𝒜' p · 𝒜' q ⊆ 𝒜' (p + q)`), a module `M` with subgroups `𝒢 n` (`𝒜' p · 𝒢 n ⊆ 𝒢 (p + n)`),
elements `x j ∈ 𝒜' (e j)`.  Nothing is assumed to be a direct sum, and `M` may have torsion: the
restriction maps `M[1/x_σ] → M[1/x_τ]` need not be injective.

* `piece_smul`: `𝒜' q · (piece n) ⊆ piece (q + n)`.
* `res_mem_piece`: the restriction maps preserve the pieces.
* `exists_lift_piece`: for `v = a · x i`, `a ∈ 𝒜' (q - e i)`: every element of the piece of
  `M[1/(x_i x_σ)]` becomes, after multiplication by a power of `v`, the restriction of an element
  of a piece of `M[1/x_σ]`.
* `exists_pow_smul_eq_zero_of_res`: the kernel of `M[1/x_σ] → M[1/(x_i x_σ)]` is `x i`-power
  torsion.
* `exists_div_piece`: division by `x j₀ ^ t` in `M[1/x_σ]`, `j₀ ∈ σ`, lowers the degree by
  `t · e j₀`.
-/
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec QHKernels.CechRees

universe u v

/-- Compatibility of the families of subgroups; see the file header. -/
structure PieceCompat {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {J : Type} (𝒜' : ℤ → AddSubgroup R) (𝒢 : ℤ → AddSubgroup M) (x : J → R) (e : J → ℤ) :
    Prop where
  one_mem : (1 : R) ∈ 𝒜' 0
  mul_mem : ∀ (p q : ℤ) (a b : R), a ∈ 𝒜' p → b ∈ 𝒜' q → a * b ∈ 𝒜' (p + q)
  smul_mem : ∀ (p n : ℤ) (a : R) (y : M), a ∈ 𝒜' p → y ∈ 𝒢 n → a • y ∈ 𝒢 (p + n)
  x_mem : ∀ j, x j ∈ 𝒜' (e j)

section Loc

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]

/-- `M → M[1/x_σ]`. -/
noncomputable abbrev lmk (σ : Finset J) : M →ₗ[R] LocCechObj x M σ :=
  LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M

variable {x M}

theorem smul_pow_inj {σ τ : Finset J} (h : σ ⊆ τ) (t : ℕ) {z z' : LocCechObj x M τ}
    (hz : (∏ i ∈ σ, x i) ^ t • z = (∏ i ∈ σ, x i) ^ t • z') : z = z' := by
  have hinj := ((Module.End.isUnit_iff _).mp
    (isUnit_of_subset x M h ⟨(∏ i ∈ σ, x i) ^ t, t, rfl⟩)).1
  apply hinj
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
  exact hz

theorem exists_pow_smul_eq (σ : Finset J) (t : ℕ) (z : LocCechObj x M σ) :
    ∃ w : LocCechObj x M σ, (∏ i ∈ σ, x i) ^ t • w = z := by
  have hsurj := ((Module.End.isUnit_iff _).mp
    (isUnit_of_subset x M (Finset.Subset.refl σ) ⟨(∏ i ∈ σ, x i) ^ t, t, rfl⟩)).2
  obtain ⟨w, hw⟩ := hsurj z
  rw [Module.algebraMap_end_apply] at hw
  exact ⟨w, hw⟩

omit [LinearOrder J] in
theorem exists_pow_smul_eq_lmk (σ : Finset J) (z : LocCechObj x M σ) :
    ∃ (t : ℕ) (m : M), (∏ i ∈ σ, x i) ^ t • z = lmk x M σ m := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ σ, x i))
    (lmk x M σ) z
  obtain ⟨_, t, rfl⟩ := s
  exact ⟨t, m, hs⟩

omit [LinearOrder J] in
theorem lmk_eq_zero {σ : Finset J} {m : M} (h : lmk x M σ m = 0) :
    ∃ t : ℕ, (∏ i ∈ σ, x i) ^ t • m = 0 := by
  obtain ⟨⟨_, t, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (∏ i ∈ σ, x i)) (lmk x M σ)).mp h
  exact ⟨t, hc⟩

omit [LinearOrder J] in
theorem lmk_eq_zero_of_smul {σ : Finset J} {m : M} (t : ℕ)
    (h : (∏ i ∈ σ, x i) ^ t • m = 0) : lmk x M σ m = 0 :=
  (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ i ∈ σ, x i)) (lmk x M σ)).mpr
    ⟨⟨_, t, rfl⟩, h⟩

/-- The kernel of `M[1/x_σ] → M[1/(x_i x_σ)]` is `x i`-power torsion. -/
theorem exists_pow_smul_eq_zero_of_res {σ : Finset J} {i : J} (hi : i ∉ σ)
    {z : LocCechObj x M σ} (hz : locCechRes x M σ (insert i σ) z = 0) :
    ∃ k : ℕ, x i ^ k • z = 0 := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  have h1 : lmk x M (insert i σ) m = 0 := by
    rw [← locCechRes_mk x M (Finset.subset_insert i σ), ← hm, map_smul, hz, smul_zero]
  obtain ⟨u, hu⟩ := lmk_eq_zero h1
  rw [Finset.prod_insert hi, mul_pow, mul_smul] at hu
  refine ⟨u, smul_pow_inj (Finset.Subset.refl σ) (t + u) ?_⟩
  rw [smul_zero, smul_comm, pow_add, mul_comm, mul_smul, hm, ← map_smul, ← map_smul]
  exact lmk_eq_zero_of_smul 0 (by rw [pow_zero, one_smul, hu])

end Loc

section Piece

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M]
  {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M} {e : J → ℤ}

theorem mem_of_deg_eq {N : Type*} [AddCommGroup N] {𝒢 : ℤ → AddSubgroup N} {y : N} {a b : ℤ}
    (h : y ∈ 𝒢 a) (hab : a = b) : y ∈ 𝒢 b := hab ▸ h

omit [LinearOrder J] in
theorem PieceCompat.pow_mem (hC : PieceCompat 𝒜' 𝒢 x e) {a : R} {p : ℤ} (ha : a ∈ 𝒜' p)
    (t : ℕ) : a ^ t ∈ 𝒜' (t * p) := by
  induction t with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact hC.one_mem
  | succ t ih =>
    rw [pow_succ]
    exact mem_of_deg_eq (hC.mul_mem _ _ _ _ ih ha) (by push_cast; ring)

omit [LinearOrder J] in
theorem PieceCompat.prod_mem (hC : PieceCompat 𝒜' 𝒢 x e) (σ : Finset J) :
    ∏ i ∈ σ, x i ∈ 𝒜' (∑ i ∈ σ, e i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hC.one_mem
  | insert i σ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hC.mul_mem _ _ _ _ (hC.x_mem i) ih

omit [LinearOrder J] in
theorem mem_piece_of_smul {n : ℤ} {σ : Finset J} {z : LocCechObj x M σ} (t : ℕ) (m : M)
    (hm : m ∈ 𝒢 (n + t * ∑ i ∈ σ, e i)) (hz : (∏ i ∈ σ, x i) ^ t • z = lmk x M σ m) :
    z ∈ locCechPiece x M 𝒢 e n σ :=
  AddSubgroup.subset_closure ⟨t, m, hm, hz⟩

omit [LinearOrder J] in
theorem piece_cast {n n' : ℤ} {σ : Finset J} {z : LocCechObj x M σ}
    (h : z ∈ locCechPiece x M 𝒢 e n σ) (hn : n = n') : z ∈ locCechPiece x M 𝒢 e n' σ :=
  hn ▸ h

omit [LinearOrder J] in
/-- `𝒜' q · (piece n) ⊆ piece (q + n)`. -/
theorem piece_smul (hC : PieceCompat 𝒜' 𝒢 x e) {q n : ℤ} {a : R} (ha : a ∈ 𝒜' q)
    {σ : Finset J} {z : LocCechObj x M σ} (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    a • z ∈ locCechPiece x M 𝒢 e (q + n) σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => a • z ∈ locCechPiece x M 𝒢 e (q + n) σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine mem_piece_of_smul t (a • m) (mem_of_deg_eq (hC.smul_mem _ _ _ _ ha hm) (by ring)) ?_
    rw [smul_comm, hz, map_smul]
  · rw [smul_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [smul_add]; exact add_mem h h'
  · intro y _ h
    rw [smul_neg]; exact neg_mem h

/-- The restriction maps preserve the pieces. -/
theorem res_mem_piece (hC : PieceCompat 𝒜' 𝒢 x e) {n : ℤ} {σ τ : Finset J} (h : σ ⊆ τ)
    {z : LocCechObj x M σ} (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    locCechRes x M σ τ z ∈ locCechPiece x M 𝒢 e n τ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => locCechRes x M σ τ z ∈ locCechPiece x M 𝒢 e n τ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine mem_piece_of_smul t ((∏ i ∈ τ \ σ, x i) ^ t • m)
      (mem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem (hC.prod_mem (τ \ σ)) t) hm) ?_) ?_
    · rw [← Finset.sum_sdiff h]; ring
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
theorem exists_lift_piece (hC : PieceCompat 𝒜' 𝒢 x e) {q n : ℤ} {a : R} {i : J}
    (ha : a ∈ 𝒜' (q - e i)) {σ : Finset J} (hi : i ∉ σ) {z : LocCechObj x M (insert i σ)}
    (hz : z ∈ locCechPiece x M 𝒢 e n (insert i σ)) :
    ∃ k : ℕ, ∀ d : ℕ, ∃ w : LocCechObj x M σ, w ∈ locCechPiece x M 𝒢 e (n + (k + d : ℕ) * q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ (k + d) • z := by
  have hv : a * x i ∈ 𝒜' q := mem_of_deg_eq (hC.mul_mem _ _ _ _ ha (hC.x_mem i)) (by ring)
  have hsub := Finset.subset_insert i σ
  suffices h : ∃ k : ℕ, ∃ w : LocCechObj x M σ, w ∈ locCechPiece x M 𝒢 e (n + (k : ℕ) * q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ k • z by
    obtain ⟨k, w, hw, hres⟩ := h
    refine ⟨k, fun d => ⟨(a * x i) ^ d • w,
      piece_cast (piece_smul hC (hC.pow_mem hv d) hw) (by push_cast; ring), ?_⟩⟩
    rw [map_smul, hres, smul_smul, ← pow_add, add_comm]
  refine AddSubgroup.closure_induction
    (p := fun z _ => ∃ k : ℕ, ∃ w : LocCechObj x M σ,
      w ∈ locCechPiece x M 𝒢 e (n + (k : ℕ) * q) σ ∧
      locCechRes x M σ (insert i σ) w = (a * x i) ^ k • z) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    obtain ⟨w, hw⟩ := exists_pow_smul_eq σ t (lmk x M σ (a ^ t • m))
    refine ⟨t, w, mem_piece_of_smul t (a ^ t • m)
      (mem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem ha t) hm) ?_) hw, ?_⟩
    · rw [Finset.sum_insert hi]; ring
    · refine smul_pow_inj (Finset.Subset.refl (insert i σ)) t ?_
      have e1 : (∏ j ∈ insert i σ, x j) ^ t = x i ^ t * (∏ j ∈ σ, x j) ^ t := by
        rw [Finset.prod_insert hi, mul_pow]
      rw [smul_comm _ ((a * x i) ^ t), hz, e1, mul_smul,
        ← map_smul (locCechRes x M σ (insert i σ)), hw, locCechRes_mk x M hsub, ← map_smul,
        ← map_smul, smul_smul, mul_pow, mul_comm]
  · exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  · rintro y y' _ _ ⟨k, w, hw, hres⟩ ⟨k', w', hw', hres'⟩
    refine ⟨k + k', (a * x i) ^ k' • w + (a * x i) ^ k • w', add_mem
      (piece_cast (piece_smul hC (hC.pow_mem hv k') hw) (by push_cast; ring))
      (piece_cast (piece_smul hC (hC.pow_mem hv k) hw') (by push_cast; ring)), ?_⟩
    rw [map_add, map_smul, map_smul, hres, hres', smul_smul, smul_smul, ← pow_add, ← pow_add,
      smul_add, add_comm k' k]
  · rintro y _ ⟨k, w, hw, hres⟩
    exact ⟨k, -w, neg_mem hw, by rw [map_neg, hres, smul_neg]⟩

/-- Division by `x j₀ ^ t` in `M[1/x_σ]`, `j₀ ∈ σ`, maps the piece of degree `n + t · e j₀` into
the piece of degree `n`. -/
theorem exists_div_piece (hC : PieceCompat 𝒜' 𝒢 x e) {n : ℤ} {j₀ : J} {σ : Finset J}
    (hj : j₀ ∈ σ) (t : ℕ) {z : LocCechObj x M σ}
    (hz : z ∈ locCechPiece x M 𝒢 e (n + t * e j₀) σ) :
    ∃ w : LocCechObj x M σ, w ∈ locCechPiece x M 𝒢 e n σ ∧ x j₀ ^ t • w = z := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => ∃ w : LocCechObj x M σ, w ∈ locCechPiece x M 𝒢 e n σ ∧ x j₀ ^ t • w = z)
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨u, m, hm, hz⟩
    obtain ⟨w, hw⟩ := exists_pow_smul_eq σ (u + t)
      (lmk x M σ ((∏ i ∈ σ.erase j₀, x i) ^ t • m))
    refine ⟨w, mem_piece_of_smul (u + t) _
      (mem_of_deg_eq (hC.smul_mem _ _ _ _ (hC.pow_mem (hC.prod_mem (σ.erase j₀)) t) hm) ?_) hw,
      ?_⟩
    · rw [← Finset.add_sum_erase σ e hj]; push_cast; ring
    · refine smul_pow_inj (Finset.Subset.refl σ) (u + t) ?_
      rw [smul_comm, hw, pow_add, mul_comm, mul_smul, hz, ← map_smul, ← map_smul,
        smul_smul, ← mul_pow, Finset.mul_prod_erase σ x hj]
  · exact ⟨0, zero_mem _, smul_zero _⟩
  · rintro y y' _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', add_mem hw hw', smul_add _ _ _⟩
  · rintro y _ ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem hw, smul_neg _ _⟩

end Piece

end QHKernels.RationalOmega3

end
