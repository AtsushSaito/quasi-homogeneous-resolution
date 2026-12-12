module

/-
TopForms/Hypersurface/Twist.lean — `Spec.LocCechTwistIff`: transfer of exactness of the augmented Čech
complex (positions `≥ 2`) along a linear map `ρ : M → R` that is an isomorphism of degree `a`
after inverting any `x j`; and the form used for the hypersurface (`locCechExactAt_genPiece_iff`:
a module with generators `ε i` and `ρ (ε i) = v i`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega
public import QHKernels.Foundations.CechRees.Complex
public import QHKernels.StructureSheaf.Bridge

@[expose] public section

namespace QHKernels.RationalOmega

open QHKernels.Spec QHKernels.CechRees

universe u v w

section Transfer

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]

theorem locCechD_eq_zero_of_erase (c : LocCechCochain x M) (τ : Finset J)
    (h : ∀ i ∈ τ, c (τ.erase i) = 0) : locCechD x M c τ = 0 := by
  rw [locCechD_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h i hi, map_zero, zsmul_zero]

theorem map_locCechD (φ : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj x N σ)
    (c : LocCechCochain x M) (τ : Finset J)
    (hres : ∀ i ∈ τ, ∀ z, φ τ (locCechRes x M (τ.erase i) τ z) =
      locCechRes x N (τ.erase i) τ (φ (τ.erase i) z)) :
    φ τ (locCechD x M c τ) = locCechD x N (fun σ => φ σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_zsmul, hres i hi]

/-- Transfer of exactness at the positions `p ≥ 2` along a family of additive maps that are
bijective between the pieces on the non-empty subsets and compatible with the restrictions. -/
theorem locCechExactAt_iff_of_maps
    (φ : ∀ σ : Finset J, LocCechObj x M σ →+ LocCechObj x N σ)
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (H : ∀ σ : Finset J, AddSubgroup (LocCechObj x N σ))
    (hinj : ∀ σ : Finset J, σ.Nonempty → Function.Injective (φ σ))
    (hG : ∀ σ : Finset J, σ.Nonempty → ∀ z ∈ G σ, φ σ z ∈ H σ)
    (hH : ∀ σ : Finset J, σ.Nonempty → ∀ w ∈ H σ, ∃ z ∈ G σ, φ σ z = w)
    (hres : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ z,
      φ τ (locCechRes x M σ τ z) = locCechRes x N σ τ (φ σ z))
    (p : ℕ) (hp : 2 ≤ p) : LocCechExactAt x M G p ↔ LocCechExactAt x N H p := by
  classical
  have hne : ∀ σ : Finset J, 1 ≤ σ.card → σ.Nonempty := fun σ h =>
    Finset.card_pos.mp h
  have hcomm : ∀ (c : LocCechCochain x M) (τ : Finset J), 2 ≤ τ.card →
      φ τ (locCechD x M c τ) = locCechD x N (fun σ => φ σ (c σ)) τ := fun c τ hτ =>
    map_locCechD x φ c τ fun i hi z => hres _ _
      (hne _ (by rw [Finset.card_erase_of_mem hi]; omega)) (Finset.erase_subset i τ) z
  constructor
  · intro h c hcH hcp hdc
    have hex : ∀ σ : Finset J, ∃ z ∈ G σ, φ σ z = c σ ∧ (σ.card ≠ p → z = 0) := by
      intro σ
      by_cases hσ : σ.card = p
      · obtain ⟨z, hz, hzc⟩ := hH σ (hne σ (by omega)) (c σ) (hcH σ)
        exact ⟨z, hz, hzc, fun h => absurd hσ h⟩
      · exact ⟨0, zero_mem _, by rw [map_zero, hcp σ hσ], fun _ => rfl⟩
    choose c' hc'G hc' hc'p using hex
    have hφc' : (fun σ => φ σ (c' σ)) = c := funext hc'
    obtain ⟨b', hb'G, hb'p, hb'⟩ := h c' hc'G hc'p (by
      funext τ
      by_cases hτ : τ.card = p + 1
      · apply hinj τ (hne τ (by omega))
        rw [hcomm c' τ (by omega), hφc', hdc]
        exact (map_zero _).symm
      · exact locCechD_eq_zero_of_erase x c' τ fun i hi =>
          hc'p _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega))
    refine ⟨fun σ => φ σ (b' σ), fun σ => ?_, fun σ hσ => ?_, ?_⟩
    · by_cases hσ : σ.card + 1 = p
      · exact hG σ (hne σ (by omega)) _ (hb'G σ)
      · change φ σ (b' σ) ∈ H σ
        rw [hb'p σ hσ, map_zero]
        exact zero_mem _
    · change φ σ (b' σ) = 0
      rw [hb'p σ hσ, map_zero]
    · funext τ
      by_cases hτ : τ.card = p
      · rw [← hcomm b' τ (by omega), hb', hc']
      · rw [hcp τ hτ]
        refine locCechD_eq_zero_of_erase x _ τ fun i hi => ?_
        have hi' : 0 < τ.card := Finset.card_pos.mpr ⟨i, hi⟩
        rw [hb'p _ (by rw [Finset.card_erase_of_mem hi]; omega), map_zero]
  · intro h c hcG hcp hdc
    obtain ⟨b₂, hb₂H, hb₂p, hb₂⟩ := h (fun σ => φ σ (c σ)) (fun σ => by
        by_cases hσ : σ.card = p
        · exact hG σ (hne σ (by omega)) _ (hcG σ)
        · rw [hcp σ hσ, map_zero]
          exact zero_mem _) (fun σ hσ => by rw [hcp σ hσ, map_zero]) (by
      funext τ
      by_cases hτ : τ.card = p + 1
      · rw [← hcomm c τ (by omega), hdc]
        exact map_zero _
      · refine locCechD_eq_zero_of_erase x _ τ fun i hi => ?_
        rw [hcp _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega),
          map_zero])
    have hex : ∀ σ : Finset J, ∃ z ∈ G σ, φ σ z = b₂ σ ∧ (σ.card + 1 ≠ p → z = 0) := by
      intro σ
      by_cases hσ : σ.card + 1 = p
      · obtain ⟨z, hz, hzc⟩ := hH σ (hne σ (by omega)) (b₂ σ) (hb₂H σ)
        exact ⟨z, hz, hzc, fun h => absurd hσ h⟩
      · exact ⟨0, zero_mem _, by rw [map_zero, hb₂p σ hσ], fun _ => rfl⟩
    choose b hbG hb hbp using hex
    refine ⟨b, hbG, hbp, ?_⟩
    funext τ
    by_cases hτ : τ.card = p
    · apply hinj τ (hne τ (by omega))
      rw [hcomm b τ (by omega), show (fun σ => φ σ (b σ)) = b₂ from funext hb, hb₂]
    · rw [hcp τ hτ]
      exact locCechD_eq_zero_of_erase x b τ fun i hi =>
        hbp _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega)

end Transfer

section Twist

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] (ρ : M →ₗ[R] R)

/-- The map `M[1/x_σ] → R[1/x_σ]` induced by `ρ`. -/
noncomputable def locMap (σ : Finset J) : LocCechObj x M σ →ₗ[R] LocCechObj x R σ :=
  IsLocalizedModule.map (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) R) ρ

omit [LinearOrder J] in
theorem locMap_mk (σ : Finset J) (m : M) :
    locMap x ρ σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) R (ρ m) :=
  IsLocalizedModule.map_apply _ _ _ ρ m

theorem locMap_res {σ τ : Finset J} (h : σ ⊆ τ) (z : LocCechObj x M σ) :
    locMap x ρ τ (locCechRes x M σ τ z) = locCechRes x R σ τ (locMap x ρ σ z) := by
  have key : (locMap x ρ τ).comp (locCechRes x M σ τ) =
      (locCechRes x R σ τ).comp (locMap x ρ σ) := by
    refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
      (isUnit_of_subset x R h) ?_
    ext m
    simp only [LinearMap.comp_apply]
    rw [locCechRes_mk x M h, locMap_mk, locMap_mk, locCechRes_mk x R h]
  exact LinearMap.congr_fun key z

omit [LinearOrder J] in
theorem smul_pow_inj (σ : Finset J) (N : Type w) [AddCommGroup N] [Module R N] (k : ℕ)
    {z z' : LocCechObj x N σ} (h : (∏ i ∈ σ, x i) ^ k • z = (∏ i ∈ σ, x i) ^ k • z') : z = z' :=
  IsLocalizedModule.smul_injective
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) N)
    (⟨(∏ i ∈ σ, x i) ^ k, k, rfl⟩ : Submonoid.powers (∏ i ∈ σ, x i)) h

theorem locMap_injective (hker : ∀ (j : J) (y : M), ρ y = 0 → ∃ m : ℕ, x j ^ m • y = 0)
    {σ : Finset J} (hσ : σ.Nonempty) : Function.Injective (locMap x ρ σ) := by
  classical
  obtain ⟨j, hj⟩ := hσ
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M) z
  simp only [Function.uncurry_apply_pair] at hz ⊢
  rw [locMap, IsLocalizedModule.map_mk', IsLocalizedModule.mk'_eq_zero'] at hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
  rw [IsLocalizedModule.mk'_eq_zero']
  have hk' : ρ ((∏ i ∈ σ, x i) ^ k • m) = 0 := by rw [map_smul]; exact hk
  obtain ⟨n, hn⟩ := hker j _ hk'
  refine ⟨⟨(∏ i ∈ σ, x i) ^ (n + k), n + k, rfl⟩, ?_⟩
  change (∏ i ∈ σ, x i) ^ (n + k) • m = 0
  rw [pow_add, ← Finset.mul_prod_erase σ x hj, mul_pow, mul_comm (x j ^ n), mul_assoc, mul_smul,
    Finset.mul_prod_erase σ x hj, mul_smul, hn, smul_zero]

variable (𝒢 : ℤ → AddSubgroup M) (𝒜 : ℤ → AddSubgroup R) (e : J → ℤ) (a : ℤ)

omit [LinearOrder J] in
theorem pow_smul_mem (hmul : ∀ (j : J) (n : ℤ), ∀ y ∈ 𝒢 n, x j • y ∈ 𝒢 (n + e j)) (j : J)
    (m : ℕ) (q : ℤ) (y : M) (hy : y ∈ 𝒢 q) : x j ^ m • y ∈ 𝒢 (q + m * e j) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    have h := hmul j _ _ ih
    rw [← mul_smul, ← pow_succ'] at h
    have e1 : q + (m : ℤ) * e j + e j = q + ((m + 1 : ℕ) : ℤ) * e j := by push_cast; ring
    exact e1 ▸ h

omit [LinearOrder J] in
theorem prod_pow_smul_mem (hmul : ∀ (j : J) (n : ℤ), ∀ y ∈ 𝒢 n, x j • y ∈ 𝒢 (n + e j))
    (τ : Finset J) (m : ℕ) (q : ℤ) (y : M) (hy : y ∈ 𝒢 q) :
    (∏ i ∈ τ, x i) ^ m • y ∈ 𝒢 (q + m * ∑ i ∈ τ, e i) := by
  classical
  induction τ using Finset.induction_on generalizing q y with
  | empty => simpa using hy
  | insert j τ hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_pow, mul_smul]
    have h := pow_smul_mem x 𝒢 e hmul j m _ _ (ih q y hy)
    have e1 : q + (m : ℤ) * ∑ i ∈ τ, e i + m * e j = q + m * (e j + ∑ i ∈ τ, e i) := by ring
    exact e1 ▸ h

omit [LinearOrder J] in
theorem locMap_mem_piece (hdeg : ∀ (n : ℤ), ∀ y ∈ 𝒢 n, ρ y ∈ 𝒜 (n + a)) (σ : Finset J) (n : ℤ)
    (z : LocCechObj x M σ) (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    locMap x ρ σ z ∈ locCechPiece x R 𝒜 e (n + a) σ := by
  have hle : locCechPiece x M 𝒢 e n σ ≤
      (locCechPiece x R 𝒜 e (n + a) σ).comap (locMap x ρ σ).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨k, m, hm, hzm⟩
    refine AddSubgroup.subset_closure ⟨k, ρ m, ?_, ?_⟩
    · have h := hdeg _ m hm
      have e1 : n + (k : ℤ) * ∑ i ∈ σ, e i + a = n + a + k * ∑ i ∈ σ, e i := by ring
      exact e1 ▸ h
    · change (∏ i ∈ σ, x i) ^ k • locMap x ρ σ z = _
      rw [← map_smul, hzm, locMap_mk]
  exact hle hz

theorem exists_locMap_eq (hmul : ∀ (j : J) (n : ℤ), ∀ y ∈ 𝒢 n, x j • y ∈ 𝒢 (n + e j))
    (hsurj : ∀ (j : J) (n : ℤ), ∀ r ∈ 𝒜 (n + a), ∃ m : ℕ, ∃ y ∈ 𝒢 (n + m * e j),
      ρ y = x j ^ m * r)
    {σ : Finset J} (hσ : σ.Nonempty) (n : ℤ) (w : LocCechObj x R σ)
    (hw : w ∈ locCechPiece x R 𝒜 e (n + a) σ) :
    ∃ z ∈ locCechPiece x M 𝒢 e n σ, locMap x ρ σ z = w := by
  classical
  obtain ⟨j, hj⟩ := hσ
  refine AddSubgroup.closure_induction (p := fun w _ => ∃ z ∈ locCechPiece x M 𝒢 e n σ,
    locMap x ρ σ z = w) ?_ ⟨0, zero_mem _, map_zero _⟩ ?_ ?_ hw
  · rintro w ⟨k, r, hr, hwr⟩
    have e0 : n + a + (k : ℤ) * ∑ i ∈ σ, e i = n + k * ∑ i ∈ σ, e i + a := by ring
    obtain ⟨m, y, hy, hρy⟩ := hsurj j (n + k * ∑ i ∈ σ, e i) r (e0 ▸ hr)
    let y' : M := (∏ i ∈ σ.erase j, x i) ^ m • y
    have hy' : y' ∈ 𝒢 (n + ((k + m : ℕ) : ℤ) * ∑ i ∈ σ, e i) := by
      have h := prod_pow_smul_mem x 𝒢 e hmul (σ.erase j) m _ y hy
      have e1 : n + (k : ℤ) * ∑ i ∈ σ, e i + m * e j + m * ∑ i ∈ σ.erase j, e i =
          n + ((k + m : ℕ) : ℤ) * ∑ i ∈ σ, e i := by
        rw [← Finset.add_sum_erase σ e hj]; push_cast; ring
      exact e1 ▸ h
    let s : Submonoid.powers (∏ i ∈ σ, x i) := ⟨(∏ i ∈ σ, x i) ^ (k + m), k + m, rfl⟩
    let z : LocCechObj x M σ := IsLocalizedModule.mk'
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M) y' s
    have hz : (∏ i ∈ σ, x i) ^ (k + m) • z =
        LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M y' :=
      IsLocalizedModule.mk'_cancel' _ y' s
    refine ⟨z, AddSubgroup.subset_closure ⟨k + m, y', hy', hz⟩, ?_⟩
    apply smul_pow_inj x σ R (k + m)
    rw [← map_smul, hz, locMap_mk, pow_add, mul_comm, mul_smul, hwr, ← map_smul]
    congr 1
    change ρ ((∏ i ∈ σ.erase j, x i) ^ m • y) = (∏ i ∈ σ, x i) ^ m • r
    rw [map_smul, hρy, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow, mul_comm _ (x j),
      Finset.mul_prod_erase σ x hj]
  · rintro w w' _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', add_mem hz hz', map_add _ _ _⟩
  · rintro w _ ⟨z, hz, rfl⟩
    exact ⟨-z, neg_mem hz, map_neg _ _⟩

theorem locCechTwistIff : LocCechTwistIff.{u, v} := by
  intro R _ J _ x M _ _ ρ 𝒢 𝒜 e a hmul hker hdeg hsurj n p hp
  exact locCechExactAt_iff_of_maps x (fun σ => (locMap x ρ σ).toAddMonoidHom) _ _
    (fun σ hσ => locMap_injective x ρ hker hσ)
    (fun σ _ z hz => locMap_mem_piece x ρ 𝒢 𝒜 e a hdeg σ n z hz)
    (fun σ hσ w hw => exists_locMap_eq x ρ 𝒢 𝒜 e a hmul hsurj hσ n w hw)
    (fun σ τ _ h z => locMap_res x ρ h z) p hp

end Twist

section Generators

open QHKernels.RationalO

variable {R : Type u} [CommRing R] {τ : Type*} [SetLike τ R] [AddSubgroupClass τ R]
  (𝒜 : ℕ → τ) [GradedRing 𝒜] {I : Type} [Fintype I]
  {Ω' : Type v} [AddCommGroup Ω'] [Module R Ω'] (x v : I → R) (ε : I → Ω') (w : I → ℕ)
  (s : ℤ) (d : ℕ) (ρ : Ω' →ₗ[R] R)

/-- The subgroup of `Ω'` generated by the `a • ε i`, `a ∈ 𝒜 q`, `q + s - w i = n`. -/
def genPiece (n : ℤ) : AddSubgroup Ω' :=
  AddSubgroup.closure {y | ∃ (i : I) (q : ℕ) (a : R), a ∈ 𝒜 q ∧ (q : ℤ) + s - w i = n ∧
    y = a • ε i}

omit [Fintype I] in
theorem genPiece_smul (hx : ∀ i, x i ∈ 𝒜 (w i)) (j : I) (n : ℤ) (y : Ω')
    (hy : y ∈ genPiece 𝒜 ε w s n) : x j • y ∈ genPiece 𝒜 ε w s (n + w j) := by
  refine AddSubgroup.closure_induction (p := fun y _ => x j • y ∈ genPiece 𝒜 ε w s (n + w j))
    ?_ ?_ ?_ ?_ hy
  · rintro y ⟨i, q, a, ha, hq, rfl⟩
    refine AddSubgroup.subset_closure ⟨i, w j + q, x j * a, SetLike.mul_mem_graded (hx j) ha, ?_,
      (mul_smul _ _ _).symm⟩
    push_cast
    omega
  · rw [smul_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [smul_add]; exact add_mem h h'
  · intro y _ h
    rw [smul_neg]; exact neg_mem h

omit [GradedRing 𝒜] [AddSubgroupClass τ R] in
theorem ker_pow_smul (hker : ∀ (i : I) (y : Ω'), ρ y = 0 → v i • y = 0)
    (hjac : ∀ j, ∃ m : ℕ, x j ^ m ∈ Ideal.span (Set.range v)) (j : I) (y : Ω') (hy : ρ y = 0) :
    ∃ m : ℕ, x j ^ m • y = 0 := by
  obtain ⟨m, hm⟩ := hjac j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  refine ⟨m, ?_⟩
  rw [← hc, Finset.sum_smul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_smul, hker i y hy, smul_zero]

omit [Fintype I] in
theorem genPiece_map (hv : ∀ i, v i ∈ natPieceInt 𝒜 ((d : ℤ) - w i)) (hρ : ∀ i, ρ (ε i) = v i)
    (n : ℤ) (y : Ω') (hy : y ∈ genPiece 𝒜 ε w s n) : ρ y ∈ natPieceInt 𝒜 (n + ((d : ℤ) - s)) := by
  refine AddSubgroup.closure_induction (p := fun y _ => ρ y ∈ natPieceInt 𝒜 (n + ((d : ℤ) - s)))
    ?_ ?_ ?_ ?_ hy
  · rintro y ⟨i, q, a, ha, hq, rfl⟩
    rw [map_smul, hρ, smul_eq_mul]
    have h := natPieceInt_mul 𝒜 ha 1 _ _ (hv i)
    rw [pow_one] at h
    have e1 : ((1 : ℕ) : ℤ) * (q : ℤ) + ((d : ℤ) - w i) = n + ((d : ℤ) - s) := by
      push_cast
      omega
    exact e1 ▸ h
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]; exact add_mem h h'
  · intro y _ h
    rw [map_neg]; exact neg_mem h

theorem genPiece_surj [DecidableEq I] (hx : ∀ i, x i ∈ 𝒜 (w i))
    (hv : ∀ i, v i ∈ natPieceInt 𝒜 ((d : ℤ) - w i)) (hρ : ∀ i, ρ (ε i) = v i)
    (hjac : ∀ j, ∃ m : ℕ, x j ^ m ∈ Ideal.span (Set.range v)) (j : I) (n : ℤ) (r : R)
    (hr : r ∈ natPieceInt 𝒜 (n + ((d : ℤ) - s))) :
    ∃ m : ℕ, ∃ y ∈ genPiece 𝒜 ε w s (n + m * w j), ρ y = x j ^ m * r := by
  classical
  rcases lt_or_ge (n + ((d : ℤ) - s)) 0 with hneg | hpos
  · refine ⟨0, 0, zero_mem _, ?_⟩
    rw [eq_zero_of_mem_natPieceInt_neg 𝒜 hneg hr, map_zero, mul_zero]
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hpos
  rw [ht, mem_natPieceInt_natCast] at hr
  obtain ⟨m, hm⟩ := hjac j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  let c' : I → R := fun i =>
    if w i ≤ d ∧ d - w i ≤ m * w j then
      (DirectSum.decompose 𝒜 (c i) (m * w j - (d - w i)) : R) else 0
  have hxm : x j ^ m ∈ 𝒜 (m * w j) := by
    have h := SetLike.pow_mem_graded m (hx j)
    rwa [smul_eq_mul] at h
  have hsum : ∑ i, c' i * v i = x j ^ m := by
    have h1 : GradedRing.proj 𝒜 (m * w j) (x j ^ m) = x j ^ m := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxm]
    rw [← h1, ← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GradedRing.proj_apply]
    by_cases hi : w i ≤ d
    · have hvi : v i ∈ 𝒜 (d - w i) := by
        have h := hv i
        rwa [show (d : ℤ) - w i = ((d - w i : ℕ) : ℤ) by omega, mem_natPieceInt_natCast] at h
      rw [DirectSum.coe_decompose_mul_of_right_mem 𝒜 (m * w j) hvi]
      by_cases h2 : d - w i ≤ m * w j
      · simp only [c', hi, h2, and_self, ite_true]
      · simp only [c', h2, and_false, ite_false, zero_mul]
    · have hvi : v i = 0 := eq_zero_of_mem_natPieceInt_neg 𝒜 (by omega) (hv i)
      rw [hvi, mul_zero, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply]
      rfl
  refine ⟨m, ∑ i, (c' i * r) • ε i, sum_mem fun i _ => ?_, ?_⟩
  · by_cases hi : w i ≤ d ∧ d - w i ≤ m * w j
    · refine AddSubgroup.subset_closure ⟨i, m * w j - (d - w i) + t, c' i * r, ?_, ?_, rfl⟩
      · simp only [c', hi, and_self, ite_true]
        exact SetLike.mul_mem_graded (SetLike.coe_mem _) hr
      · obtain ⟨h1, h2⟩ := hi
        push_cast [Nat.cast_sub h2, Nat.cast_sub h1]
        omega
    · have h0 : c' i = 0 := by simp only [c', hi, ite_false]
      rw [h0, zero_mul, zero_smul]
      exact zero_mem _
  · rw [map_sum, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hρ, smul_eq_mul]
    ring

/-- The twisted comparison for a module with a "residue map" `ρ` and generators `ε i`. -/
theorem locCechExactAt_genPiece_iff [LinearOrder I] (hx : ∀ i, x i ∈ 𝒜 (w i))
    (hv : ∀ i, v i ∈ natPieceInt 𝒜 ((d : ℤ) - w i)) (hρ : ∀ i, ρ (ε i) = v i)
    (hker : ∀ (i : I) (y : Ω'), ρ y = 0 → v i • y = 0)
    (hjac : ∀ j, ∃ m : ℕ, x j ^ m ∈ Ideal.span (Set.range v)) (n : ℤ) (p : ℕ) (hp : 2 ≤ p) :
    LocCechExactAt x Ω' (locCechPiece x Ω' (genPiece 𝒜 ε w s) (fun i => (w i : ℤ)) n) p ↔
      LocCechExactAt x R (locCechPiece x R (natPieceInt 𝒜) (fun i => (w i : ℤ))
        (n + ((d : ℤ) - s))) p :=
  locCechTwistIff R I x Ω' ρ (genPiece 𝒜 ε w s) (natPieceInt 𝒜) (fun i => (w i : ℤ))
    ((d : ℤ) - s) (genPiece_smul 𝒜 x ε w s hx) (ker_pow_smul x v ρ hker hjac)
    (genPiece_map 𝒜 v ε w s d ρ hv hρ) (genPiece_surj 𝒜 x v ε w s d ρ hx hv hρ hjac) n p hp

end Generators

end QHKernels.RationalOmega


end
