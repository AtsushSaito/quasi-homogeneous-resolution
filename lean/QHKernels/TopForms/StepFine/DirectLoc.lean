module

/-
TopForms/StepFine/DirectLoc.lean — projections onto the pieces `Spec.locCechPieceG` of the
localisations of a module that has projections onto its pieces, and the consequence ("cut"):
exactness of a complex with values in subgroups containing the pieces implies exactness of the
complex of the pieces.

Setting (`LocProjCompat`): a ring `R` with subgroups `𝒜' μ` indexed by a commutative group
(`1 ∈ 𝒜' 0`, `𝒜' p · 𝒜' q ⊆ 𝒜' (p + q)`), `x j ∈ 𝒜' (e j)`, a module `M` with subgroups `𝒢 μ`
and additive maps `P μ : M →+ M` with values in `𝒢 μ`, the identity on `𝒢 μ`, and
`P (q + μ) (a • η) = a • P μ η` for `a ∈ 𝒜' q`.

* `locProj hC n σ : M[1/x_σ] →+ M[1/x_σ]`: if `x_σ^t • z = m / 1` then
  `x_σ^t • locProj z = P (n + t • Σ_{i ∈ σ} e i) m / 1` (`locProj_spec`).
* `locProj_mem`, `locProj_of_mem`, `locProj_res`, `locProj_locCechD`.
* `locCechExactAt_cut`, `locExactOver_cut`, `locExactOn_cut`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.TopForms.StepRoot.StepChainOver

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u v w

/-- Compatibility of the subgroups and the projections; see the file header. -/
structure LocProjCompat {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {J : Type} {𝔐 : Type w} [AddCommGroup 𝔐] (𝒜' : 𝔐 → AddSubgroup R) (𝒢 : 𝔐 → AddSubgroup M)
    (x : J → R) (e : J → 𝔐) (P : 𝔐 → M →+ M) : Prop where
  one_mem : (1 : R) ∈ 𝒜' 0
  mul_mem : ∀ (p q : 𝔐) (a b : R), a ∈ 𝒜' p → b ∈ 𝒜' q → a * b ∈ 𝒜' (p + q)
  x_mem : ∀ j, x j ∈ 𝒜' (e j)
  proj_mem : ∀ (m : 𝔐) (η : M), P m η ∈ 𝒢 m
  proj_of_mem : ∀ (m : 𝔐), ∀ η ∈ 𝒢 m, P m η = η
  proj_smul : ∀ (q : 𝔐) (a : R), a ∈ 𝒜' q → ∀ (m : 𝔐) (η : M), P (q + m) (a • η) = a • P m η

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] {x : J → R}
  {M : Type v} [AddCommGroup M] [Module R M] {𝔐 : Type w} [AddCommGroup 𝔐]
  {𝒜' : 𝔐 → AddSubgroup R} {𝒢 : 𝔐 → AddSubgroup M} {e : J → 𝔐} {P : 𝔐 → M →+ M}

omit [LinearOrder J] in
theorem LocProjCompat.pow_mem (hC : LocProjCompat 𝒜' 𝒢 x e P) {a : R} {p : 𝔐} (ha : a ∈ 𝒜' p)
    (t : ℕ) : a ^ t ∈ 𝒜' (t • p) := by
  induction t with
  | zero => rw [pow_zero, zero_smul]; exact hC.one_mem
  | succ t ih =>
    rw [pow_succ, succ_nsmul]
    exact hC.mul_mem _ _ _ _ ih ha

omit [LinearOrder J] in
theorem LocProjCompat.prod_mem (hC : LocProjCompat 𝒜' 𝒢 x e P) (σ : Finset J) :
    ∏ i ∈ σ, x i ∈ 𝒜' (∑ i ∈ σ, e i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hC.one_mem
  | insert i σ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hC.mul_mem _ _ _ _ (hC.x_mem i) ih

omit [LinearOrder J] in
theorem LocProjCompat.proj_smul' (hC : LocProjCompat 𝒜' 𝒢 x e P) {q m m' : 𝔐} {a : R}
    (ha : a ∈ 𝒜' q) (h : q + m = m') (η : M) : P m' (a • η) = a • P m η := by
  rw [← h]; exact hC.proj_smul q a ha m η

variable (x M e P)

/-- The underlying function of `locProj`. -/
noncomputable def locProjFun (n : 𝔐) (σ : Finset J) (z : LocCechObj x M σ) : LocCechObj x M σ :=
  Classical.choose (exists_pow_smul_eq σ (Classical.choose (exists_pow_smul_eq_lmk σ z))
    (lmk x M σ (P (n + Classical.choose (exists_pow_smul_eq_lmk σ z) • ∑ i ∈ σ, e i)
      (Classical.choose (Classical.choose_spec (exists_pow_smul_eq_lmk σ z))))))

variable {x M e P}

/-- The defining property of `locProjFun`: if `x_σ^t • z = m / 1` then
`x_σ^t • locProjFun z = P (n + t • Σ_{i ∈ σ} e i) m / 1`. -/
theorem locProjFun_spec (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (σ : Finset J)
    {z : LocCechObj x M σ} {t : ℕ} {m : M} (h : (∏ i ∈ σ, x i) ^ t • z = lmk x M σ m) :
    (∏ i ∈ σ, x i) ^ t • locProjFun x M e P n σ z =
      lmk x M σ (P (n + t • ∑ i ∈ σ, e i) m) := by
  have h0 := Classical.choose_spec (Classical.choose_spec (exists_pow_smul_eq_lmk σ z))
  have hw := Classical.choose_spec
    (exists_pow_smul_eq σ (Classical.choose (exists_pow_smul_eq_lmk σ z))
    (lmk x M σ (P (n + Classical.choose (exists_pow_smul_eq_lmk σ z) • ∑ i ∈ σ, e i)
      (Classical.choose (Classical.choose_spec (exists_pow_smul_eq_lmk σ z))))))
  obtain ⟨t0, m0, h0, hw⟩ : ∃ (t0 : ℕ) (m0 : M), (∏ i ∈ σ, x i) ^ t0 • z = lmk x M σ m0 ∧
      (∏ i ∈ σ, x i) ^ t0 • locProjFun x M e P n σ z =
        lmk x M σ (P (n + t0 • ∑ i ∈ σ, e i) m0) := ⟨_, _, h0, hw⟩
  generalize locProjFun x M e P n σ z = w at hw
  have hs := hC.prod_mem σ
  have hz : lmk x M σ ((∏ i ∈ σ, x i) ^ t0 • m - (∏ i ∈ σ, x i) ^ t • m0) = 0 := by
    rw [map_sub, map_smul, map_smul, ← h, ← h0, smul_comm, sub_self]
  obtain ⟨u, hu⟩ := lmk_eq_zero hz
  rw [smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add, sub_eq_zero] at hu
  have e1 : P (n + (u + t0 + t) • ∑ i ∈ σ, e i) ((∏ i ∈ σ, x i) ^ (u + t0) • m) =
      (∏ i ∈ σ, x i) ^ (u + t0) • P (n + t • ∑ i ∈ σ, e i) m :=
    hC.proj_smul' (hC.pow_mem hs (u + t0)) (by simp only [add_smul]; abel) m
  have e2 : P (n + (u + t0 + t) • ∑ i ∈ σ, e i) ((∏ i ∈ σ, x i) ^ (u + t) • m0) =
      (∏ i ∈ σ, x i) ^ (u + t) • P (n + t0 • ∑ i ∈ σ, e i) m0 :=
    hC.proj_smul' (hC.pow_mem hs (u + t))
      (by simp only [add_smul]; abel) m0
  refine smul_pow_inj (Finset.Subset.refl σ) (u + t0) ?_
  rw [← map_smul, ← e1, hu, e2, map_smul, ← hw, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  omega

/-- The projection of `M[1/x_σ]` onto its part of degree `n`. -/
noncomputable def locProj (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (σ : Finset J) :
    LocCechObj x M σ →+ LocCechObj x M σ where
  toFun := locProjFun x M e P n σ
  map_zero' := by
    have h : (∏ i ∈ σ, x i) ^ 0 • (0 : LocCechObj x M σ) = lmk x M σ 0 := by
      rw [smul_zero, map_zero]
    have h' := locProjFun_spec hC n σ h
    rwa [pow_zero, one_smul, map_zero, map_zero] at h'
  map_add' z z' := by
    obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
    obtain ⟨t', m', hm'⟩ := exists_pow_smul_eq_lmk σ z'
    have hs := hC.prod_mem σ
    have h : (∏ i ∈ σ, x i) ^ (t' + t) • (z + z') =
        lmk x M σ ((∏ i ∈ σ, x i) ^ t' • m + (∏ i ∈ σ, x i) ^ t • m') := by
      rw [map_add, map_smul, map_smul, ← hm, ← hm', smul_add, smul_smul, smul_smul, ← pow_add,
        ← pow_add, add_comm t t']
    have e1 : P (n + (t' + t) • ∑ i ∈ σ, e i) ((∏ i ∈ σ, x i) ^ t' • m) =
        (∏ i ∈ σ, x i) ^ t' • P (n + t • ∑ i ∈ σ, e i) m :=
      hC.proj_smul' (hC.pow_mem hs t') (by simp only [add_smul]; abel) m
    have e2 : P (n + (t' + t) • ∑ i ∈ σ, e i) ((∏ i ∈ σ, x i) ^ t • m') =
        (∏ i ∈ σ, x i) ^ t • P (n + t' • ∑ i ∈ σ, e i) m' :=
      hC.proj_smul' (hC.pow_mem hs t) (by simp only [add_smul]; abel) m'
    refine smul_pow_inj (Finset.Subset.refl σ) (t' + t) ?_
    rw [locProjFun_spec hC n σ h, map_add, e1, e2, map_add, map_smul, map_smul,
      ← locProjFun_spec hC n σ hm, ← locProjFun_spec hC n σ hm', smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm t t']

theorem locProj_spec (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (σ : Finset J)
    {z : LocCechObj x M σ} {t : ℕ} {m : M} (h : (∏ i ∈ σ, x i) ^ t • z = lmk x M σ m) :
    (∏ i ∈ σ, x i) ^ t • locProj hC n σ z = lmk x M σ (P (n + t • ∑ i ∈ σ, e i) m) :=
  locProjFun_spec hC n σ h

/-- (i) The values of `locProj` are in the piece. -/
theorem locProj_mem (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (σ : Finset J)
    (z : LocCechObj x M σ) : locProj hC n σ z ∈ locCechPieceG x M 𝒢 e n σ := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  exact AddSubgroup.subset_closure ⟨t, _, hC.proj_mem _ m, locProj_spec hC n σ hm⟩

/-- (ii) `locProj` is the identity on the piece. -/
theorem locProj_of_mem (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (σ : Finset J)
    {z : LocCechObj x M σ} (hz : z ∈ locCechPieceG x M 𝒢 e n σ) : locProj hC n σ z = z := by
  refine AddSubgroup.closure_induction (p := fun z _ => locProj hC n σ z = z) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine smul_pow_inj (Finset.Subset.refl σ) t ?_
    rw [locProj_spec hC n σ hz, hC.proj_of_mem _ m hm, hz]
  · exact map_zero _
  · intro y y' _ _ h h'
    rw [map_add, h, h']
  · intro y _ h
    rw [map_neg, h]

/-- (iii) `locProj` commutes with the restriction maps. -/
theorem locProj_res (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) {σ τ : Finset J} (h : σ ⊆ τ)
    (z : LocCechObj x M σ) :
    locCechRes x M σ τ (locProj hC n σ z) = locProj hC n τ (locCechRes x M σ τ z) := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  have e0 : (∏ i ∈ τ, x i) ^ t = (∏ i ∈ τ \ σ, x i) ^ t * (∏ i ∈ σ, x i) ^ t := by
    rw [← mul_pow, Finset.prod_sdiff h]
  have h1 : (∏ i ∈ τ, x i) ^ t • locCechRes x M σ τ z =
      lmk x M τ ((∏ i ∈ τ \ σ, x i) ^ t • m) := by
    rw [e0, mul_smul, ← map_smul (locCechRes x M σ τ), hm, locCechRes_mk x M h, map_smul]
  have e1 : P (n + t • ∑ i ∈ τ, e i) ((∏ i ∈ τ \ σ, x i) ^ t • m) =
      (∏ i ∈ τ \ σ, x i) ^ t • P (n + t • ∑ i ∈ σ, e i) m :=
    hC.proj_smul' (hC.pow_mem (hC.prod_mem (τ \ σ)) t)
      (by rw [← Finset.sum_sdiff h, smul_add]; abel) m
  refine smul_pow_inj (Finset.Subset.refl τ) t ?_
  rw [locProj_spec hC n τ h1, e1, map_smul, ← locCechRes_mk x M h, ← locProj_spec hC n σ hm,
    map_smul, smul_smul, ← e0]

/-- (iv) `locProj`, applied termwise, commutes with the differential. -/
theorem locProj_locCechD (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐) (c : LocCechCochain x M)
    (τ : Finset J) :
    locCechD x M (fun σ => locProj hC n σ (c σ)) τ = locProj hC n τ (locCechD x M c τ) := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, locProj_res hC n (Finset.erase_subset i τ)]

/-- ("Cut".)  If the complex with values in subgroups `G σ` containing the pieces of degree `n`
is exact at the position `p`, so is the complex of the pieces of degree `n`. -/
theorem locCechExactAt_cut (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐)
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
    (hG : ∀ σ, locCechPieceG x M 𝒢 e n σ ≤ G σ) {p : ℕ} (h : LocCechExactAt x M G p) :
    LocCechExactAt x M (locCechPieceG x M 𝒢 e n) p := by
  intro c hc hsupp hd
  obtain ⟨b, -, hb0, hdb⟩ := h c (fun σ => hG σ (hc σ)) hsupp hd
  refine ⟨fun σ => locProj hC n σ (b σ), fun σ => locProj_mem hC n σ _, fun σ hσ => ?_, ?_⟩
  · change locProj hC n σ (b σ) = 0
    rw [hb0 σ hσ, map_zero]
  · funext τ
    rw [locProj_locCechD, hdb, locProj_of_mem hC n τ (hc τ)]

/-- "Cut" for the complexes over a base (`RationalOmega4.LocExactOver`). -/
theorem locExactOver_cut (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐)
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
    (hG : ∀ σ, locCechPieceG x M 𝒢 e n σ ≤ G σ) {σ₀ V : Finset J} {p : ℕ}
    (h : RationalOmega4.LocExactOver x M σ₀ V G p) :
    RationalOmega4.LocExactOver x M σ₀ V (locCechPieceG x M 𝒢 e n) p := by
  intro c hc hsupp hd
  obtain ⟨b, -, hb0, hdb⟩ := h c (fun σ => hG σ (hc σ)) hsupp hd
  refine ⟨fun σ => locProj hC n σ (b σ), fun σ => locProj_mem hC n σ _, fun σ hσ => ?_,
    fun τ hτ => ?_⟩
  · change locProj hC n σ (b σ) = 0
    rw [hb0 σ hσ, map_zero]
  · rw [locProj_locCechD, hdb τ hτ, locProj_of_mem hC n τ (hc τ)]

/-- "Cut" for the complexes on a subset (`RationalOmega3.LocExactOn`). -/
theorem locExactOn_cut (hC : LocProjCompat 𝒜' 𝒢 x e P) (n : 𝔐)
    {G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)}
    (hG : ∀ σ, locCechPieceG x M 𝒢 e n σ ≤ G σ) {U : Finset J} {p : ℕ}
    (h : LocExactOn x M U G p) : LocExactOn x M U (locCechPieceG x M 𝒢 e n) p := by
  intro c hc hsupp hd
  obtain ⟨b, -, hb0, hdb⟩ := h c (fun σ => hG σ (hc σ)) hsupp hd
  refine ⟨fun σ => locProj hC n σ (b σ), fun σ => locProj_mem hC n σ _, fun σ hσ => ?_,
    fun τ hτ => ?_⟩
  · change locProj hC n σ (b σ) = 0
    rw [hb0 σ hσ, map_zero]
  · rw [locProj_locCechD, hdb τ hτ, locProj_of_mem hC n τ (hc τ)]

end QHKernels.RationalOmega5

end
