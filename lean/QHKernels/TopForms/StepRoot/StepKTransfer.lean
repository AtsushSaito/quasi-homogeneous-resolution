module

/-
TopForms/StepRoot/StepKTransfer.lean — transfer of exactness of the graded pieces of the Čech complex
of localised modules along a localisation at an element `h` of degree `0`, torsion allowed.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: a ring homomorphism `g : R → R'`, families `x : J → R`, `x' = g ∘ x`, an `R`-module `M`,
an `R'`-module `M'` and a `g`-semilinear additive map `φ : M → M'`.
* `semiLoc`: the induced `g`-semilinear maps `M[1/x_σ] → M'[1/x'_σ]`; they commute with the
  restriction maps and the differentials and preserve the pieces.
* `exists_cob_of_exact`: if the kernel of `φ` is `h`-power torsion and every element of a piece
  of `M'` becomes, after multiplication by a power of `g h`, the image of an element of the piece
  of `M` of the same degree ("`M'` is `M[1/h]`, `h` of degree `0`"), then exactness of the complex
  of `M'` at the position `p` in degree `n` implies: for every cocycle `c` of `M` of degree `n`
  at the position `p` some `h^m • c` is a coboundary (the hypothesis of
  `Spec.LocCechExactOfLocal`).
-/
public import QHKernels.TopForms.ProjStart.RadicalPiece

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3

universe u u' v v'

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] (g : R →+* R')
  {J : Type} [LinearOrder J] {x : J → R} {x' : J → R'} (hx : ∀ j, g (x j) = x' j)
  {M : Type v} [AddCommGroup M] [Module R M] {M' : Type v'} [AddCommGroup M'] [Module R' M']
  (φ : M →+ M') (hφ : ∀ (r : R) (m : M), φ (r • m) = g r • φ m)

include hx in
omit [LinearOrder J] in
theorem map_prod_eq (σ : Finset J) : g (∏ i ∈ σ, x i) = ∏ i ∈ σ, x' i := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => hx i

/-- The `g`-semilinear map `M[1/x_σ] → M'[1/x'_σ]` induced by `φ`, as an `R`-linear map for the
`R`-module structure of the target given by `g`. -/
noncomputable def semiLin (σ : Finset J) :
    letI : Module R (LocCechObj x' M' σ) := Module.compHom _ g
    LocCechObj x M σ →ₗ[R] LocCechObj x' M' σ :=
  letI : Module R (LocCechObj x' M' σ) := Module.compHom _ g
  LocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, x i))
    ({ toFun := fun m => lmk x' M' σ (φ m)
       map_add' := fun a b => by rw [map_add, map_add]
       map_smul' := fun r m => by
        rw [hφ, map_smul]
        rfl } : M →ₗ[R] LocCechObj x' M' σ)
    (by
      rintro ⟨_, t, rfl⟩
      have hu := isUnit_of_subset x' M' (Finset.Subset.refl σ)
        ⟨(∏ i ∈ σ, x' i) ^ t, t, rfl⟩
      rw [Module.End.isUnit_iff] at hu ⊢
      have e : (⇑(algebraMap R (Module.End R (LocCechObj x' M' σ)) ((∏ i ∈ σ, x i) ^ t)) :
          LocCechObj x' M' σ → LocCechObj x' M' σ) =
          ⇑(algebraMap R' (Module.End R' (LocCechObj x' M' σ)) ((∏ i ∈ σ, x' i) ^ t)) := by
        funext w
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
        change g ((∏ i ∈ σ, x i) ^ t) • w = _
        rw [map_pow, map_prod_eq g hx]
      exact e ▸ hu)

/-- The `g`-semilinear map `M[1/x_σ] → M'[1/x'_σ]` induced by `φ`. -/
noncomputable def semiLoc (σ : Finset J) : LocCechObj x M σ →+ LocCechObj x' M' σ :=
  letI : Module R (LocCechObj x' M' σ) := Module.compHom _ g
  (semiLin g hx φ hφ σ).toAddMonoidHom

theorem semiLoc_mk (σ : Finset J) (m : M) :
    semiLoc g hx φ hφ σ (lmk x M σ m) = lmk x' M' σ (φ m) := by
  let inst : Module R (LocCechObj x' M' σ) := Module.compHom _ g
  exact LinearMap.congr_fun (LocalizedModule.lift_comp _ _ _) m

theorem semiLoc_smul (σ : Finset J) (r : R) (z : LocCechObj x M σ) :
    semiLoc g hx φ hφ σ (r • z) = g r • semiLoc g hx φ hφ σ z := by
  let inst : Module R (LocCechObj x' M' σ) := Module.compHom _ g
  exact (semiLin g hx φ hφ σ).map_smul r z

theorem semiLoc_prod_pow_smul (σ τ : Finset J) (t : ℕ) (z : LocCechObj x M τ) :
    semiLoc g hx φ hφ τ ((∏ i ∈ σ, x i) ^ t • z) =
      (∏ i ∈ σ, x' i) ^ t • semiLoc g hx φ hφ τ z := by
  rw [semiLoc_smul, map_pow, map_prod_eq g hx]

theorem semiLoc_res {σ τ : Finset J} (h : σ ⊆ τ) (z : LocCechObj x M σ) :
    semiLoc g hx φ hφ τ (locCechRes x M σ τ z) =
      locCechRes x' M' σ τ (semiLoc g hx φ hφ σ z) := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  refine smul_pow_inj h t ?_
  rw [← semiLoc_prod_pow_smul, ← map_smul, hm, locCechRes_mk x M h, semiLoc_mk, ← map_smul,
    ← semiLoc_prod_pow_smul, hm, semiLoc_mk, locCechRes_mk x' M' h]

theorem semiLoc_d (c : LocCechCochain x M) (τ : Finset J) :
    locCechD x' M' (fun σ => semiLoc g hx φ hφ σ (c σ)) τ =
      semiLoc g hx φ hφ τ (locCechD x M c τ) := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, semiLoc_res g hx φ hφ (Finset.erase_subset i τ)]

theorem semiLoc_mem_piece {𝒢 : ℤ → AddSubgroup M} {𝒢' : ℤ → AddSubgroup M'} (e : J → ℤ)
    (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' n) {n : ℤ} {σ : Finset J} {z : LocCechObj x M σ}
    (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    semiLoc g hx φ hφ σ z ∈ locCechPiece x' M' 𝒢' e n σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => semiLoc g hx φ hφ σ z ∈ locCechPiece x' M' 𝒢' e n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine mem_piece_of_smul t (φ m) (h𝒢 _ _ hm) ?_
    rw [← semiLoc_prod_pow_smul, hz, semiLoc_mk]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]; exact neg_mem ha

/-- The kernel of `semiLoc` is `h`-power torsion if the kernel of `φ` is. -/
theorem exists_pow_smul_eq_zero_of_semiLoc {h : R}
    (hker : ∀ m : M, φ m = 0 → ∃ N : ℕ, h ^ N • m = 0) {σ : Finset J} {z : LocCechObj x M σ}
    (hz : semiLoc g hx φ hφ σ z = 0) : ∃ N : ℕ, h ^ N • z = 0 := by
  obtain ⟨t, m, hm⟩ := exists_pow_smul_eq_lmk σ z
  have h1 : lmk x' M' σ (φ m) = 0 := by
    rw [← semiLoc_mk g hx φ hφ, ← hm, semiLoc_prod_pow_smul, hz, smul_zero]
  obtain ⟨s, hs⟩ := lmk_eq_zero h1
  have h2 : φ ((∏ i ∈ σ, x i) ^ s • m) = 0 := by
    rw [hφ, map_pow, map_prod_eq g hx, hs]
  obtain ⟨N, hN⟩ := hker _ h2
  refine ⟨N, smul_pow_inj (Finset.Subset.refl σ) t ?_⟩
  rw [smul_zero, smul_comm, hm, ← map_smul]
  refine lmk_eq_zero_of_smul s ?_
  rw [smul_comm, hN]

/-- Lifting of the pieces along `semiLoc`, up to a power of `h`. -/
theorem exists_lift_semiLoc {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M}
    {𝒢' : ℤ → AddSubgroup M'} {e : J → ℤ} (hC : PieceCompat 𝒜' 𝒢 x e) {h : R} (hh : h ∈ 𝒜' 0)
    (hlift : ∀ n, ∀ m' ∈ 𝒢' n, ∃ (N : ℕ) (m : M), m ∈ 𝒢 n ∧ φ m = g h ^ N • m')
    {n : ℤ} {σ : Finset J} {z' : LocCechObj x' M' σ} (hz' : z' ∈ locCechPiece x' M' 𝒢' e n σ) :
    ∃ (N : ℕ) (z : LocCechObj x M σ), z ∈ locCechPiece x M 𝒢 e n σ ∧
      semiLoc g hx φ hφ σ z = g h ^ N • z' := by
  have hpow : ∀ (N : ℕ) {z : LocCechObj x M σ}, z ∈ locCechPiece x M 𝒢 e n σ →
      h ^ N • z ∈ locCechPiece x M 𝒢 e n σ := fun N z hz =>
    piece_cast (piece_smul hC (hC.pow_mem hh N) hz) (by ring)
  refine AddSubgroup.closure_induction
    (p := fun z' _ => ∃ (N : ℕ) (z : LocCechObj x M σ), z ∈ locCechPiece x M 𝒢 e n σ ∧
      semiLoc g hx φ hφ σ z = g h ^ N • z') ?_ ?_ ?_ ?_ hz'
  · rintro z' ⟨t, m', hm', hz'⟩
    obtain ⟨N, m, hm, e1⟩ := hlift _ m' hm'
    obtain ⟨z, hz⟩ := exists_pow_smul_eq σ t (lmk x M σ m)
    refine ⟨N, z, mem_piece_of_smul t m hm hz, smul_pow_inj (Finset.Subset.refl σ) t ?_⟩
    rw [← semiLoc_prod_pow_smul, hz, semiLoc_mk, e1, smul_comm, hz', map_smul]
  · exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  · rintro a b _ _ ⟨N₁, z₁, hz₁, e₁⟩ ⟨N₂, z₂, hz₂, e₂⟩
    refine ⟨N₁ + N₂, h ^ N₂ • z₁ + h ^ N₁ • z₂, add_mem (hpow N₂ hz₁) (hpow N₁ hz₂), ?_⟩
    rw [map_add, semiLoc_smul, semiLoc_smul, e₁, e₂, map_pow, map_pow, smul_add, smul_smul,
      smul_smul, pow_add, mul_comm]
  · rintro a _ ⟨N, z, hz, e₁⟩
    exact ⟨N, -z, neg_mem hz, by rw [map_neg, e₁, smul_neg]⟩

variable [Fintype J]

include hx hφ in
/-- Transfer of exactness; see the file header. -/
theorem exists_cob_of_exact {𝒜' : ℤ → AddSubgroup R} {𝒢 : ℤ → AddSubgroup M}
    {𝒢' : ℤ → AddSubgroup M'} {e : J → ℤ} (hC : PieceCompat 𝒜' 𝒢 x e) {h : R} (hh : h ∈ 𝒜' 0)
    (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' n)
    (hlift : ∀ n, ∀ m' ∈ 𝒢' n, ∃ (N : ℕ) (m : M), m ∈ 𝒢 n ∧ φ m = g h ^ N • m')
    (hker : ∀ m : M, φ m = 0 → ∃ N : ℕ, h ^ N • m = 0) {n : ℤ} {p : ℕ}
    (hex : LocCechExactAt x' M' (locCechPiece x' M' 𝒢' e n) p)
    (c : LocCechCochain x M) (hc : ∀ σ, c σ ∈ locCechPiece x M 𝒢 e n σ)
    (hsupp : ∀ σ : Finset J, σ.card ≠ p → c σ = 0) (hcoc : locCechD x M c = 0) :
    ∃ (m : ℕ) (b : LocCechCochain x M), (∀ σ, b σ ∈ locCechPiece x M 𝒢 e n σ) ∧
      (∀ σ : Finset J, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD x M b = h ^ m • c := by
  classical
  have hpow : ∀ (N : ℕ) {σ : Finset J} {z : LocCechObj x M σ},
      z ∈ locCechPiece x M 𝒢 e n σ → h ^ N • z ∈ locCechPiece x M 𝒢 e n σ := fun N σ z hz =>
    piece_cast (piece_smul hC (hC.pow_mem hh N) hz) (by ring)
  obtain ⟨b', hb', hbs', hbd'⟩ := hex (fun σ => semiLoc g hx φ hφ σ (c σ))
    (fun σ => semiLoc_mem_piece g hx φ hφ e h𝒢 (hc σ))
    (fun σ hσ => by rw [hsupp σ hσ, map_zero])
    (by
      funext τ
      rw [semiLoc_d, hcoc]
      exact map_zero _)
  have h1 : ∀ σ : Finset J, ∃ (N : ℕ) (z : LocCechObj x M σ),
      z ∈ locCechPiece x M 𝒢 e n σ ∧ semiLoc g hx φ hφ σ z = g h ^ N • b' σ ∧
      (b' σ = 0 → z = 0) := by
    intro σ
    by_cases h0 : b' σ = 0
    · exact ⟨0, 0, zero_mem _, by rw [map_zero, h0, smul_zero], fun _ => rfl⟩
    · obtain ⟨N, z, hz, e1⟩ := exists_lift_semiLoc g hx φ hφ hC hh hlift (hb' σ)
      exact ⟨N, z, hz, e1, fun h => absurd h h0⟩
  choose N z hz hze hz0 using h1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ σ, N σ ≤ K :=
    ⟨Finset.univ.sup N, fun σ => Finset.le_sup (Finset.mem_univ σ)⟩
  let b1 : LocCechCochain x M := fun σ => h ^ (K - N σ) • z σ
  have hb1 : ∀ σ, semiLoc g hx φ hφ σ (b1 σ) = g h ^ K • b' σ := by
    intro σ
    change semiLoc g hx φ hφ σ (h ^ (K - N σ) • z σ) = _
    rw [semiLoc_smul, hze, smul_smul, map_pow, ← pow_add, Nat.sub_add_cancel (hK σ)]
  have h2 : ∀ τ : Finset J, semiLoc g hx φ hφ τ (locCechD x M b1 τ - h ^ K • c τ) = 0 := by
    intro τ
    rw [map_sub, ← semiLoc_d, semiLoc_smul, map_pow]
    have e1 : (fun σ => semiLoc g hx φ hφ σ (b1 σ)) = g h ^ K • b' := funext hb1
    rw [e1, map_smul, hbd', Pi.smul_apply, sub_self]
  have h3 : ∀ τ : Finset J, ∃ N2 : ℕ, h ^ N2 • (locCechD x M b1 τ - h ^ K • c τ) = 0 :=
    fun τ => exists_pow_smul_eq_zero_of_semiLoc g hx φ hφ hker (h2 τ)
  choose N2 hN2 using h3
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℕ, ∀ τ, N2 τ ≤ K2 :=
    ⟨Finset.univ.sup N2, fun τ => Finset.le_sup (Finset.mem_univ τ)⟩
  refine ⟨K2 + K, h ^ K2 • b1, fun σ => hpow K2 (hpow _ (hz σ)), fun σ hσ => ?_, ?_⟩
  · change h ^ K2 • (h ^ (K - N σ) • z σ) = 0
    rw [hz0 σ (hbs' σ hσ), smul_zero, smul_zero]
  · funext τ
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, pow_add, mul_smul]
    refine sub_eq_zero.mp ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hK2 τ)
    rw [← smul_sub, hd, pow_add, mul_comm, mul_smul, hN2 τ, smul_zero]

end QHKernels.RationalOmega4

end
