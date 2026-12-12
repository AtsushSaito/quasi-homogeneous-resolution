module

/-
TopForms/StepFine/GTransfer.lean — the transfer lemmas for the pieces `Spec.locCechPieceG` (indexed
by a commutative group `𝔐`): `semiLoc_mem_piece`, `exists_lift_semiLoc`, `exists_cob_of_exact`
of TopForms/StepRoot/StepKTransfer.lean and `locMapGen_mem_piece`, `locCechExactAt_of_maps` of
TopForms/Chain/Transfer.lean with the index `ℤ` replaced by `𝔐`.  `semiLoc`, `locMapGen` and
their index-free lemmas are those of these files.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.Chain.Transfer
public import QHKernels.TopForms.StepRoot.StepKTransfer
public import QHKernels.TopForms.StepFine.GCompat

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3 QHKernels.RationalOmega4
  QHKernels.RationalOmega2 QHKernels.RationalOmega

universe u u' v v' w

section Semi

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] (g : R →+* R')
  {J : Type} [LinearOrder J] {x : J → R} {x' : J → R'} (hx : ∀ j, g (x j) = x' j)
  {M : Type v} [AddCommGroup M] [Module R M] {M' : Type v'} [AddCommGroup M'] [Module R' M']
  (φ : M →+ M') (hφ : ∀ (r : R) (m : M), φ (r • m) = g r • φ m)
  {𝔐 : Type w} [AddCommGroup 𝔐]

theorem gSemiLoc_mem_piece {𝒢 : 𝔐 → AddSubgroup M} {𝒢' : 𝔐 → AddSubgroup M'} (e : J → 𝔐)
    (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' n) {n : 𝔐} {σ : Finset J} {z : LocCechObj x M σ}
    (hz : z ∈ locCechPieceG x M 𝒢 e n σ) :
    semiLoc g hx φ hφ σ z ∈ locCechPieceG x' M' 𝒢' e n σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => semiLoc g hx φ hφ σ z ∈ locCechPieceG x' M' 𝒢' e n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨t, m, hm, hz⟩
    refine gMem_piece_of_smul t (φ m) (h𝒢 _ _ hm) ?_
    rw [← semiLoc_prod_pow_smul, hz, semiLoc_mk]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]; exact neg_mem ha


/-- Lifting of the pieces along `semiLoc`, up to a power of `h`. -/
theorem gExists_lift_semiLoc {𝒜' : 𝔐 → AddSubgroup R} {𝒢 : 𝔐 → AddSubgroup M}
    {𝒢' : 𝔐 → AddSubgroup M'} {e : J → 𝔐} (hC : GCompat 𝒜' 𝒢 x e) {h : R} (hh : h ∈ 𝒜' 0)
    (hlift : ∀ n, ∀ m' ∈ 𝒢' n, ∃ (N : ℕ) (m : M), m ∈ 𝒢 n ∧ φ m = g h ^ N • m')
    {n : 𝔐} {σ : Finset J} {z' : LocCechObj x' M' σ} (hz' : z' ∈ locCechPieceG x' M' 𝒢' e n σ) :
    ∃ (N : ℕ) (z : LocCechObj x M σ), z ∈ locCechPieceG x M 𝒢 e n σ ∧
      semiLoc g hx φ hφ σ z = g h ^ N • z' := by
  have hpow : ∀ (N : ℕ) {z : LocCechObj x M σ}, z ∈ locCechPieceG x M 𝒢 e n σ →
      h ^ N • z ∈ locCechPieceG x M 𝒢 e n σ := fun N z hz =>
    gPiece_cast (gPiece_smul hC (hC.pow_mem hh N) hz) (by module)
  refine AddSubgroup.closure_induction
    (p := fun z' _ => ∃ (N : ℕ) (z : LocCechObj x M σ), z ∈ locCechPieceG x M 𝒢 e n σ ∧
      semiLoc g hx φ hφ σ z = g h ^ N • z') ?_ ?_ ?_ ?_ hz'
  · rintro z' ⟨t, m', hm', hz'⟩
    obtain ⟨N, m, hm, e1⟩ := hlift _ m' hm'
    obtain ⟨z, hz⟩ := exists_pow_smul_eq σ t (lmk x M σ m)
    refine ⟨N, z, gMem_piece_of_smul t m hm hz, smul_pow_inj (Finset.Subset.refl σ) t ?_⟩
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
theorem gExists_cob_of_exact {𝒜' : 𝔐 → AddSubgroup R} {𝒢 : 𝔐 → AddSubgroup M}
    {𝒢' : 𝔐 → AddSubgroup M'} {e : J → 𝔐} (hC : GCompat 𝒜' 𝒢 x e) {h : R} (hh : h ∈ 𝒜' 0)
    (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' n)
    (hlift : ∀ n, ∀ m' ∈ 𝒢' n, ∃ (N : ℕ) (m : M), m ∈ 𝒢 n ∧ φ m = g h ^ N • m')
    (hker : ∀ m : M, φ m = 0 → ∃ N : ℕ, h ^ N • m = 0) {n : 𝔐} {p : ℕ}
    (hex : LocCechExactAt x' M' (locCechPieceG x' M' 𝒢' e n) p)
    (c : LocCechCochain x M) (hc : ∀ σ, c σ ∈ locCechPieceG x M 𝒢 e n σ)
    (hsupp : ∀ σ : Finset J, σ.card ≠ p → c σ = 0) (hcoc : locCechD x M c = 0) :
    ∃ (m : ℕ) (b : LocCechCochain x M), (∀ σ, b σ ∈ locCechPieceG x M 𝒢 e n σ) ∧
      (∀ σ : Finset J, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD x M b = h ^ m • c := by
  classical
  have hpow : ∀ (N : ℕ) {σ : Finset J} {z : LocCechObj x M σ},
      z ∈ locCechPieceG x M 𝒢 e n σ → h ^ N • z ∈ locCechPieceG x M 𝒢 e n σ := fun N σ z hz =>
    gPiece_cast (gPiece_smul hC (hC.pow_mem hh N) hz) (by module)
  obtain ⟨b', hb', hbs', hbd'⟩ := hex (fun σ => semiLoc g hx φ hφ σ (c σ))
    (fun σ => gSemiLoc_mem_piece g hx φ hφ e h𝒢 (hc σ))
    (fun σ hσ => by rw [hsupp σ hσ, map_zero])
    (by
      funext τ
      rw [semiLoc_d, hcoc]
      exact map_zero _)
  have h1 : ∀ σ : Finset J, ∃ (N : ℕ) (z : LocCechObj x M σ),
      z ∈ locCechPieceG x M 𝒢 e n σ ∧ semiLoc g hx φ hφ σ z = g h ^ N • b' σ ∧
      (b' σ = 0 → z = 0) := by
    intro σ
    by_cases h0 : b' σ = 0
    · exact ⟨0, 0, zero_mem _, by rw [map_zero, h0, smul_zero], fun _ => rfl⟩
    · obtain ⟨N, z, hz, e1⟩ := gExists_lift_semiLoc g hx φ hφ hC hh hlift (hb' σ)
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


end Semi

section Lin

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) {𝔐 : Type w} [AddCommGroup 𝔐]

/-- The induced maps send the pieces into the pieces. -/
theorem gLocMapGen_mem_piece (𝒢 : 𝔐 → AddSubgroup M) (ℋ : 𝔐 → AddSubgroup N) (ε : J → 𝔐)
    (h : ∀ n, ∀ y ∈ 𝒢 n, f y ∈ ℋ n) (n : 𝔐) (σ : Finset J) (z : LocCechObj x M σ)
    (hz : z ∈ locCechPieceG x M 𝒢 ε n σ) : locMapGen x f σ z ∈ locCechPieceG x N ℋ ε n σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => locMapGen x f σ z ∈ locCechPieceG x N ℋ ε n σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, hk⟩
    refine AddSubgroup.subset_closure ⟨k, f m, h _ m hm, ?_⟩
    rw [← map_smul, hk, locMapGen_mk]
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ hy hy'
    rw [map_add]; exact add_mem hy hy'
  · intro y _ hy
    rw [map_neg]; exact neg_mem hy

/-- One direction of the transport. -/
theorem gLocCechExactAt_of_maps (g : N →ₗ[R] M) (hgf : g.comp f = LinearMap.id)
    (𝒢 : 𝔐 → AddSubgroup M) (ℋ : 𝔐 → AddSubgroup N) (ε : J → 𝔐)
    (hf : ∀ n, ∀ y ∈ 𝒢 n, f y ∈ ℋ n) (hg : ∀ n, ∀ z ∈ ℋ n, g z ∈ 𝒢 n) (n : 𝔐) (p : ℕ)
    (hex : LocCechExactAt x N (locCechPieceG x N ℋ ε n) p) :
    LocCechExactAt x M (locCechPieceG x M 𝒢 ε n) p := by
  intro c hc hpos hd
  have hcomm : ∀ (c : LocCechCochain x M) (τ : Finset J),
      locMapGen x f τ (locCechD x M c τ) = locCechD x N (fun σ => locMapGen x f σ (c σ)) τ :=
    fun c τ => map_locCechD x (fun σ => (locMapGen x f σ).toAddMonoidHom) c τ
      fun i _ z => locMapGen_res x f (Finset.erase_subset i τ) z
  have hcomm' : ∀ (b : LocCechCochain x N) (τ : Finset J),
      locMapGen x g τ (locCechD x N b τ) = locCechD x M (fun σ => locMapGen x g σ (b σ)) τ :=
    fun b τ => map_locCechD x (fun σ => (locMapGen x g σ).toAddMonoidHom) b τ
      fun i _ z => locMapGen_res x g (Finset.erase_subset i τ) z
  obtain ⟨b, hb, hbpos, hdb⟩ := hex (fun σ => locMapGen x f σ (c σ))
    (fun σ => gLocMapGen_mem_piece x f 𝒢 ℋ ε hf n σ _ (hc σ))
    (fun σ hσ => by rw [hpos σ hσ, map_zero])
    (funext fun τ => by rw [← hcomm, hd]; exact map_zero _)
  refine ⟨fun σ => locMapGen x g σ (b σ),
    fun σ => gLocMapGen_mem_piece x g ℋ 𝒢 ε hg n σ _ (hb σ),
    fun σ hσ => by
      change locMapGen x g σ (b σ) = 0
      rw [hbpos σ hσ, map_zero], funext fun τ => ?_⟩
  rw [← hcomm', hdb, locMapGen_comp, hgf, locMapGen_id]

end Lin

end QHKernels.RationalOmega5

end
