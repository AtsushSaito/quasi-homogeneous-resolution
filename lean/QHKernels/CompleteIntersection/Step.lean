module

/-
CompleteIntersection/Step.lean — the induction step of the complete intersection computation:
the sequence `0 → M(-d) → M → M/gM → 0` for a homogeneous non-zero-divisor `g` on a module `M`
with a family of subgroups `𝒢` (a grading), at the level of the augmented Čech complexes of
localisations (Spec/CechRees.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `locExists`, `powSmulMk`, `smulCancel`: fractions in `M[1/x_σ]`.
* `prodPow_mem`, `piece_res`, `piece_dmem`, `exists_of_mem_piece`: the pieces.
* `sesData`: the short exact sequence of complexes of pieces in degree `n`.
* `step_general`: the four properties pass from `M` to `M₂` (any `β : M → M₂` with kernel `gM`).
* `cechRegularElementStep : Spec.CechRegularElementStep`.
-/
public import QHKernels.CompleteIntersection.Chase
public import QHKernels.TopForms.Chain.Transfer
public import QHKernels.Spec.CompleteIntersection

@[expose] public section

namespace QHKernels.CompleteIntersection

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega2
open scoped Pointwise

universe u v v₂

section Frac

variable {R : Type u} [CommRing R] {J : Type} (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M]

theorem powSmulMk (σ : Finset J) (k : ℕ) (m : M) :
    (∏ i ∈ σ, x i) ^ k • (LocalizedModule.mk m ⟨(∏ i ∈ σ, x i) ^ k, k, rfl⟩ :
      LocalizedModule (Submonoid.powers (∏ i ∈ σ, x i)) M) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m := by
  rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
  exact LocalizedModule.mk_cancel (⟨(∏ i ∈ σ, x i) ^ k, k, rfl⟩ :
    Submonoid.powers (∏ i ∈ σ, x i)) m

theorem locExists (σ : Finset J) (z : LocalizedModule (Submonoid.powers (∏ i ∈ σ, x i)) M) :
    ∃ (k : ℕ) (m : M), (∏ i ∈ σ, x i) ^ k • z =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨s, k, rfl⟩ := s
    exact ⟨k, m, powSmulMk x σ k m⟩

theorem smulCancel (σ : Finset J) (k : ℕ)
    {z z' : LocalizedModule (Submonoid.powers (∏ i ∈ σ, x i)) M}
    (h : (∏ i ∈ σ, x i) ^ k • z = (∏ i ∈ σ, x i) ^ k • z') : z = z' :=
  IsLocalizedModule.smul_injective
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)
    (⟨(∏ i ∈ σ, x i) ^ k, k, rfl⟩ : Submonoid.powers (∏ i ∈ σ, x i)) h

end Frac

section Pieces

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ)

theorem mem_of_eq {i i' : ℤ} (h : i = i') {m : M} (hm : m ∈ 𝒢 i) : m ∈ 𝒢 i' := h ▸ hm

variable {x 𝒢 e} (hx : ∀ (j : J) (i : ℤ), ∀ m ∈ 𝒢 i, x j • m ∈ 𝒢 (i + e j))
include hx

omit [LinearOrder J] in
theorem prod_mem (s : Finset J) {i : ℤ} {m : M} (hm : m ∈ 𝒢 i) :
    (∏ j ∈ s, x j) • m ∈ 𝒢 (i + ∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_smul]
    exact mem_of_eq 𝒢 (by ring) (hx j _ _ ih)

omit [LinearOrder J] in
theorem prodPow_mem (s : Finset J) (k : ℕ) {i : ℤ} {m : M} (hm : m ∈ 𝒢 i) :
    (∏ j ∈ s, x j) ^ k • m ∈ 𝒢 (i + k * ∑ j ∈ s, e j) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact mem_of_eq 𝒢 (by push_cast; ring) (prod_mem hx s ih)

theorem piece_res {σ τ : Finset J} (h : σ ⊆ τ) {n : ℤ} {z : LocCechObj x M σ}
    (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    locCechRes x M σ τ z ∈ locCechPiece x M 𝒢 e n τ := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun z _ => locCechRes x M σ τ z ∈ locCechPiece x M 𝒢 e n τ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, hz⟩
    refine AddSubgroup.subset_closure ⟨k, (∏ i ∈ τ \ σ, x i) ^ k • m, ?_, ?_⟩
    · refine mem_of_eq 𝒢 ?_ (prodPow_mem hx (τ \ σ) k hm)
      rw [← Finset.sum_sdiff h]; ring
    · have e1 : (∏ i ∈ τ, x i) ^ k = (∏ i ∈ τ \ σ, x i) ^ k * (∏ i ∈ σ, x i) ^ k := by
        rw [← mul_pow, Finset.prod_sdiff h]
      rw [e1, mul_smul, ← LinearMap.map_smul, hz, locCechRes_mk x M h, LinearMap.map_smul]
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a _ ha; rw [map_neg]; exact neg_mem ha

theorem piece_dmem {n : ℤ} (c : LocCechCochain x M)
    (hc : ∀ σ, c σ ∈ locCechPiece x M 𝒢 e n σ) (τ : Finset J) :
    locCechD x M c τ ∈ locCechPiece x M 𝒢 e n τ := by
  rw [locCechD_apply]
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (piece_res hx (Finset.erase_subset i τ) (hc _)) _

omit [LinearOrder J] in
theorem exists_of_mem_piece {n : ℤ} {σ : Finset J} {z : LocCechObj x M σ}
    (hz : z ∈ locCechPiece x M 𝒢 e n σ) :
    ∃ (k : ℕ) (m : M), m ∈ 𝒢 (n + k * ∑ i ∈ σ, e i) ∧ (∏ i ∈ σ, x i) ^ k • z =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m := by
  refine AddSubgroup.closure_induction (p := fun z _ => ∃ (k : ℕ) (m : M),
      m ∈ 𝒢 (n + k * ∑ i ∈ σ, e i) ∧ (∏ i ∈ σ, x i) ^ k • z =
        LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m) ?_ ?_ ?_ ?_ hz
  · intro z hz; exact hz
  · exact ⟨0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  · rintro z₁ z₂ _ _ ⟨k₁, m₁, hm₁, h₁⟩ ⟨k₂, m₂, hm₂, h₂⟩
    refine ⟨k₁ + k₂, (∏ i ∈ σ, x i) ^ k₂ • m₁ + (∏ i ∈ σ, x i) ^ k₁ • m₂,
      add_mem (mem_of_eq 𝒢 (by push_cast; ring) (prodPow_mem hx σ k₂ hm₁))
        (mem_of_eq 𝒢 (by push_cast; ring) (prodPow_mem hx σ k₁ hm₂)), ?_⟩
    rw [map_add, LinearMap.map_smul, LinearMap.map_smul, ← h₁, ← h₂, smul_add, smul_smul,
      smul_smul, ← pow_add, ← pow_add, add_comm k₂ k₁]
  · rintro z _ ⟨k, m, hm, h⟩
    exact ⟨k, -m, neg_mem hm, by rw [smul_neg, h, map_neg]⟩

end Pieces

section SES

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  {M : Type v} [AddCommGroup M] [Module R M] {M₂ : Type v₂} [AddCommGroup M₂] [Module R M₂]

/-- Multiplication by `g` on `M[1/x_σ]`. -/
def smulHom (g : R) (σ : Finset J) : LocCechObj x M σ →+ LocCechObj x M σ where
  toFun z := g • z
  map_zero' := smul_zero g
  map_add' := smul_add g

omit [LinearOrder J] in
theorem smulHom_apply (g : R) (σ : Finset J) (z : LocCechObj x M σ) : smulHom x g σ z = g • z :=
  rfl

omit [LinearOrder J] in
theorem smulHom_injective {g : R} (hreg : IsSMulRegular M g) (σ : Finset J) :
    Function.Injective (smulHom (M := M) x g σ) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  rw [smulHom_apply] at hz
  obtain ⟨k, m, hkm⟩ := locExists x σ z
  have h1 : LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M (g • m) = 0 := by
    rw [LinearMap.map_smul, ← hkm, smul_comm, hz, smul_zero]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ i ∈ σ, x i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)).mp h1
  have h2 : s • m = 0 := by
    apply hreg
    change g • s • m = g • 0
    rw [smul_comm, hs, smul_zero]
  have h3 : LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M m = 0 :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M)).mpr ⟨s, h2⟩
  exact smulCancel x σ k (by rw [hkm, h3, smul_zero])

variable {x} {𝒢 : ℤ → AddSubgroup M} {e : J → ℤ} {g : R} {d : ℤ} (β : M →ₗ[R] M₂)

/-- The short exact sequence of complexes of pieces in degree `n`. -/
theorem sesData (hx : ∀ (j : J) (i : ℤ), ∀ m ∈ 𝒢 i, x j • m ∈ 𝒢 (i + e j))
    (hg : ∀ i : ℤ, ∀ m ∈ 𝒢 i, g • m ∈ 𝒢 (i + d))
    (hsat : ∀ (i : ℤ) (m : M), g • m ∈ 𝒢 i → m ∈ 𝒢 (i - d)) (hreg : IsSMulRegular M g)
    (hβg : ∀ m, β (g • m) = 0) (hβker : ∀ m, β m = 0 → ∃ m', g • m' = m) (n : ℤ) :
    SESData (smulHom x g) (fun σ => (locMapGen x β σ).toAddMonoidHom)
      (locCechPiece x M 𝒢 e (n - d)) (locCechPiece x M 𝒢 e n)
      (locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e n) where
  hα σ τ h z := by
    simp only [smulHom_apply]
    exact ((locCechRes x M σ τ).map_smul g z).symm
  hβ σ τ h z := locMapGen_res x β h z
  inj σ := smulHom_injective x hreg σ
  memα σ z hz := by
    refine AddSubgroup.closure_induction
      (p := fun z _ => smulHom x g σ z ∈ locCechPiece x M 𝒢 e n σ) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨k, m, hm, h⟩
      refine AddSubgroup.subset_closure ⟨k, g • m, mem_of_eq 𝒢 (by ring) (hg _ m hm), ?_⟩
      rw [smulHom_apply, smul_comm, h, LinearMap.map_smul]
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro a _ ha; rw [map_neg]; exact neg_mem ha
  comp σ z := by
    obtain ⟨k, m, hkm⟩ := locExists x σ z
    refine smulCancel x σ k ?_
    simp only [smulHom_apply, LinearMap.toAddMonoidHom_coe, smul_zero]
    rw [← LinearMap.map_smul, smul_comm, hkm, LinearMap.map_smul, locMapGen_mk,
      ← LinearMap.map_smul, ← β.map_smul g m, hβg, map_zero]
  lift σ z hz := by
    have hle : locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e n σ ≤
        (locCechPiece x M 𝒢 e n σ).map (locMapGen x β σ).toAddMonoidHom := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro z ⟨k, q, hq, h⟩
      obtain ⟨m, hm, rfl⟩ := AddSubgroup.mem_map.mp hq
      refine ⟨LocalizedModule.mk m ⟨(∏ i ∈ σ, x i) ^ k, k, rfl⟩,
        AddSubgroup.subset_closure ⟨k, m, hm, powSmulMk x σ k m⟩, ?_⟩
      refine smulCancel x σ k ?_
      simp only [LinearMap.toAddMonoidHom_coe]
      rw [← LinearMap.map_smul, powSmulMk, locMapGen_mk, h]
      rfl
    obtain ⟨u, hu, hβu⟩ := AddSubgroup.mem_map.mp (hle hz)
    exact ⟨u, hu, hβu⟩
  memβ σ u hu :=
    locMapGen_mem_piece x β 𝒢 _ e (fun _ y hy => AddSubgroup.mem_map_of_mem _ hy) n σ u hu
  ker σ u hu hβu := by
    obtain ⟨k, m, hm, hkm⟩ := exists_of_mem_piece hx hu
    have h1 : LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M₂ (β m) = 0 := by
      rw [← locMapGen_mk, ← hkm, LinearMap.map_smul]
      simp only [LinearMap.toAddMonoidHom_coe] at hβu
      rw [hβu, smul_zero]
    obtain ⟨⟨_, l, rfl⟩, hs⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ i ∈ σ, x i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, x i)) M₂)).mp h1
    have h2 : β ((∏ i ∈ σ, x i) ^ l • m) = 0 := by
      rw [LinearMap.map_smul]; exact hs
    obtain ⟨m', hm'⟩ := hβker _ h2
    have hm'' : m' ∈ 𝒢 (n - d + ((k + l : ℕ) : ℤ) * ∑ i ∈ σ, e i) := by
      have := hsat _ m' (hm' ▸ prodPow_mem hx σ l hm)
      exact mem_of_eq 𝒢 (by push_cast; ring) this
    refine ⟨LocalizedModule.mk m' ⟨(∏ i ∈ σ, x i) ^ (k + l), k + l, rfl⟩,
      AddSubgroup.subset_closure ⟨k + l, m', hm'', powSmulMk x σ (k + l) m'⟩, ?_⟩
    refine smulCancel x σ (k + l) ?_
    rw [smulHom_apply, smul_comm, powSmulMk, ← LinearMap.map_smul, hm', LinearMap.map_smul, ← hkm,
      smul_smul, ← pow_add, add_comm l k]
  dmem c hc τ := piece_dmem hx c hc τ

/-- The four properties pass from `M` (position `D`, a-invariant `a`) to `M₂` (position `D - 1`,
a-invariant `a + d`), for any `β : M → M₂` whose kernel is `gM`. -/
theorem step_general (hx : ∀ (j : J) (i : ℤ), ∀ m ∈ 𝒢 i, x j • m ∈ 𝒢 (i + e j))
    (hg : ∀ i : ℤ, ∀ m ∈ 𝒢 i, g • m ∈ 𝒢 (i + d))
    (hsat : ∀ (i : ℤ) (m : M), g • m ∈ 𝒢 i → m ∈ 𝒢 (i - d)) (hreg : IsSMulRegular M g)
    (hβg : ∀ m, β (g • m) = 0) (hβker : ∀ m, β m = 0 → ∃ m', g • m' = m)
    (hd : 0 < d) {D : ℕ} (hD : 1 ≤ D) {a : ℤ}
    (hlow : ∀ p : ℕ, p < D → ∀ n : ℤ, LocCechExactAt x M (locCechPiece x M 𝒢 e n) p)
    (htop : ∀ n : ℤ, a < n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) D)
    (hne : ¬ LocCechExactAt x M (locCechPiece x M 𝒢 e a) D)
    (hhigh : ∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) p) :
    (∀ p : ℕ, p + 1 < D → ∀ n : ℤ,
      LocCechExactAt x M₂ (locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e n) p) ∧
    (∀ n : ℤ, a + d < n →
      LocCechExactAt x M₂ (locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e n) (D - 1)) ∧
    ¬ LocCechExactAt x M₂ (locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e (a + d))
      (D - 1) ∧
    (∀ p : ℕ, D - 1 < p → ∀ n : ℤ, a + d ≤ n →
      LocCechExactAt x M₂ (locCechPiece x M₂ (fun i => (𝒢 i).map β.toAddMonoidHom) e n) p) := by
  have S := fun n => sesData β hx hg hsat hreg hβg hβker n
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨fun p hp n => ?_, fun n hn => ?_, fun hEx => ?_, fun p hp n hn => ?_⟩
  · exact exact_of_ses (S n) (hlow (p + 1) hp _) (hlow p (by omega) n)
  · exact exact_of_ses (S n) (htop _ (by omega)) (hlow D (by omega) n)
  · apply hne
    intro c hc hc0 hdc
    have hS := S (a + d)
    rw [add_sub_cancel_right] at hS
    -- `g c` is a cocycle of degree `a + d` at the position `D + 1`
    obtain ⟨b, hb, hb0, hdb⟩ := htop (a + d) (by omega) (fun σ => smulHom x g σ (c σ))
      (fun σ => hS.memα σ _ (hc σ)) (fun σ hσ => by simp only [hc0 σ hσ, map_zero])
      (by rw [← map_locCechD_fun _ hS.hα, hdc]; funext τ; exact map_zero _)
    obtain ⟨e', he', he'0, hde'⟩ := coboundary_of_ses hS hEx c b hb
      (fun σ hσ => hb0 σ (by omega)) (fun τ => by rw [hdb])
    exact ⟨e', he', he'0, hde'⟩
  · rcases Nat.lt_or_ge (D + 1) p with h | h
    · exact exact_of_ses (S n) (hhigh _ (by omega) _ (by omega)) (hhigh p h n (by omega))
    · obtain rfl : p = D + 1 := by omega
      exact exact_of_ses (S n) (hhigh _ (by omega) _ (by omega)) (htop n (by omega))

end SES

theorem cechRegularElementStep : CechRegularElementStep.{u, v} := by
  intro R _ J _ x M _ _ 𝒢 e g d D a hx hg hsat hreg hd hD hlow htop hne hhigh
  refine step_general (g • (⊤ : Submodule R M)).mkQ hx hg hsat hreg (fun m => ?_)
    (fun m hm => ?_) hd hD hlow htop hne hhigh
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul m g ⊤ trivial
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨b, -, hb⟩ := hm
    exact ⟨b, hb⟩

end QHKernels.CompleteIntersection

end
