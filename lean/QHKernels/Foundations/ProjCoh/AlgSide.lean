module

/-
Foundations/ProjCoh/AlgSide.lean — proofs for packages P1 (algebra side) and P2 of lean/PLAN-rationality.md
§7: `Spec.AwayCechIffLocCechOfEmbedding`, `Spec.AwayCechIffLocCech`, `Spec.RayCechIffMultigraded`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `setCech_iff_locCech`: if additive maps `e σ : F σ → M[1/x_σ]` are injective, have image `G σ`
  and commute with the restriction maps, the alternating complex of the system `F` and the
  complex of the `G σ` are exact at the same positions.
* `emb`: the map `(S_{F_σ})_0 → A[1/∏_{i ∈ σ} φ (F i)]`, `b / F_σ^n ↦ φ b / (φ F)_σ^n`
  (`emb_mk`); injective for `φ` injective; its image is the piece of degree `0`; compatible with
  `awayCechRes` and `locCechRes`.
-/
public import QHKernels.Spec.ProjCohAlg
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.ProjCoh

open HomogeneousLocalization QHKernels.Spec QHKernels.CechRees

universe u v w

section Generic

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]
  (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
  {F : Finset J → Type w} [∀ σ, AddCommGroup (F σ)] (res : ∀ σ τ : Finset J, F σ →+ F τ)
  (e : ∀ σ, F σ →+ LocCechObj x M σ)

theorem locCechD_map
    (hc : ∀ σ τ : Finset J, σ ⊆ τ → ∀ y, e τ (res σ τ y) = locCechRes x M σ τ (e σ y))
    (c : ∀ σ, F σ) (τ : Finset J) :
    locCechD x M (fun σ => e σ (c σ)) τ = e τ (setCechD res c τ) := by
  rw [locCechD_apply]
  unfold setCechD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hc _ _ (Finset.erase_subset _ _)]
  rfl

theorem setCech_iff_locCech (hinj : ∀ σ, Function.Injective (e σ))
    (hrange : ∀ σ z, z ∈ G σ ↔ ∃ y, e σ y = z)
    (hc : ∀ σ τ : Finset J, σ ⊆ τ → ∀ y, e τ (res σ τ y) = locCechRes x M σ τ (e σ y))
    (p : ℕ) : SetCechExactAt res p ↔ LocCechExactAt x M G p := by
  constructor
  · intro h c hG hsupp hcoc
    choose c' hc' using fun σ => (hrange σ (c σ)).mp (hG σ)
    have hcc : (fun σ => e σ (c' σ)) = c := funext hc'
    obtain ⟨b', hb', hbc⟩ := h c'
      (fun σ hσ => hinj σ (by rw [hc', hsupp σ hσ, map_zero])) (by
        funext τ
        apply hinj τ
        rw [← locCechD_map x M res e hc, hcc, hcoc]
        exact (map_zero _).symm)
    refine ⟨fun σ => e σ (b' σ), fun σ => (hrange σ _).mpr ⟨_, rfl⟩,
      fun σ hσ => by change e σ (b' σ) = 0; rw [hb' σ hσ, map_zero], ?_⟩
    funext τ
    rw [locCechD_map x M res e hc, hbc, hc']
  · intro h c' hsupp hcoc
    obtain ⟨b, hbG, hb, hbc⟩ := h (fun σ => e σ (c' σ)) (fun σ => (hrange σ _).mpr ⟨_, rfl⟩)
      (fun σ hσ => by rw [hsupp σ hσ, map_zero]) (by
        funext τ
        rw [locCechD_map x M res e hc, hcoc]
        exact map_zero _)
    choose b' hb' using fun σ => (hrange σ (b σ)).mp (hbG σ)
    have hbb : (fun σ => e σ (b' σ)) = b := funext hb'
    refine ⟨b', fun σ hσ => hinj σ (by rw [hb', hb σ hσ, map_zero]), ?_⟩
    funext τ
    apply hinj τ
    rw [← locCechD_map x M res e hc, hbb, hbc]

end Generic

section Emb

variable {S : Type u} [CommRing S] {τ : Type v} [SetLike τ S] [AddSubgroupClass τ S]
  (ℬ : ℕ → τ) [GradedRing ℬ] {J : Type} [LinearOrder J] (F : J → S)
  {A : Type w} [CommRing A] (φ : S →+* A)

omit [LinearOrder J] in
theorem powers_le_comap (σ : Finset J) :
    Submonoid.powers (∏ i ∈ σ, F i) ≤
      (Submonoid.powers (∏ i ∈ σ, φ (F i))).comap φ := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp [map_prod]⟩

/-- `(S_{F_σ})_0 → A[1/∏_{i ∈ σ} φ (F i)]`. -/
noncomputable def emb (σ : Finset J) :
    Away ℬ (∏ i ∈ σ, F i) →+ LocCechObj (fun j => φ (F j)) A σ :=
  ((IsLocalization.map (Localization (Submonoid.powers (∏ i ∈ σ, φ (F i)))) φ
    (powers_le_comap F φ σ)).comp
      (algebraMap (Away ℬ (∏ i ∈ σ, F i))
        (Localization (Submonoid.powers (∏ i ∈ σ, F i))))).toAddMonoidHom

omit [LinearOrder J] in
theorem emb_mk (σ : Finset J) {d : ℕ} (hg : ∏ i ∈ σ, F i ∈ ℬ d) (n : ℕ) (b : S)
    (hb : b ∈ ℬ (n • d)) :
    emb ℬ F φ σ (Away.mk ℬ hg n b hb) =
      LocalizedModule.mk (φ b) (⟨(∏ i ∈ σ, φ (F i)) ^ n, n, rfl⟩ :
        Submonoid.powers (∏ i ∈ σ, φ (F i))) := by
  change IsLocalization.map (Localization (Submonoid.powers (∏ i ∈ σ, φ (F i)))) φ
    (powers_le_comap F φ σ) (Away.mk ℬ hg n b hb).val = _
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  change Localization.mk (φ b) _ = Localization.mk (φ b) _
  congr 1
  exact Subtype.ext (by simp [map_prod])

end Emb

section Smul

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]

theorem smul_pow_cancel {σ υ : Finset J} (h : σ ⊆ υ) (n : ℕ) {z z' : LocCechObj x M υ}
    (hz : (∏ i ∈ σ, x i) ^ n • z = (∏ i ∈ σ, x i) ^ n • z') : z = z' := by
  have hu := isUnit_of_subset x M h ⟨(∏ i ∈ σ, x i) ^ n, n, rfl⟩
  exact ((Module.End.isUnit_iff _).mp hu).injective hz

end Smul

section EmbProps

variable {S : Type u} [CommRing S] {τ : Type v} [SetLike τ S] [AddSubgroupClass τ S]
  (ℬ : ℕ → τ) [GradedRing ℬ] {J : Type} [LinearOrder J] (F : J → S) (m : J → ℕ)
  (hF : ∀ j, F j ∈ ℬ (m j)) {A : Type w} [CommRing A] (φ : S →+* A)

omit [LinearOrder J] in
include hF in
theorem prod_mem (σ : Finset J) : ∏ i ∈ σ, F i ∈ ℬ (∑ i ∈ σ, m i) :=
  SetLike.prod_mem_graded ℬ m F fun i _ => hF i

omit [LinearOrder J] in
include hF in
theorem emb_injective (hφ : Function.Injective φ) (σ : Finset J) :
    Function.Injective (emb ℬ F φ σ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (prod_mem ℬ F m hF σ) y
  rw [emb_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hy
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := hy
  have h0 : (∏ i ∈ σ, F i) ^ k * b = 0 := by
    apply hφ
    simpa [Submonoid.smul_def, map_prod] using hu
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, ← Localization.mk_zero 1,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨⟨(∏ i ∈ σ, F i) ^ k, k, rfl⟩, by simp [h0]⟩

omit [LinearOrder J] in
theorem smul_mk_self (σ : Finset J) (n : ℕ) (a : A) :
    (∏ i ∈ σ, φ (F i)) ^ n • (LocalizedModule.mk a (⟨(∏ i ∈ σ, φ (F i)) ^ n, n, rfl⟩ :
        Submonoid.powers (∏ i ∈ σ, φ (F i))) : LocCechObj (fun j => φ (F j)) A σ) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, φ (F i))) A a := by
  rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (⟨(∏ i ∈ σ, φ (F i)) ^ n, n, rfl⟩ :
    Submonoid.powers (∏ i ∈ σ, φ (F i))) a

include hF in
theorem mem_piece_iff (𝒜' : ℤ → AddSubgroup A)
    (H : ∀ (j : ℕ) (a : A), a ∈ 𝒜' (j : ℤ) ↔ ∃ b ∈ ℬ j, φ b = a) (σ : Finset J)
    (z : LocCechObj (fun j => φ (F j)) A σ) :
    z ∈ locCechPiece (fun j => φ (F j)) A 𝒜' (fun j => (m j : ℤ)) 0 σ ↔
      ∃ y, emb ℬ F φ σ y = z := by
  have hcast : ∀ n : ℕ, (0 + (n : ℤ) * ∑ i ∈ σ, (m i : ℤ)) = ((n • ∑ i ∈ σ, m i : ℕ) : ℤ) :=
    fun n => by simp
  constructor
  · intro hz
    have hle : locCechPiece (fun j => φ (F j)) A 𝒜' (fun j => (m j : ℤ)) 0 σ ≤
        (emb ℬ F φ σ).range := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro z ⟨k, a, ha, hka⟩
      rw [hcast k] at ha
      obtain ⟨b, hb, rfl⟩ := (H _ a).mp ha
      refine ⟨Away.mk ℬ (prod_mem ℬ F m hF σ) k b hb, ?_⟩
      rw [emb_mk]
      refine smul_pow_cancel (fun j => φ (F j)) A (Finset.Subset.refl σ) k ?_
      rw [hka]
      exact smul_mk_self F φ σ k (φ b)
    exact hle hz
  · rintro ⟨y, rfl⟩
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (prod_mem ℬ F m hF σ) y
    rw [emb_mk]
    refine AddSubgroup.subset_closure ⟨n, φ b, ?_, smul_mk_self F φ σ n (φ b)⟩
    rw [hcast n]
    exact (H _ _).mpr ⟨b, hb, rfl⟩

theorem emb_res {σ υ : Finset J} (h : σ ⊆ υ) (y : Away ℬ (∏ i ∈ σ, F i)) :
    emb ℬ F φ υ (awayCechRes ℬ F m hF σ υ y) =
      locCechRes (fun j => φ (F j)) A σ υ (emb ℬ F φ σ y) := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (prod_mem ℬ F m hF σ) y
  rw [show awayCechRes ℬ F m hF σ υ = _ from dite_eq_left h]
  change emb ℬ F φ υ (awayMap ℬ (SetLike.prod_mem_graded ℬ m F fun i (_ : i ∈ υ \ σ) => hF i)
    ((Finset.prod_sdiff h).symm.trans (mul_comm _ _))
    (Away.mk ℬ (prod_mem ℬ F m hF σ) n b hb)) = _
  rw [awayMap_mk, emb_mk, emb_mk]
  refine smul_pow_cancel (fun j => φ (F j)) A h n ?_
  rw [← map_smul, smul_mk_self F φ σ n (φ b), locCechRes_mk _ _ h,
    LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  have hprod : ∏ i ∈ υ, φ (F i) = (∏ i ∈ σ, φ (F i)) * φ (∏ i ∈ υ \ σ, F i) := by
    rw [map_prod, mul_comm, Finset.prod_sdiff h]
  simp only [one_smul, Submonoid.smul_def, smul_eq_mul, map_mul, map_pow, hprod, mul_pow]
  ring

end EmbProps

/-- Target for `Spec.AwayCechIffLocCechOfEmbedding`. -/
theorem awayCechIffLocCechOfEmbedding : Spec.AwayCechIffLocCechOfEmbedding.{u, v, w} := by
  intro S _ τ _ _ ℬ _ J _ F m hF A _ φ 𝒜' hφ H p
  exact setCech_iff_locCech (fun j => φ (F j)) A _ (awayCechRes ℬ F m hF) (emb ℬ F φ)
    (emb_injective ℬ F m hF φ hφ) (mem_piece_iff ℬ F m hF φ 𝒜' H)
    (fun σ υ h y => emb_res ℬ F m hF φ h y) p

/-- Target for `Spec.AwayCechIffLocCech`. -/
theorem awayCechIffLocCech : Spec.AwayCechIffLocCech.{u, v} := by
  intro S _ τ _ _ ℬ _ J _ F m hF p
  refine awayCechIffLocCechOfEmbedding S τ ℬ J F m hF S (RingHom.id S) (natPieceInt ℬ)
    Function.injective_id (fun j a => ?_) p
  simp only [natPieceInt, Int.natCast_nonneg, ite_true, Int.toNat_natCast, RingHom.id_apply,
    exists_eq_right]
  exact Iff.rfl

/-- Target for `Spec.RayCechIffMultigraded`. -/
theorem rayCechIffMultigraded : Spec.RayCechIffMultigraded.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ χ S _ _ ℬ _ φ hray J _ F m hF p
  refine (awayCechIffLocCech S (Submodule k S) ℬ J F m hF p).symm.trans ?_
  refine awayCechIffLocCechOfEmbedding S (Submodule k S) ℬ J F m hF A (φ : S →+* A)
    (fun n : ℤ => (𝒜 (n • χ)).toAddSubgroup) hray.1 (fun j a => ?_) p
  rw [Submodule.mem_toAddSubgroup, natCast_zsmul]
  exact (hray.2 j a).symm

end QHKernels.ProjCoh

end
