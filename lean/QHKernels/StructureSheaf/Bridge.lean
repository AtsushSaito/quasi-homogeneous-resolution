module

/-
StructureSheaf/Bridge.lean — the bridge between `LocalCohPieceVanishes` of Spec/GradedCech.lean
(cochains on all tuples, with values in the fraction field) and `LocCechExactAt` of
Spec/CechRees.lean (alternating cochains in the localisations), for a graded domain and non-zero
homogeneous elements, positions `≥ 2` (`LocalCohPieceIffLocCech` of Spec/RationalO.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `incRes`: the system of the inclusions of a family of subgroups of one group.
* `tupleCech_incRes_iff`, `setCech_incRes_iff`: the complexes of Spec/CechCompare.lean for this
  system, written with cochains with values in the ambient group.
* `natPieceInt_mul`: the family `natPieceInt 𝒜` is stable under homogeneous multiples.
* `cechPiece_eq_ambPiece`: the piece of a tuple is the piece of its set of indices.
* `localCohPieceIffLocCech`: the target.
-/
public import QHKernels.StructureSheaf.LocAmb
public import QHKernels.Foundations.ProjCoh.CechCompare
public import QHKernels.Spec.RationalO

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.CechRees

universe u v

/-! ### The system of inclusions of a family of subgroups -/

section Inc

variable {K : Type v} [AddCommGroup K] {J : Type} [LinearOrder J] (A : Finset J → AddSubgroup K)

open Classical in
/-- The inclusion `A σ → A τ` when `A σ ≤ A τ`, and `0` otherwise. -/
noncomputable def incRes (σ τ : Finset J) : A σ →+ A τ :=
  if h : A σ ≤ A τ then AddSubgroup.inclusion h else 0

omit [LinearOrder J] in
theorem coe_incRes {σ τ : Finset J} (h : A σ ≤ A τ) (z : A σ) : (incRes A σ τ z : K) = z := by
  unfold incRes
  rw [dite_eq_left h]
  rfl

omit [LinearOrder J] in
theorem incRes_self (σ : Finset J) : incRes A σ σ = AddMonoidHom.id (A σ) :=
  AddMonoidHom.ext fun z => Subtype.ext (coe_incRes A le_rfl z)

omit [LinearOrder J] in
theorem incRes_comp (hA : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) {σ τ υ : Finset J} (h1 : σ ⊆ τ)
    (h2 : τ ⊆ υ) : (incRes A τ υ).comp (incRes A σ τ) = incRes A σ υ :=
  AddMonoidHom.ext fun z => Subtype.ext (by
    rw [AddMonoidHom.comp_apply, coe_incRes A (hA _ _ h2), coe_incRes A (hA _ _ h1),
      coe_incRes A (hA _ _ (h1.trans h2))])

theorem image_face_subset {p : ℕ} (t : Fin (p + 1) → J) (j : Fin (p + 1)) :
    Finset.univ.image (t ∘ j.succAbove) ⊆ Finset.univ.image t := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨j.succAbove i, Finset.mem_univ _, rfl⟩

theorem coe_tupleCechD (hA : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) {p : ℕ}
    (c : ∀ s : Fin (p + 1) → J, A (Finset.univ.image s)) (t : Fin (p + 2) → J) :
    ((tupleCechD (incRes A) c t : A (Finset.univ.image t)) : K) =
      cechD (fun s => (c s : K)) t := by
  have h := map_sum (A (Finset.univ.image t)).subtype
    (fun j : Fin (p + 2) => (-1 : ℤ) ^ (j : ℕ) •
      incRes A (Finset.univ.image (t ∘ j.succAbove)) (Finset.univ.image t)
        (c (t ∘ j.succAbove))) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_zsmul _ _ _).trans
    (congrArg _ (coe_incRes A (hA _ _ (image_face_subset t j)) _))

theorem coe_setCechD (hA : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) (c : ∀ σ : Finset J, A σ)
    (τ : Finset J) :
    ((setCechD (incRes A) c τ : A τ) : K) = ambCechD (fun σ => (c σ : K)) τ := by
  have h := map_sum (A τ).subtype
    (fun i : J => ((-1 : ℤ) ^ (τ.filter (· < i)).card) •
      incRes A (τ.erase i) τ (c (τ.erase i))) τ
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_zsmul _ _ _).trans
    (congrArg _ (coe_incRes A (hA _ _ (Finset.erase_subset i τ)) _))

/-- The unordered complex of the system of inclusions, with cochains in the ambient group. -/
theorem tupleCech_incRes_iff (hA : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) (p : ℕ) :
    TupleCechExactAt (incRes A) p ↔
      ∀ c : (Fin (p + 2) → J) → K, (∀ s, c s ∈ A (Finset.univ.image s)) → cechD c = 0 →
        ∃ b : (Fin (p + 1) → J) → K, (∀ s, b s ∈ A (Finset.univ.image s)) ∧ cechD b = c := by
  constructor
  · intro hT c hc hdc
    obtain ⟨b', hb'⟩ := hT (fun t => ⟨c t, hc t⟩) (funext fun t =>
      Subtype.ext ((coe_tupleCechD A hA _ t).trans (congrFun hdc t)))
    refine ⟨fun s => (b' s : K), fun s => (b' s).2, funext fun t => ?_⟩
    exact (coe_tupleCechD A hA b' t).symm.trans (congrArg Subtype.val (congrFun hb' t))
  · intro h c' hdc'
    obtain ⟨b, hb, hdb⟩ := h (fun t => (c' t : K)) (fun t => (c' t).2) (funext fun t =>
      (coe_tupleCechD A hA c' t).symm.trans (congrArg Subtype.val (congrFun hdc' t)))
    exact ⟨fun s => ⟨b s, hb s⟩, funext fun t =>
      Subtype.ext ((coe_tupleCechD A hA _ t).trans (congrFun hdb t))⟩

/-- The alternating complex of the system of inclusions is the ambient complex. -/
theorem setCech_incRes_iff [Fintype J] (hA : ∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) (q : ℕ) :
    SetCechExactAt (incRes A) q ↔ AmbCechExactOn Finset.univ A q := by
  constructor
  · intro hS c hcA hcp hdc
    obtain ⟨b', hb'p, hb'⟩ := hS (fun σ => ⟨c σ, hcA σ⟩)
      (fun σ hσ => Subtype.ext (hcp σ fun h => hσ h.2))
      (funext fun τ => Subtype.ext ((coe_setCechD A hA _ τ).trans
        (hdc τ (Finset.subset_univ _))))
    refine ⟨fun σ => (b' σ : K), fun σ => (b' σ).2, fun σ hσ => ?_, fun τ _ => ?_⟩
    · exact congrArg Subtype.val (hb'p σ fun h => hσ ⟨Finset.subset_univ _, h⟩)
    · exact (coe_setCechD A hA b' τ).symm.trans (congrArg Subtype.val (congrFun hb' τ))
  · intro h c' hc'p hdc'
    obtain ⟨b, hbA, hbp, hdb⟩ := h (fun σ => (c' σ : K)) (fun σ => (c' σ).2)
      (fun σ hσ => congrArg Subtype.val (hc'p σ fun h => hσ ⟨Finset.subset_univ _, h⟩))
      (fun τ _ => (coe_setCechD A hA c' τ).symm.trans
        (congrArg Subtype.val (congrFun hdc' τ)))
    exact ⟨fun σ => ⟨b σ, hbA σ⟩, fun σ hσ => Subtype.ext (hbp σ fun h => hσ h.2),
      funext fun τ => Subtype.ext ((coe_setCechD A hA _ τ).trans
        (hdb τ (Finset.subset_univ _)))⟩

end Inc

/-! ### The family `natPieceInt 𝒜` -/

section Graded

variable {R : Type u} [CommRing R] {τ : Type v} [SetLike τ R] [AddSubgroupClass τ R]
  (𝒜 : ℕ → τ)

theorem mem_natPieceInt_natCast {a : R} {j : ℕ} : a ∈ natPieceInt 𝒜 (j : ℤ) ↔ a ∈ 𝒜 j := by
  unfold natPieceInt
  rw [ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast]
  exact Iff.rfl

theorem eq_zero_of_mem_natPieceInt_neg {a : R} {i : ℤ} (hi : i < 0)
    (ha : a ∈ natPieceInt 𝒜 i) : a = 0 := by
  unfold natPieceInt at ha
  rw [ite_eq_right (not_le.mpr hi)] at ha
  exact AddSubgroup.mem_bot.mp ha

/-- `natPieceInt 𝒜` is stable under multiplication by powers of a homogeneous element. -/
theorem natPieceInt_mul [GradedRing 𝒜] {c : R} {d : ℕ} (hc : c ∈ 𝒜 d) (k : ℕ) (i : ℤ) (a : R)
    (ha : a ∈ natPieceInt 𝒜 i) : c ^ k * a ∈ natPieceInt 𝒜 ((k : ℤ) * (d : ℤ) + i) := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [eq_zero_of_mem_natPieceInt_neg 𝒜 hi ha, mul_zero]
    exact zero_mem _
  · lift i to ℕ using hi
    rw [mem_natPieceInt_natCast] at ha
    have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded k hc) ha
    have e' : (k : ℤ) * (d : ℤ) + (i : ℤ) = ((k • d + i : ℕ) : ℤ) := by
      rw [smul_eq_mul]
      push_cast
      ring
    rw [e', mem_natPieceInt_natCast]
    exact h

variable [IsDomain R] {J : Type} [LinearOrder J] (x : J → R) (e : J → ℕ)

omit [LinearOrder J] in
/-- The piece of a tuple in the format of `ambQ`. -/
theorem cechPiece_eq_ambQ (n : ℤ) {q : ℕ} (s : Fin q → J) (hf : ∏ i, x (s i) ≠ 0) :
    cechPiece 𝒜 x e n s =
      ambQ (algebraMap R (FractionRing R)) (natPieceInt 𝒜) n (∏ i, x (s i))
        (∑ i, (e (s i) : ℤ)) := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨m, j, a, ha, hj, hz⟩
    refine AddSubgroup.subset_closure ⟨m, a, ?_, ?_⟩
    · rw [← hj, mem_natPieceInt_natCast]
      exact ha
    · rw [← hz, map_pow, mul_comm]
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨k, a, ha, hz⟩
    rcases lt_or_ge (n + k * ∑ i, (e (s i) : ℤ)) 0 with hi | hi
    · have ha0 := eq_zero_of_mem_natPieceInt_neg 𝒜 hi ha
      rw [ha0, map_zero] at hz
      have hne : algebraMap R (FractionRing R) (∏ i, x (s i)) ^ k ≠ 0 :=
        pow_ne_zero _ fun h => hf (IsFractionRing.injective R (FractionRing R)
          (h.trans (map_zero _).symm))
      rw [(mul_eq_zero.mp hz).resolve_left hne]
      exact zero_mem _
    · refine AddSubgroup.subset_closure
        ⟨k, (n + k * ∑ i, (e (s i) : ℤ)).toNat, a, ?_, Int.toNat_of_nonneg hi, ?_⟩
      · rw [← mem_natPieceInt_natCast, Int.toNat_of_nonneg hi]
        exact ha
      · rw [map_pow, mul_comm]
        exact hz

variable [GradedRing 𝒜]

/-- The piece of a tuple (repetitions allowed) is the piece of its set of indices. -/
theorem cechPiece_eq_ambPiece (hx : ∀ j, x j ∈ 𝒜 (e j)) (hx0 : ∀ j, x j ≠ 0) (n : ℤ) {q : ℕ}
    (s : Fin q → J) :
    cechPiece 𝒜 x e n s =
      ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜) (fun j => (e j : ℤ)) n
        (Finset.univ.image s) := by
  rw [cechPiece_eq_ambQ 𝒜 x e n s (Finset.prod_ne_zero_iff.mpr fun i _ => hx0 _),
    ambPiece_eq_ambQ]
  have hmem : ∀ i, s i ∈ Finset.univ.image s := fun i =>
    Finset.mem_image_of_mem s (Finset.mem_univ i)
  apply le_antisymm
  · have hc : (∏ i : Fin q, ∏ j ∈ (Finset.univ.image s).erase (s i), x j) ∈
        𝒜 (∑ i : Fin q, ∑ j ∈ (Finset.univ.image s).erase (s i), e j) :=
      SetLike.prod_mem_graded 𝒜 _ _ fun i _ => SetLike.prod_mem_graded 𝒜 e x fun j _ => hx j
    have hprod : (∏ i : Fin q, ∏ j ∈ (Finset.univ.image s).erase (s i), x j) * ∏ i, x (s i) =
        (∏ j ∈ Finset.univ.image s, x j) ^ q := by
      rw [← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun i _ => Finset.prod_erase_mul _ x (hmem i),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum : ((∑ i : Fin q, ∑ j ∈ (Finset.univ.image s).erase (s i), e j : ℕ) : ℤ) +
        ∑ i, (e (s i) : ℤ) = q * ∑ j ∈ Finset.univ.image s, (e j : ℤ) := by
      have h : (∑ i : Fin q, ∑ j ∈ (Finset.univ.image s).erase (s i), e j) + ∑ i, e (s i) =
          q * ∑ j ∈ Finset.univ.image s, e j := by
        rw [← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun i _ => Finset.sum_erase_add _ e (hmem i),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast h
    have h1 := ambQ_le_mul (algebraMap R (FractionRing R)) n (∏ i, x (s i))
      (∑ i, (e (s i) : ℤ)) _ _ (fun k i a ha => natPieceInt_mul 𝒜 hc k i a ha)
    rw [hprod, hsum] at h1
    exact h1.trans (ambQ_pow_le _ _ n _ _ q)
  · have hμ : ∀ j ∈ Finset.univ.image s,
        ∃ r, (Finset.univ.filter fun i => s i = j).card = r + 1 := fun j hj => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
      exact Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hc : (∏ j ∈ Finset.univ.image s,
        x j ^ ((Finset.univ.filter fun i => s i = j).card - 1)) ∈
        𝒜 (∑ j ∈ Finset.univ.image s,
          ((Finset.univ.filter fun i => s i = j).card - 1) • e j) :=
      SetLike.prod_mem_graded 𝒜 _ _ fun j _ => SetLike.pow_mem_graded _ (hx j)
    have hprod : (∏ j ∈ Finset.univ.image s,
        x j ^ ((Finset.univ.filter fun i => s i = j).card - 1)) *
        ∏ j ∈ Finset.univ.image s, x j = ∏ i, x (s i) := by
      rw [Finset.prod_comp x s, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨r, hr⟩ := hμ j hj
      rw [hr, Nat.add_sub_cancel, pow_succ]
    have hsum : ((∑ j ∈ Finset.univ.image s,
        ((Finset.univ.filter fun i => s i = j).card - 1) • e j : ℕ) : ℤ) +
        ∑ j ∈ Finset.univ.image s, (e j : ℤ) = ∑ i, (e (s i) : ℤ) := by
      have h : (∑ j ∈ Finset.univ.image s,
          ((Finset.univ.filter fun i => s i = j).card - 1) • e j) +
          ∑ j ∈ Finset.univ.image s, e j = ∑ i, e (s i) := by
        rw [Finset.sum_comp e s, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨r, hr⟩ := hμ j hj
        rw [hr, Nat.add_sub_cancel, succ_nsmul]
      exact_mod_cast h
    have h1 := ambQ_le_mul (algebraMap R (FractionRing R)) n (∏ j ∈ Finset.univ.image s, x j)
      (∑ j ∈ Finset.univ.image s, (e j : ℤ)) _ _
      (fun k i a ha => natPieceInt_mul 𝒜 hc k i a ha)
    rw [hprod, hsum] at h1
    exact h1

end Graded

/-! ### The bridge -/

theorem localCohPieceIffLocCech : Spec.LocalCohPieceIffLocCech.{u, v} := by
  intro R _ _ τ _ _ 𝒜 _ J _ _ x e hx hx0 p n
  cases nonempty_fintype J
  classical
  have hι : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have hmul : ∀ (ρ : Finset J) (k : ℕ) (i : ℤ) (a : R), a ∈ natPieceInt 𝒜 i →
      (∏ j ∈ ρ, x j) ^ k * a ∈ natPieceInt 𝒜 (k * (∑ j ∈ ρ, (e j : ℤ)) + i) := by
    intro ρ k i a ha
    have h := natPieceInt_mul 𝒜 (SetLike.prod_mem_graded (F := ρ) 𝒜 e x fun j _ => hx j) k i a ha
    rwa [Nat.cast_sum] at h
  have hP : ∀ σ υ : Finset J, σ ⊆ υ →
      ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜) (fun j => (e j : ℤ)) n σ ≤
        ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜) (fun j => (e j : ℤ)) n υ :=
    fun σ υ h => ambPiece_mono _ x _ n hmul h
  have h1 : LocalCohPieceVanishes 𝒜 x e (p + 1) n ↔
      TupleCechExactAt (incRes (ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜)
        (fun j => (e j : ℤ)) n)) p := by
    rw [tupleCech_incRes_iff _ hP]
    unfold LocalCohPieceVanishes
    simp only [cechPiece_eq_ambPiece 𝒜 x e hx hx0]
  have h2 := QHKernels.ProjCoh.cechTupleIffAlternating J _
    (incRes (ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜)
      (fun j => (e j : ℤ)) n)) (incRes_self _) (fun σ υ ρ h h' => incRes_comp _ hP h h') p
  have h3 := setCech_incRes_iff (ambPiece (algebraMap R (FractionRing R)) x (natPieceInt 𝒜)
    (fun j => (e j : ℤ)) n) hP (p + 2)
  have h4 := locCechExactAt_iff_amb x (algebraMap R (FractionRing R)) hι (natPieceInt 𝒜)
    (fun j => (e j : ℤ)) n (p + 2)
  rw [Finset.filter_true_of_mem fun j _ => hx0 j] at h4
  exact h1.trans (h2.trans (h3.trans h4.symm))

end QHKernels.RationalO

end
