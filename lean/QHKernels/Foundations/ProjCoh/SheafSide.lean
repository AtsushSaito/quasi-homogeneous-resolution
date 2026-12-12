module

/-
Foundations/ProjCoh/SheafSide.lean — proofs for package P1 of lean/PLAN-rationality.md §7, sheaf side:
`H^{n+1}(Proj S, O) = 0` iff the alternating Čech complex of the rings `(S_{f_σ})_0` is exact at
the position `n + 2` (`Spec.ProjCohVanishingIffAway`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Chain of equivalences, for the cover `D_+(f i)` of `Proj S`:
* `cechVanishingIffStructure` (Foundations/SchemeCoh/Cech.lean): `H^{n+1} = 0` iff the unordered Čech complex
  of `O` (sections over `⋂_k D_+(f (s k))`) is exact in degree `n + 1`;
* `sheafCech_iff_tupleCech`: the same complex written as `tupleCechD` of the system
  `σ ↦ Γ(D_+(∏_{i ∈ σ} f i), O)` (`⋂_k D_+(f (s k)) = D_+(∏_{i ∈ image s} f i)`);
* `Spec.CechTupleIffAlternating` (an explicit hypothesis of `projCohVanishingIffAway_of`; its
  proof is in Foundations/ProjCoh/CechCompare.lean): unordered iff alternating;
* `setCechExactAt_iff_of_equiv`: the alternating complexes of two systems that are isomorphic on
  the non-empty subsets are exact at the same positions `p ≥ 2`; applied to Mathlib's
  `Proj.basicOpenIsoAway : (S_g)_0 ≅ Γ(D_+(g), O)` and `Proj.awayMap_awayToSection`.
-/
public import QHKernels.Spec.ProjCoh
public import QHKernels.Foundations.SchemeCoh.Cech

@[expose] public section

namespace QHKernels.ProjCoh

open AlgebraicGeometry CategoryTheory HomogeneousLocalization QHKernels.Spec QHKernels.SchemeCoh
  TopologicalSpace Opposite

universe u v w

/-! ### Alternating complexes of isomorphic systems -/

section SetIso

variable {J : Type} [LinearOrder J] {F : Finset J → Type v} {F' : Finset J → Type w}
  [∀ σ, AddCommGroup (F σ)] [∀ σ, AddCommGroup (F' σ)]
  (res : ∀ σ τ : Finset J, F σ →+ F τ) (res' : ∀ σ τ : Finset J, F' σ →+ F' τ)

theorem setCechD_eq_zero_of_erase (c : ∀ σ : Finset J, F σ) (τ : Finset J)
    (h : ∀ i ∈ τ, c (τ.erase i) = 0) : setCechD res c τ = 0 := by
  unfold setCechD
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h i hi, map_zero, smul_zero]

theorem setCechD_map (e : ∀ σ, F σ →+ F' σ) (c : ∀ σ : Finset J, F σ) (τ : Finset J)
    (h : ∀ i ∈ τ, e τ (res (τ.erase i) τ (c (τ.erase i))) =
      res' (τ.erase i) τ (e (τ.erase i) (c (τ.erase i)))) :
    setCechD res' (fun σ => e σ (c σ)) τ = e τ (setCechD res c τ) := by
  unfold setCechD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_zsmul, h i hi]

theorem setCechExactAt_of_equiv (e : ∀ σ, F σ →+ F' σ) (e' : ∀ σ, F' σ →+ F σ)
    (h1 : ∀ σ : Finset J, σ.Nonempty → ∀ y, e σ (e' σ y) = y)
    (hc : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ x, e τ (res σ τ x) = res' σ τ (e σ x))
    (hc' : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ y, e' τ (res' σ τ y) = res σ τ (e' σ y))
    (p : ℕ) (hp : 2 ≤ p) (h : SetCechExactAt res p) : SetCechExactAt res' p := by
  intro c' hsupp hcoc
  have hne : ∀ τ : Finset J, 2 ≤ τ.card → ∀ i ∈ τ, (τ.erase i).Nonempty := fun τ hτ i hi => by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨b, hb, hbc⟩ := h (fun σ => e' σ (c' σ))
    (fun σ hσ => by rw [hsupp σ hσ, map_zero]) (by
      funext τ
      by_cases hτ : 2 ≤ τ.card
      · rw [setCechD_map res' res e' c' τ fun i hi =>
          hc' _ _ (hne τ hτ i hi) (Finset.erase_subset _ _) _, hcoc]
        exact map_zero _
      · refine setCechD_eq_zero_of_erase res _ τ fun i hi => ?_
        rw [hsupp _ (by rw [Finset.card_erase_of_mem hi]; omega), map_zero])
  refine ⟨fun σ => e σ (b σ), fun σ hσ => by change e σ (b σ) = 0; rw [hb σ hσ, map_zero], ?_⟩
  funext τ
  by_cases hτ : 2 ≤ τ.card
  · rw [setCechD_map res res' e b τ fun i hi =>
      hc _ _ (hne τ hτ i hi) (Finset.erase_subset _ _) _, hbc]
    exact h1 τ (Finset.card_pos.mp (by omega)) _
  · rw [hsupp τ (by omega)]
    refine setCechD_eq_zero_of_erase res' _ τ fun i hi => ?_
    rw [hb _ (by rw [Finset.card_erase_of_mem hi]; omega), map_zero]

/-- The alternating complexes of two systems that are isomorphic on the non-empty subsets are
exact at the same positions `p ≥ 2`. -/
theorem setCechExactAt_iff_of_equiv (e : ∀ σ, F σ →+ F' σ) (e' : ∀ σ, F' σ →+ F σ)
    (h1 : ∀ σ : Finset J, σ.Nonempty → ∀ y, e σ (e' σ y) = y)
    (h2 : ∀ σ : Finset J, σ.Nonempty → ∀ x, e' σ (e σ x) = x)
    (hc : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ x, e τ (res σ τ x) = res' σ τ (e σ x))
    (p : ℕ) (hp : 2 ≤ p) : SetCechExactAt res p ↔ SetCechExactAt res' p := by
  have hc' : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ y,
      e' τ (res' σ τ y) = res σ τ (e' σ y) := fun σ τ hσ hστ y => by
    rw [← h1 σ hσ y, ← hc σ τ hσ hστ, h2 τ (hσ.mono hστ), h1 σ hσ]
  exact ⟨setCechExactAt_of_equiv res res' e e' h1 hc hc' p hp,
    setCechExactAt_of_equiv res' res e' e h2 hc' hc p hp⟩

end SetIso

/-! ### The unordered Čech complex of a presheaf as a `tupleCechD` -/

section Tuple

variable {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {J : Type} [LinearOrder J]
  (U : J → Opens X) (W : Finset J → Opens X)

/-- The system `σ ↦ P(W σ)` with the restriction maps (and `0` where `W τ ≰ W σ`). -/
noncomputable def resP (σ τ : Finset J) : P.obj (op (W σ)) →+ P.obj (op (W τ)) :=
  open Classical in if h : W τ ≤ W σ then rs P h else 0

omit [LinearOrder J] in
theorem resP_of_le {σ τ : Finset J} (h : W τ ≤ W σ) : resP P W σ τ = rs P h := dite_eq_left h

omit [LinearOrder J] in
theorem resP_self (σ : Finset J) : resP P W σ σ = AddMonoidHom.id _ := by
  rw [resP_of_le P W le_rfl]
  ext a
  exact rs_self P a

omit [LinearOrder J] in
theorem resP_comp {σ τ υ : Finset J} (h1 : W τ ≤ W σ) (h2 : W υ ≤ W τ) :
    (resP P W τ υ).comp (resP P W σ τ) = resP P W σ υ := by
  rw [resP_of_le P W h1, resP_of_le P W h2, resP_of_le P W (h2.trans h1)]
  ext a
  exact rs_rs P h2 h1 a

variable (hW : ∀ {p : ℕ} (s : Fin p → J), cechOpen U s = W (Finset.univ.image s))
include hW

theorem image_face_le {p : ℕ} (t : Fin (p + 1) → J) (j : Fin (p + 1)) :
    W (Finset.univ.image t) ≤ W (Finset.univ.image (t ∘ j.succAbove)) := by
  rw [← hW, ← hW]
  exact face_le U t j

theorem tupleCechD_rs {p : ℕ} (c : ∀ s : Fin (p + 1) → J, P.obj (op (cechOpen U s)))
    (t : Fin (p + 2) → J) :
    tupleCechD (resP P W) (fun s => rs P (hW s).ge (c s)) t =
      rs P (hW t).ge (sheafCechD P U c t) := by
  rw [sheafCechD_apply, map_sum]
  unfold tupleCechD
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, resP_of_le P W (image_face_le U W hW t j)]
  change _ • rs P _ (rs P _ (c (t ∘ j.succAbove))) = _ • rs P _ (rs P _ (c (t ∘ j.succAbove)))
  rw [rs_rs, rs_rs]

theorem sheafCechD_rs {p : ℕ}
    (c : ∀ s : Fin (p + 1) → J, P.obj (op (W (Finset.univ.image s))))
    (t : Fin (p + 2) → J) :
    sheafCechD P U (fun s => rs P (hW s).le (c s)) t =
      rs P (hW t).le (tupleCechD (resP P W) c t) := by
  rw [sheafCechD_apply]
  unfold tupleCechD
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, resP_of_le P W (image_face_le U W hW t j)]
  change _ • rs P _ (rs P _ (c (t ∘ j.succAbove))) = _ • rs P _ (rs P _ (c (t ∘ j.succAbove)))
  rw [rs_rs, rs_rs]

/-- The unordered Čech complex of `P` on the family `U` is the unordered complex of the system
`σ ↦ P(W σ)`, when `⋂_k U (s k) = W (image of s)` for all tuples `s`. -/
theorem sheafCech_iff_tupleCech (n : ℕ) :
    SheafCechExactAt P U n ↔ TupleCechExactAt (resP P W) n := by
  constructor
  · intro h c hc
    obtain ⟨b, hb⟩ := h (fun s => rs P (hW s).le (c s)) (by
      funext t
      rw [sheafCechD_rs P U W hW, hc]
      exact map_zero _)
    refine ⟨fun s => rs P (hW s).ge (b s), ?_⟩
    funext t
    rw [tupleCechD_rs P U W hW, hb, rs_rs]
    exact rs_self P _
  · intro h c hc
    obtain ⟨b, hb⟩ := h (fun s => rs P (hW s).ge (c s)) (by
      funext t
      rw [tupleCechD_rs P U W hW, hc]
      exact map_zero _)
    refine ⟨fun s => rs P (hW s).le (b s), ?_⟩
    funext t
    rw [sheafCechD_rs P U W hW, hb, rs_rs]
    exact rs_self P _

end Tuple

/-! ### The structure sheaf of a `Proj` -/

theorem rs_structureModule (X : Scheme.{u}) {V W : X.Opens} (h : V ≤ W) (a : Γ(X, W)) :
    rs (structureModule X).presheaf h a = (X.presheaf.map (homOfLE h).op).hom a := by
  unfold rs structureModule Scheme.Modules.presheaf
  simp [PresheafOfModules.presheaf]
  rfl

section Proj

variable {S : Type u} [CommRing S] {τ : Type u} [SetLike τ S] [AddSubgroupClass τ S]
  (𝒜 : ℕ → τ) [GradedRing 𝒜] {J : Type} [LinearOrder J] (f : J → S)

omit [LinearOrder J] in
theorem mem_basicOpen_prod (σ : Finset J) (x : Proj 𝒜) :
    x ∈ Proj.basicOpen 𝒜 (∏ i ∈ σ, f i) ↔ ∀ i ∈ σ, x ∈ Proj.basicOpen 𝒜 (f i) := by
  have := x.isPrime
  simp only [Proj.mem_basicOpen]
  rw [← HomogeneousIdeal.mem_iff, Ideal.IsPrime.prod_mem_iff]
  simp [HomogeneousIdeal.mem_iff]

theorem cechOpen_basicOpen {p : ℕ} (s : Fin p → J) :
    cechOpen (fun j => Proj.basicOpen 𝒜 (f j)) s =
      Proj.basicOpen 𝒜 (∏ i ∈ Finset.univ.image s, f i) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_basicOpen_prod, ← SetLike.mem_coe, Opens.coe_iInf]
  simp

omit [LinearOrder J] in
theorem basicOpen_prod_mono {σ υ : Finset J} (h : σ ⊆ υ) :
    Proj.basicOpen 𝒜 (∏ i ∈ υ, f i) ≤ Proj.basicOpen 𝒜 (∏ i ∈ σ, f i) :=
  Proj.basicOpen_mono 𝒜 _ _ (Finset.prod_dvd_prod_of_subset _ _ _ h)

omit [LinearOrder J] in
theorem iSup_basicOpen_eq_top_of_radical
    (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical) :
    ⨆ j, Proj.basicOpen 𝒜 (f j) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra! H
  simp only [Proj.mem_basicOpen] at H
  have := x.isPrime
  refine x.not_irrelevant_le (hirr.trans ?_)
  rw [Ideal.IsPrime.radical_le_iff inferInstance, Ideal.span_le, Set.range_subset_iff]
  exact fun j => not_not.mp (H j)

end Proj

/-- `Spec.ProjCohVanishingIffAway`, given the comparison of the unordered and the alternating
complex. -/
theorem projCohVanishingIffAway_of (hcmp : Spec.CechTupleIffAlternating.{u}) :
    Spec.ProjCohVanishingIffAway.{u} := by
  intro S _ τ _ _ 𝒜 _ J _ _ f m hf hm hirr n
  let P := (structureModule (Proj 𝒜)).presheaf
  let U : J → (Proj 𝒜).Opens := fun j => Proj.basicOpen 𝒜 (f j)
  let W : Finset J → (Proj 𝒜).Opens := fun σ => Proj.basicOpen 𝒜 (∏ i ∈ σ, f i)
  have hW : ∀ {p : ℕ} (s : Fin p → J), cechOpen U s = W (Finset.univ.image s) :=
    fun s => cechOpen_basicOpen 𝒜 f s
  have hdeg : ∀ σ : Finset J, ∏ i ∈ σ, f i ∈ 𝒜 (∑ i ∈ σ, m i) := fun σ =>
    SetLike.prod_mem_graded 𝒜 m f fun i _ => hf i
  have hpos : ∀ σ : Finset J, σ.Nonempty → 0 < ∑ i ∈ σ, m i := fun σ hσ =>
    Finset.sum_pos (fun i _ => hm i) hσ
  have h1 := SchemeCoh.cechVanishingIffStructure (Proj 𝒜) J U
    (iSup_basicOpen_eq_top_of_radical 𝒜 f hirr) (fun p s => by
      change IsAffineOpen (cechOpen U s)
      rw [hW s]
      exact Proj.isAffineOpen_basicOpen 𝒜 _ (hdeg _)
        (hpos _ (Finset.univ_nonempty.image s))) n
  have h2 := sheafCech_iff_tupleCech P U W hW n
  have h3 := hcmp J (fun σ => P.obj (op (W σ))) (resP P W) (resP_self P W)
    (fun σ υ ρ hσυ hυρ => resP_comp P W (basicOpen_prod_mono 𝒜 f hσυ)
      (basicOpen_prod_mono 𝒜 f hυρ)) n
  let e : ∀ σ : Finset J, Away 𝒜 (∏ i ∈ σ, f i) →+ P.obj (op (W σ)) := fun σ =>
    (Proj.awayToSection 𝒜 (∏ i ∈ σ, f i)).hom.toAddMonoidHom
  let e' : ∀ σ : Finset J, P.obj (op (W σ)) →+ Away 𝒜 (∏ i ∈ σ, f i) := fun σ =>
    open Classical in if h : σ.Nonempty then
      (Proj.basicOpenIsoAway 𝒜 (∏ i ∈ σ, f i) (hdeg σ) (hpos σ h)).inv.hom.toAddMonoidHom
    else 0
  have h4 : SetCechExactAt (awayCechRes 𝒜 f m hf) (n + 2) ↔
      SetCechExactAt (resP P W) (n + 2) := by
    refine setCechExactAt_iff_of_equiv _ _ e e' (fun σ hσ y => ?_) (fun σ hσ x => ?_)
      (fun σ υ hσ hσυ x => ?_) (n + 2) (by omega)
    · change (Proj.awayToSection 𝒜 (∏ i ∈ σ, f i)).hom (e' σ y) = y
      rw [show e' σ = _ from dite_eq_left hσ]
      exact (Proj.basicOpenIsoAway 𝒜 (∏ i ∈ σ, f i) (hdeg σ) (hpos σ hσ)).inv_hom_id_apply y
    · change e' σ ((Proj.awayToSection 𝒜 (∏ i ∈ σ, f i)).hom x) = x
      rw [show e' σ = _ from dite_eq_left hσ]
      exact (Proj.basicOpenIsoAway 𝒜 (∏ i ∈ σ, f i) (hdeg σ) (hpos σ hσ)).hom_inv_id_apply x
    · rw [resP_of_le P W (basicOpen_prod_mono 𝒜 f hσυ), show awayCechRes 𝒜 f m hf σ υ = _ from
        dite_eq_left hσυ]
      have key := congrArg (fun φ => φ.hom x) (Proj.awayMap_awayToSection 𝒜
        (SetLike.prod_mem_graded 𝒜 m f fun i (_ : i ∈ υ \ σ) => hf i)
        ((Finset.prod_sdiff hσυ).symm.trans (mul_comm _ _)))
      exact key.trans (rs_structureModule (Proj 𝒜) _ _).symm
  exact h1.symm.trans (h2.trans (h3.trans h4.symm))

end QHKernels.ProjCoh

end
