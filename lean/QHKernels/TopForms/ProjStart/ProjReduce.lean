module

/-
TopForms/ProjStart/ProjReduce.lean — REDUCTION of `Spec.RayProjOmegaCechIff` (Proposition 5.1 of
docs/notes-ja/rationality-route-c-2026-12-10.md, Čech form; Spec/RationalOmega2.lean) to
`Spec.RayProjOmegaPieceIso` of Spec/RationalOmega3Proj.lean (the isomorphism
`Ω^D_{X′} ≅ ((Ω^d_A)^~)_0` on the cover, in elementary form).  This is NOT a proof of
`Spec.RayProjOmegaCechIff`.

Steps: the unordered Čech complex of the presheaf is the unordered complex of the system
`σ ↦ P(D₊(F_σ))` (`ProjCoh.sheafCech_iff_tupleCech`); unordered ⇔ alternating
(`ProjCoh.cechTupleIffAlternating`); the alternating complex of a system is transported to the
complex of the pieces of `LocCechObj` by maps that are given only for the non-empty `σ`
(`setCech_iff_locCech_of_nonempty`, positions `p ≥ 2`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.Foundations.ProjCoh.SheafSide
public import QHKernels.Foundations.ProjCoh.CechCompare
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec QHKernels.CechRees QHKernels.SchemeCoh AlgebraicGeometry CategoryTheory
  Opposite

universe u v w

section Generic

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M]
  (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
  {F : Finset J → Type w} [∀ σ, AddCommGroup (F σ)] (res : ∀ σ τ : Finset J, F σ →+ F τ)
  (e : ∀ σ, F σ →+ LocCechObj x M σ)

/-- `locCechD_map` of Foundations/ProjCoh/AlgSide.lean for cochains that vanish at `∅`, with the
compatibility only for the non-empty `σ`. -/
theorem locCechD_map_of_nonempty
    (hc : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ →
      ∀ y, e τ (res σ τ y) = locCechRes x M σ τ (e σ y))
    (c : ∀ σ, F σ) (h0 : c ∅ = 0) (τ : Finset J) :
    locCechD x M (fun σ => e σ (c σ)) τ = e τ (setCechD res c τ) := by
  rw [locCechD_apply]
  unfold setCechD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rcases (τ.erase i).eq_empty_or_nonempty with h | h
  · rw [h, h0]
    simp only [map_zero, zsmul_zero]
  · rw [hc _ _ h (Finset.erase_subset _ _)]
    rfl

/-- `setCech_iff_locCech` of Foundations/ProjCoh/AlgSide.lean at the positions `p ≥ 2`, where the maps
`e σ` are injective with image `G σ` and compatible with the restrictions only for the
non-empty `σ`. -/
theorem setCech_iff_locCech_of_nonempty
    (hinj : ∀ σ : Finset J, σ.Nonempty → Function.Injective (e σ))
    (hrange : ∀ σ : Finset J, σ.Nonempty → ∀ z, z ∈ G σ ↔ ∃ y, e σ y = z)
    (hc : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ →
      ∀ y, e τ (res σ τ y) = locCechRes x M σ τ (e σ y))
    (p : ℕ) (hp : 2 ≤ p) : SetCechExactAt res p ↔ LocCechExactAt x M G p := by
  classical
  constructor
  · intro h c hG hsupp hcoc
    have hex : ∀ σ : Finset J, ∃ y, e σ y = c σ ∧ (σ = ∅ → y = 0) := by
      intro σ
      rcases σ.eq_empty_or_nonempty with h0 | h0
      · refine ⟨0, ?_, fun _ => rfl⟩
        rw [map_zero, hsupp σ (by rw [h0, Finset.card_empty]; omega)]
      · obtain ⟨y, hy⟩ := (hrange σ h0 (c σ)).mp (hG σ)
        exact ⟨y, hy, fun h1 => absurd h0 (by rw [h1]; exact Finset.not_nonempty_empty)⟩
    choose c' hc' hc0 using hex
    have hcc : (fun σ => e σ (c' σ)) = c := funext hc'
    have hinj0 : ∀ σ : Finset J, c σ = 0 → c' σ = 0 := by
      intro σ hσ
      rcases σ.eq_empty_or_nonempty with h0 | h0
      · exact hc0 σ h0
      · exact hinj σ h0 (by rw [hc', hσ, map_zero])
    obtain ⟨b', hb', hbc⟩ := h c' (fun σ hσ => hinj0 σ (hsupp σ hσ)) (by
      funext τ
      rcases τ.eq_empty_or_nonempty with h0 | h0
      · subst h0
        unfold setCechD
        rw [Finset.sum_empty]
        rfl
      · apply hinj τ h0
        rw [← locCechD_map_of_nonempty x M res e hc c' (hc0 ∅ rfl), hcc, hcoc]
        exact (map_zero _).symm)
    have hb0 : b' ∅ = 0 := hb' ∅ (by rw [Finset.card_empty]; omega)
    refine ⟨fun σ => e σ (b' σ), fun σ => ?_,
      fun σ hσ => by change e σ (b' σ) = 0; rw [hb' σ hσ, map_zero], ?_⟩
    · rcases σ.eq_empty_or_nonempty with h0 | h0
      · subst h0
        change e ∅ (b' ∅) ∈ G ∅
        rw [hb0, map_zero]
        exact zero_mem _
      · exact (hrange σ h0 _).mpr ⟨_, rfl⟩
    · funext τ
      rw [locCechD_map_of_nonempty x M res e hc b' hb0, hbc, hc']
  · intro h c' hsupp hcoc
    have hc0 : c' ∅ = 0 := hsupp ∅ (by rw [Finset.card_empty]; omega)
    obtain ⟨b, hbG, hb, hbc⟩ := h (fun σ => e σ (c' σ)) (fun σ => by
        rcases σ.eq_empty_or_nonempty with h0 | h0
        · subst h0
          rw [hc0, map_zero]
          exact zero_mem _
        · exact (hrange σ h0 _).mpr ⟨_, rfl⟩)
      (fun σ hσ => by rw [hsupp σ hσ, map_zero]) (by
        funext τ
        rw [locCechD_map_of_nonempty x M res e hc c' hc0, hcoc]
        exact map_zero _)
    have hex : ∀ σ : Finset J, ∃ y, e σ y = b σ ∧ (σ = ∅ → y = 0) := by
      intro σ
      rcases σ.eq_empty_or_nonempty with h0 | h0
      · refine ⟨0, ?_, fun _ => rfl⟩
        rw [map_zero, hb σ (by rw [h0, Finset.card_empty]; omega)]
      · obtain ⟨y, hy⟩ := (hrange σ h0 (b σ)).mp (hbG σ)
        exact ⟨y, hy, fun h1 => absurd h0 (by rw [h1]; exact Finset.not_nonempty_empty)⟩
    choose b' hb' hb0 using hex
    have hbb : (fun σ => e σ (b' σ)) = b := funext hb'
    refine ⟨b', fun σ hσ => ?_, ?_⟩
    · rcases σ.eq_empty_or_nonempty with h0 | h0
      · exact hb0 σ h0
      · exact hinj σ h0 (by rw [hb', hb σ hσ, map_zero])
    · funext τ
      rcases τ.eq_empty_or_nonempty with h0 | h0
      · subst h0
        unfold setCechD
        rw [Finset.sum_empty, hc0]
      · apply hinj τ h0
        rw [← locCechD_map_of_nonempty x M res e hc b' (hb0 ∅ rfl), hbb, hbc]

end Generic

/-- The unordered Čech complex of a presheaf `P` on a family `U` against the complex of the
pieces `G σ ⊆ M[1/x_σ]`: maps `e σ : P(W σ) → M[1/x_σ]` (`W σ = ⋂_{i ∈ σ} U i`) that are, for the
non-empty `σ`, injective with image `G σ` and compatible with the restrictions, give
"exact in degree `n + 1`" ⇔ "exact at the position `n + 2`". -/
theorem sheafCech_iff_locCech {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {J : Type} [LinearOrder J] (U : J → TopologicalSpace.Opens X)
    (W : Finset J → TopologicalSpace.Opens X)
    (hW : ∀ {p : ℕ} (s : Fin p → J), cechOpen U s = W (Finset.univ.image s))
    (hmono : ∀ σ τ : Finset J, σ ⊆ τ → W τ ≤ W σ)
    {R : Type v} [CommRing R] (x : J → R) (M : Type w) [AddCommGroup M] [Module R M]
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (e : ∀ σ : Finset J, P.obj (op (W σ)) →+ LocCechObj x M σ)
    (hinj : ∀ σ : Finset J, σ.Nonempty → Function.Injective (e σ))
    (hrange : ∀ σ : Finset J, σ.Nonempty → ∀ z, z ∈ G σ ↔ ∃ y, e σ y = z)
    (hc : ∀ σ τ : Finset J, σ.Nonempty → σ ⊆ τ → ∀ (h : W τ ≤ W σ) (y : P.obj (op (W σ))),
      e τ (rs P h y) = locCechRes x M σ τ (e σ y)) (n : ℕ) :
    SheafCechExactAt P U n ↔ LocCechExactAt x M G (n + 2) := by
  have h2 := ProjCoh.sheafCech_iff_tupleCech P U W hW n
  have h3 := ProjCoh.cechTupleIffAlternating J (fun σ => P.obj (op (W σ))) (ProjCoh.resP P W)
    (ProjCoh.resP_self P W)
    (fun σ υ ρ hσυ hυρ => ProjCoh.resP_comp P W (hmono _ _ hσυ) (hmono _ _ hυρ)) n
  have h4 := setCech_iff_locCech_of_nonempty x M G (ProjCoh.resP P W) e hinj hrange
    (fun σ τ hσ hστ y => by
      rw [ProjCoh.resP_of_le P W (hmono _ _ hστ)]
      exact hc σ τ hσ hστ (hmono _ _ hστ) y) (n + 2) (by omega)
  exact h2.trans (h3.trans h4)

/-- `Spec.RayProjOmegaCechIff` (Proposition 5.1, Čech form), assuming
`Spec.RayProjOmegaPieceIso`. -/
theorem rayProjOmegaCechIff_assuming_pieceIso (hpiece : RayProjOmegaPieceIso.{u}) :
    RayProjOmegaCechIff.{u} := by
  intro k _ R _ _ Ρ t ht hfree hfreeι hfin S _ _ ℬ _ φ ψ hφ hψ J _ _ F m hF hm _ D d hd htor n
  obtain ⟨e, hinj, hrange, hc⟩ := hpiece k R Ρ t ht hfree hfreeι hfin S ℬ φ ψ hφ hψ J F m hF hm
    D d hd htor
  exact sheafCech_iff_locCech _ (fun j => Proj.basicOpen ℬ (F j))
    (fun σ => Proj.basicOpen ℬ (∏ i ∈ σ, F i)) (fun s => ProjCoh.cechOpen_basicOpen ℬ F s)
    (fun σ τ hστ => ProjCoh.basicOpen_prod_mono ℬ F hστ) (fun j => φ (F j)) _ _ e hinj hrange
    (fun σ τ hσ hστ h y => hc σ τ hσ hστ h y) n

end QHKernels.RationalOmega3

end
