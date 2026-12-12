module

/-
TopForms/ProjStart/Start.lean — `Spec.ReesStartOmegaCech` (Proposition 5.2 of
docs/notes-ja/rationality-route-c-2026-12-10.md, the start `B = R[s]`, for top differentials),
exactly as stated in Spec/RationalOmega2.lean.

The proof follows StructureSheaf/Start.lean with `coeffLoc a`, `monomialLoc a` replaced by the maps
induced by `π_a = coeffMap a` and `ι_a = monoMap a` (StartKaehler.lean, StartPiece.lean,
StartLoc.lean).  `π_a ∘ ι_a = id`, and `Σ_a ι_a π_a = id` holds only up to elements killed by
powers of the `f j`; these vanish in the localisations at `σ ≠ ∅`, which is where the
hypothesis `2 ≤ p` is used.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.StartPiece
public import QHKernels.TopForms.ProjStart.StartLoc

@[expose] public section

namespace QHKernels.RationalOmega3

open Polynomial TensorProduct

universe u

noncomputable section

open QHKernels.Spec QHKernels.CechRees in
/-- Proposition 5.2 (the start `B = R[s]`) for top differentials.  See
`Spec.ReesStartOmegaCech`. -/
theorem reesStartOmegaCech : Spec.ReesStartOmegaCech.{u} := by
  intro k _ R _ _ 𝒜 _ ℬ _ hℬ J _ _ f deg _ D htor
  refine ⟨kaehlerTopTorsion_poly f D htor, fun p hp => ?_⟩
  have hup : ∀ (a : ℕ) (c : ℤ), ∀ y ∈ kaehlerTopPieceInt k 𝒜 D ((a : ℤ) + 1 + c),
      monoMap k R D a y ∈ kaehlerTopPiece k ℬ (D + 1) ((0 + c) • (1 : ℤ)) := by
    intro a c y hy
    have e : (0 + c) • (1 : ℤ) = (a : ℤ) + 1 + c - a - 1 := by
      rw [smul_eq_mul]; ring
    rw [e]
    exact monoMap_mem k R D 𝒜 ℬ hℬ a _ y hy
  have hdown : ∀ (a : ℕ) (c : ℤ), ∀ y ∈ kaehlerTopPiece k ℬ (D + 1) ((0 + c) • (1 : ℤ)),
      coeffMap k R D a y ∈ kaehlerTopPieceInt k 𝒜 D ((a : ℤ) + 1 + c) := by
    intro a c y hy
    have e : (a : ℤ) + 1 + c = (0 + c) • (1 : ℤ) + a + 1 := by
      rw [smul_eq_mul]; ring
    rw [e]
    exact coeffMap_mem k R D 𝒜 ℬ hℬ a _ y hy
  constructor
  · intro hB n hn c hc hsupp hd
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = (a : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    obtain ⟨b', hb1, hb2, hb3⟩ := hB (fun σ => upLoc f _ _ (monoMap k R D a) σ (c σ))
      (fun σ => upLoc_mem f _ _ (monoMap k R D a) _ _ _ _ _ (hup a) σ _ (hc σ))
      (fun σ h => by rw [hsupp σ h, map_zero])
      (by funext υ; rw [← upLoc_d, hd, Pi.zero_apply, map_zero, Pi.zero_apply])
    refine ⟨fun σ => downLoc f _ _ (coeffMap k R D a) σ (b' σ),
      fun σ => downLoc_mem f _ _ (coeffMap k R D a) _ _ _ _ _ (hdown a) σ _ (hb1 σ),
      fun σ h => by change downLoc f _ _ (coeffMap k R D a) σ (b' σ) = 0; rw [hb2 σ h, map_zero],
      ?_⟩
    funext υ
    rw [← downLoc_d, hb3]
    exact downLoc_upLoc f _ _ _ _ (coeffMap_monoMap k R D a) υ (c υ)
  · intro hR c hc hsupp hd
    have hex : ∀ a : ℕ, ∃ b : LocCechCochain f (⋀[R]^D Ω[R⁄k]),
        (∀ σ, b σ ∈ locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
          (fun j => (deg j : ℤ)) ((a : ℤ) + 1) σ) ∧
        (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧
        locCechD f (⋀[R]^D Ω[R⁄k]) b = fun σ => downLoc f _ _ (coeffMap k R D a) σ (c σ) :=
      fun a => hR ((a : ℤ) + 1) (by omega) (fun σ => downLoc f _ _ (coeffMap k R D a) σ (c σ))
        (fun σ => downLoc_mem f _ _ (coeffMap k R D a) _ _ _ _ _ (hdown a) σ _ (hc σ))
        (fun σ h => by rw [hsupp σ h, map_zero])
        (by funext υ; rw [← downLoc_d, hd, Pi.zero_apply, map_zero, Pi.zero_apply])
    choose b hb1 hb2 hb3 using hex
    have hsum : ∀ σ : Finset J, ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
        ∑ a ∈ Finset.range M, upLoc f _ _ (monoMap k R D a) σ
          (downLoc f _ _ (coeffMap k R D a) σ (c σ)) = c σ := by
      intro σ
      by_cases hσ : σ.Nonempty
      · exact exists_sum_upLoc_downLoc f _ _ (monoMap k R D) (coeffMap k R D)
          (fun y => iotaMap k R D (piMap k R D y)) (sum_monoMap_coeffMap k R D)
          (fun y j => sub_iotaMap_piMap_torsion f D htor j y) σ hσ (c σ)
      · have h0 : c σ = 0 := hsupp σ (by
          rw [Finset.not_nonempty_iff_eq_empty.mp hσ, Finset.card_empty]
          omega)
        refine ⟨0, fun M _ => ?_⟩
        rw [h0]
        exact Finset.sum_eq_zero fun a _ => by rw [map_zero, map_zero]
    choose N hN using hsum
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    refine ⟨fun σ => ∑ a ∈ Finset.range M, upLoc f _ _ (monoMap k R D a) σ (b a σ),
      fun σ => sum_mem fun a _ => upLoc_mem f _ _ (monoMap k R D a) _ _ _ _ _ (hup a) σ _ (hb1 a σ),
      fun σ h => Finset.sum_eq_zero fun a _ => by rw [hb2 a σ h, map_zero], ?_⟩
    have e : (fun σ => ∑ a ∈ Finset.range M, upLoc f _ _ (monoMap k R D a) σ (b a σ)) =
        ∑ a ∈ Finset.range M, (fun σ => upLoc f _ _ (monoMap k R D a) σ (b a σ) :
          LocCechCochain (fun j => C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])) := by
      funext σ
      rw [Finset.sum_apply]
    funext υ
    rw [e, map_sum, Finset.sum_apply]
    have h2 : ∀ a ∈ Finset.range M,
        locCechD (fun j => C (f j)) (⋀[R[X]]^(D + 1) Ω[R[X]⁄k])
          (fun σ => upLoc f _ _ (monoMap k R D a) σ (b a σ)) υ =
          upLoc f _ _ (monoMap k R D a) υ (downLoc f _ _ (coeffMap k R D a) υ (c υ)) := by
      intro a _
      rw [← upLoc_d, hb3 a]
    rw [Finset.sum_congr rfl h2]
    exact hN υ M (hM ⟨υ, rfl⟩)


end

end QHKernels.RationalOmega3

end
