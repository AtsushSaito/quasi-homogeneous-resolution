module

/-
StructureSheaf/HypCech.lean — the hypersurface statement (S-Hyp-rat) at the ring level:
`hypersurfaceLocCechIff : Spec.HypersurfaceLocCechIff`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`R = k[x_1..x_N]/(f)`, `N ≥ 3`.  Positions of the augmented complex of the localisations:
* `2 ≤ p ≤ N - 2`: `GradedCM` of `hypersurfaceCMAndAInvariant` and the bridge
  `localCohPieceIffLocCech` (`LocalCohPieceVanishes … (p - 1) n` is the position `p`);
* `p = N - 1`: `AInvariantNeg … (N - 1)` is `LocalCohPieceVanishes … (N - 2) n` for `n ≥ 0`,
  the position `N - 1`, and it holds iff `d < Σ w`;
* `p = N`: `hypAmbCechExactTop` and `locCechExactAt_iff_amb`;
* `p > N`: `locCechExactAt_of_card_lt`.
-/
public import QHKernels.StructureSheaf.Bridge
public import QHKernels.StructureSheaf.HypTop
public import QHKernels.Foundations.GradedCech.Hypersurface

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.CechRees

universe u

theorem hypersurfaceLocCechIff : Spec.HypersurfaceLocCechIff.{u} := by
  intro k _ N w d f hf hf0 hd hN hw _ 𝒜 _ hx hx0
  classical
  obtain ⟨hCM, hA⟩ := QHKernels.GradedCech.hypersurfaceCMAndAInvariant k N w d f hf hf0 hd
    (by omega) 𝒜 hx hx0
  have hB := fun (q : ℕ) (n : ℤ) =>
    localCohPieceIffLocCech (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) _ 𝒜 (Fin N)
      (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w hx hx0 q n
  rw [← hA]
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 := h m (N - 1) (by omega)
    have e1 : N - 1 - 1 = (N - 3) + 1 := by omega
    have e2 : N - 1 = (N - 3) + 2 := by omega
    rw [e1]
    rw [e2] at h1
    exact (hB (N - 3) m).mpr h1
  · intro h n p hp
    rcases lt_trichotomy p N with hlt | rfl | hgt
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      refine (hB q n).mp ?_
      by_cases hq : q + 3 < N
      · exact hCM (q + 1) (by omega) n
      · have h1 := h (n : ℤ) (Int.natCast_nonneg n)
        have e1 : N - 1 - 1 = q + 1 := by omega
        rwa [e1] at h1
    · have h4 := locCechExactAt_iff_amb
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
        (algebraMap (MvPolynomial (Fin p) k ⧸ Ideal.span {f})
          (FractionRing (MvPolynomial (Fin p) k ⧸ Ideal.span {f})))
        (IsFractionRing.injective _ _) (natPieceInt 𝒜) (fun i => (w i : ℤ)) (n : ℤ) p
      rw [Finset.filter_true_of_mem fun j _ => hx0 j] at h4
      exact h4.mpr (hypAmbCechExactTop k p w d f hf hf0 hw 𝒜 hx hx0 n)
    · exact locCechExactAt_of_card_lt _ _ _ p (by rw [Fintype.card_fin]; exact hgt)

end QHKernels.RationalO

end
