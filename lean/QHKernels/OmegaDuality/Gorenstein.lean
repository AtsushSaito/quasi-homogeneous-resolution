module

/-
OmegaDuality/Gorenstein.lean — `Spec.GorensteinTypeRationalBoth` and
`Spec.CMGorensteinTypeRational` (Spec/OmegaDuality.lean): `generalRationalBoth` with the ω side
moved to the Čech complex of `R` by `omegaCechDuality`, and the Cohen–Macaulay case.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.Bridge
public import QHKernels.GeneralOmega.Headline

@[expose] public section

namespace QHKernels.OmegaDuality

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u

theorem gorensteinTypeRationalBoth : GorensteinTypeRationalBoth.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ D htor a ρ hρ
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := GeneralOmega.generalRationalBoth k R 𝒜 hQ D htor
  refine ⟨X', π, h1, h2, h3, h4, fun J _ _ f deg hf hpos hrad i =>
    ⟨(h J f deg hf hpos hrad i).1, (h J f deg hf hpos hrad i).2.trans ?_⟩⟩
  have dual := fun n : ℤ => omegaCechDuality k R 𝒜 D a ρ J f deg hf hρ.1
    (fun j y => hρ.2.1 (deg j) (f j) (hpos j) (hf j) y)
    (fun j r => hρ.2.2 (deg j) (f j) (hpos j) (hf j) r) n (i + 2) (by omega)
  constructor
  · intro hΩ n hn
    have h5 := (dual (n - a)).mp (hΩ (n - a) (by omega))
    rwa [sub_add_cancel] at h5
  · intro hR n hn
    exact (dual n).mpr (hR (n + a) (by omega))

theorem cmGorensteinTypeRational : CMGorensteinTypeRational.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ D htor a ρ hρ J _ _ f deg hf hpos hrad hD hlow htop hnot hhigh
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := gorensteinTypeRationalBoth k R 𝒜 hQ D htor a ρ hρ
  have key := fun i => h J f deg hf hpos hrad i
  have hex : ∀ (p : ℕ), 2 ≤ p → ∀ n : ℤ, a < n → LocCechExactAt f R
      (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) n) p := by
    intro p hp n hn
    rcases lt_trichotomy p D with hlt | rfl | hgt
    · exact hlow p hp hlt n
    · exact htop n hn
    · exact hhigh p hgt n hn.le
  refine ⟨X', π, h1, h2, h3, h4, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (key j).2.mpr fun n hn => hex (j + 2) (by omega) n hn
  · constructor
    · intro hv
      by_contra ha
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
      have h5 := (key (D - 2)).1.mp (hv (D - 2 + 1) (Nat.succ_pos _)) b
      rw [show D - 2 + 2 = D by omega] at h5
      exact hnot h5
    · intro ha i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (key j).1.mpr fun n => hex (j + 2) (by omega) n (by omega)

end QHKernels.OmegaDuality

end
