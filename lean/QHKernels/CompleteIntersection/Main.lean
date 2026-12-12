module

/-
CompleteIntersection/Main.lean — (a) `Spec.CompleteIntersectionLocalCohomology` and
(b) `Spec.CompleteIntersectionLocCechIff`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

(a) is `fourProps_ci` for `j = c`, transported: `P/ciI f c ≅ P/I` (`ciI_full`), restriction of
scalars from `P` to `P/I` (`locCechExactAt_restrict_iff`), and the identification of the pieces
with `natPieceInt 𝒜` (`qPiece_eq_natPieceInt`).  (b) follows from (a) for `N - c ≥ 2`.
-/
public import QHKernels.CompleteIntersection.Poly

@[expose] public section

namespace QHKernels.CompleteIntersection

open QHKernels.Spec MvPolynomial

universe u

variable {k : Type u} [Field k] {N c : ℕ}

theorem ci_transport (w : Fin N → ℕ) (f : Fin c → MvPolynomial (Fin N) k)
    (I : Ideal (MvPolynomial (Fin N) k)) (hI : I = Ideal.span (Set.range f))
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (X i) ∈ 𝒜 (w i)) (n : ℤ) (p : ℕ) :
    LocCechExactAt (fun i => (X i : MvPolynomial (Fin N) k)) (MvPolynomial (Fin N) k ⧸ ciI f c)
        (locCechPiece (fun i => (X i : MvPolynomial (Fin N) k))
          (MvPolynomial (Fin N) k ⧸ ciI f c) (qPiece w (ciI f c)) (wz w) n) p ↔
      LocCechExactAt (fun i => Ideal.Quotient.mk I (X i)) (MvPolynomial (Fin N) k ⧸ I)
        (locCechPiece (fun i => Ideal.Quotient.mk I (X i)) (MvPolynomial (Fin N) k ⧸ I)
          (natPieceInt 𝒜) (wz w) n) p := by
  have h1 := QHKernels.RationalOmega2.locCechExactOfLinearEquiv _ _
    (fun i => (X i : MvPolynomial (Fin N) k)) _ _
    (Submodule.quotEquivOfEq _ _ (ciI_full f I hI)) (qPiece w (ciI f c)) (qPiece w I) (wz w)
    (fun _ y hy => by obtain ⟨q, hq, rfl⟩ := AddSubgroup.mem_map.mp hy; exact ⟨q, hq, rfl⟩)
    (fun _ z hz => by obtain ⟨q, hq, rfl⟩ := AddSubgroup.mem_map.mp hz; exact ⟨q, hq, rfl⟩) n p
  have h2 := locCechExactAt_restrict_iff (A := MvPolynomial (Fin N) k)
    (B := MvPolynomial (Fin N) k ⧸ I) (M := MvPolynomial (Fin N) k ⧸ I)
    (fun i => (X i : MvPolynomial (Fin N) k)) (qPiece w I) (wz w) n p
  rw [h1, h2, funext (qPiece_eq_natPieceInt w I 𝒜 hx)]
  exact Iff.rfl

theorem aInv_full (w : Fin N → ℕ) (d : Fin c → ℕ) :
    aInv w d c = (∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ) := by
  simp only [aInv]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < c then (d ⟨l, h⟩ : ℤ) else 0) c]
  simp

/-- (a) for complete intersections. -/
theorem completeIntersectionLocalCohomology : CompleteIntersectionLocalCohomology.{u} := by
  intro k _ N c w d f hf hd hreg hcN I hI 𝒜 _ hx
  have H := fourProps_ci w f d hf hd hreg hcN c le_rfl
  rw [aInv_full] at H
  exact fourProps_congr _ _ _ _ _ _ (ci_transport w f I hI 𝒜 hx) H

/-- (b) for complete intersections. -/
theorem completeIntersectionLocCechIff : CompleteIntersectionLocCechIff.{u} := by
  intro k _ N c w d f hf hd hreg hcN I hI 𝒜 _ hx
  obtain ⟨h1, h2, h3, h4⟩ :=
    completeIntersectionLocalCohomology k N c w d f hf hd hreg (by omega) I hI 𝒜 hx
  constructor
  · intro h
    by_contra hcon
    apply h3
    have hle : (0 : ℤ) ≤ (∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ) := by
      have h5 : ∑ i, w i ≤ ∑ j, d j := not_lt.mp hcon
      have h6 : ((∑ i, w i : ℕ) : ℤ) ≤ ((∑ j, d j : ℕ) : ℤ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hle
    rw [hm]
    exact h m (N - c) (by omega)
  · intro hlt n p _
    have hlt' : (∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ) < 0 := by
      have h5 : ((∑ j, d j : ℕ) : ℤ) < ((∑ i, w i : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at h5
      linarith
    rcases lt_trichotomy p (N - c) with h | h | h
    · exact h1 p h n
    · subst h
      exact h2 n (by omega)
    · exact h4 p h n (by omega)

end QHKernels.CompleteIntersection

end
