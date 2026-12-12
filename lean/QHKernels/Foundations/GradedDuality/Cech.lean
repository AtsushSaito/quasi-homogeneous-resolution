module

/-
Foundations/GradedDuality/Cech.lean — the last two differentials of the augmented Čech complex of the
polynomial ring in the Laurent model: `cechTopD ∘ cechPrevD = 0`, the image of `cechTopD` is
`topBoundary`, and exactness at `⊕_i P[x_l⁻¹ : l ≠ i]` (`H^{N-1}_m(P) = 0`, alternating form).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Foundations.GradedDuality.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QHKernels.GradedDuality

open QHKernels.Spec

universe u

variable {k : Type u} [CommRing k] {N : ℕ}

theorem coeff_zsmul (c : ℤ) (z : Laurent k N) (a : Fin N → ℤ) :
    (c • z).coeff a = (c : k) * z.coeff a := by
  rw [← Int.cast_smul_eq_zsmul k c z, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul]

theorem cechTopD_apply (g : Fin N → Laurent k N) :
    cechTopD k N g = ∑ i : Fin N, ((-1 : ℤ) ^ (i : ℕ)) • g i := by
  simp [cechTopD]

theorem cechPrevD_apply (h : Fin N → Fin N → Laurent k N) (i : Fin N) :
    cechPrevD k N h i = ∑ j : Fin N, cechPrevSign i j • h (min i j) (max i j) := by
  simp [cechPrevD]

theorem cechPrevSign_swap (i j : Fin N) :
    (-1 : ℤ) ^ (i : ℕ) * cechPrevSign i j + (-1 : ℤ) ^ (j : ℕ) * cechPrevSign j i = 0 := by
  unfold cechPrevSign
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_left h]; ring
  · subst h; simp
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring

/-- The composite of the last two differentials is zero. -/
theorem cechTopD_cechPrevD (h : Fin N → Fin N → Laurent k N) :
    cechTopD k N (cechPrevD k N h) = 0 := by
  rw [cechTopD_apply]
  simp_rw [cechPrevD_apply, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution (fun x : Fin N × Fin N => (x.2, x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩
    change ((-1 : ℤ) ^ (i : ℕ) * cechPrevSign i j) • h (min i j) (max i j) +
      ((-1 : ℤ) ^ (j : ℕ) * cechPrevSign j i) • h (min j i) (max j i) = 0
    rw [min_comm j i, max_comm j i, ← add_smul, cechPrevSign_swap, zero_smul]
  · rintro ⟨i, j⟩ hne heq
    apply hne
    have hij : j = i := (Prod.ext_iff.1 heq).1
    subst hij
    simp [cechPrevSign]
  · intro x; simp
  · intro x; rfl

/-- `0 ≤ a i` and `i` is the least such index. -/
def IsPiv (a : Fin N → ℤ) (i : Fin N) : Prop := 0 ≤ a i ∧ ∀ l, l < i → a l < 0

theorem IsPiv.unique {a : Fin N → ℤ} {i j : Fin N} (hi : IsPiv a i) (hj : IsPiv a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := hj.2 i h; have := hi.1; omega
  · exact h
  · have := hi.2 j h; have := hj.1; omega

theorem exists_isPiv {a : Fin N → ℤ} (h : ∃ i, 0 ≤ a i) : ∃ p, IsPiv a p := by
  classical
  obtain ⟨i, hi⟩ := h
  have hne : (Finset.univ.filter fun i => 0 ≤ a i).Nonempty := ⟨i, by simp [hi]⟩
  refine ⟨(Finset.univ.filter fun i => 0 ≤ a i).min' hne, ?_, ?_⟩
  · have := Finset.min'_mem _ hne
    simpa using this
  · intro l hl
    by_contra hneg
    have : l ∈ Finset.univ.filter fun i => 0 ≤ a i := by simp; omega
    exact absurd (Finset.min'_le _ l this) (not_le.2 hl)

/-- The scalar identity behind the contraction: for a monomial `x^a`, coefficients `c j` of the
components of a cocycle (`c j ≠ 0` only if `a j ≥ 0`), the cochain that puts `(-1)^p c j` on the
pair `{p, j}`, `p` the pivot of `a`, has differential `c`. -/
theorem pivot_sum (a : Fin N → ℤ) (c : Fin N → k) (hc : ∀ j, c j ≠ 0 → 0 ≤ a j)
    (hs : ∑ j : Fin N, (-1 : k) ^ (j : ℕ) * c j = 0) (i : Fin N) :
    (∑ j : Fin N, (cechPrevSign i j : k) * (open Classical in
      if IsPiv a (min i j) then (-1 : k) ^ ((min i j : Fin N) : ℕ) * c (max i j) else 0)) =
      c i := by
  classical
  have hsq : ∀ m : ℕ, (-1 : k) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]; simp
  by_cases hex : ∃ p, IsPiv a p
  · obtain ⟨p, hp⟩ := hex
    rcases lt_trichotomy i p with hip | hip | hip
    · have hci : c i = 0 := by
        by_contra h
        have := hc i h; have := hp.2 i hip; omega
      rw [hci]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right, mul_zero]
      intro h'
      have := h'.unique hp
      have : min i j ≤ i := min_le_left _ _
      omega
    · subst hip
      have key : ∀ j : Fin N, (cechPrevSign i j : k) *
          (if IsPiv a (min i j) then (-1 : k) ^ ((min i j : Fin N) : ℕ) * c (max i j) else 0) =
          -(-1 : k) ^ (i : ℕ) * ((-1 : k) ^ (j : ℕ) * c j) + if j = i then c i else 0 := by
        intro j
        rcases lt_trichotomy j i with h | h | h
        · have hcj : c j = 0 := by
            by_contra h'
            have := hc j h'; have := hp.2 j h; omega
          rw [min_eq_right h.le, ite_eq_right (fun h' => h.ne (h'.unique hp)), ite_eq_right h.ne, hcj]
          simp
        · subst h
          simp only [cechPrevSign, lt_self_iff_false, ite_false, Int.cast_zero, zero_mul, ite_true]
          linear_combination (c j) * hsq (j : ℕ)
        · rw [min_eq_left h.le, max_eq_right h.le, ite_eq_left hp, ite_eq_right h.ne']
          simp only [cechPrevSign, ite_eq_right (not_lt.2 h.le), ite_eq_left h]
          push_cast
          ring
      rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
    · rw [Finset.sum_eq_single p]
      · rw [min_eq_right hip.le, max_eq_left hip.le, ite_eq_left hp]
        simp only [cechPrevSign, ite_eq_left hip]
        push_cast
        linear_combination (c i) * hsq (p : ℕ)
      · intro j _ hjp
        rw [ite_eq_right, mul_zero]
        intro h'
        have h1 := h'.unique hp
        rcases min_choice i j with h2 | h2
        · rw [h2] at h1; omega
        · rw [h2] at h1; exact hjp h1
      · intro h; exact absurd (Finset.mem_univ p) h
  · have hci : c i = 0 := by
      by_contra h
      exact hex (exists_isPiv ⟨i, hc i h⟩)
    rw [hci]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h' => hex ⟨_, h'⟩), mul_zero]

/-- `H^{N-1}_m(P) = 0`, alternating form, degree by degree: a family `g i ∈ P[x_l⁻¹ : l ≠ i]_n`
with `Σ (-1)^i g i = 0` is `cechPrevD` of a family `h i j ∈ P[x_l⁻¹ : l ≠ i, j]_n`. -/
theorem cech_exact {w : Fin N → ℕ} {n : ℤ} (g : Fin N → Laurent k N)
    (hg : ∀ i, g i ∈ laurentPiece k w {i}ᶜ n) (h0 : cechTopD k N g = 0) :
    ∃ h : Fin N → Fin N → Laurent k N, (∀ i j, h i j ∈ laurentPiece k w {i, j}ᶜ n) ∧
      cechPrevD k N h = g := by
  classical
  let h : Fin N → Fin N → Laurent k N := fun i j =>
    ((-1 : k) ^ (i : ℕ)) • AddMonoidAlgebra.ofCoeff ((g j).coeff.filter fun a => IsPiv a i)
  have hcoeff : ∀ i j a, (h i j).coeff a =
      if IsPiv a i then (-1 : k) ^ (i : ℕ) * (g j).coeff a else 0 := by
    intro i j a
    change (((-1 : k) ^ (i : ℕ)) •
      (AddMonoidAlgebra.ofCoeff ((g j).coeff.filter fun a => IsPiv a i) : Laurent k N)).coeff a = _
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.filter_apply, smul_eq_mul, mul_ite, mul_zero]
  refine ⟨h, ?_, ?_⟩
  · intro i j
    rw [mem_laurentPiece]
    intro a ha
    rw [hcoeff] at ha
    split_ifs at ha with hp
    · have hgj := (mem_laurentPiece.1 (hg j)) a (right_ne_zero_of_mul ha)
      refine ⟨fun l hl => ?_, hgj.2⟩
      have hl' : l = i ∨ l = j := by
        by_contra hcon
        exact hl (by simpa using hcon)
      rcases hl' with rfl | rfl
      · exact hp.1
      · exact hgj.1 l (by simp)
    · exact absurd rfl ha
  · funext i
    apply AddMonoidAlgebra.ext
    ext a
    rw [cechPrevD_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp_rw [coeff_zsmul, hcoeff]
    refine pivot_sum a (fun j => (g j).coeff a) (fun j hj => ?_) ?_ i
    · exact ((mem_laurentPiece.1 (hg j)) a hj).1 j (by simp)
    · have := congrArg (fun z : Laurent k N => z.coeff a) h0
      simp only [cechTopD_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', coeff_zsmul,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      simpa using this

theorem laurentPiece_le_topBoundary (w : Fin N → ℕ) (n : ℤ) (i : Fin N) :
    laurentPiece k w {i}ᶜ n ≤ topBoundary k w n :=
  le_iSup (fun i : Fin N => laurentPiece k w {i}ᶜ n) i

/-- The image of `cechTopD` in degree `n` is `topBoundary`. -/
theorem cechTopD_mem_topBoundary {w : Fin N → ℕ} {n : ℤ} {g : Fin N → Laurent k N}
    (hg : ∀ i, g i ∈ laurentPiece k w {i}ᶜ n) : cechTopD k N g ∈ topBoundary k w n := by
  rw [cechTopD_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (laurentPiece_le_topBoundary w n i (hg i))

theorem exists_cechTopD_eq {w : Fin N → ℕ} {n : ℤ} {z : Laurent k N}
    (hz : z ∈ topBoundary k w n) :
    ∃ g : Fin N → Laurent k N, (∀ i, g i ∈ laurentPiece k w {i}ᶜ n) ∧ cechTopD k N g = z := by
  rw [topBoundary, Submodule.mem_iSup_iff_exists_finsupp] at hz
  obtain ⟨f, hf, rfl⟩ := hz
  refine ⟨fun i => ((-1 : ℤ) ^ (i : ℕ)) • f i, fun i => Submodule.smul_of_tower_mem _ _ (hf i), ?_⟩
  rw [cechTopD_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← mul_pow]
  simp

end QHKernels.GradedDuality
