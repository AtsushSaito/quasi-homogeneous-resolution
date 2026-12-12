module

/-
TopForms/StepRoot/StepKPsiUnit.lean — `Spec.ReesOmegaPsiDegreeZero`, the step at a prime of `A` not
containing the ideal of the fixed locus (docs/notes-ja/rationality-route-c-2026-12-10.md §5.3).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`a ∈ 𝒜 c`, `c ≠ 0`, `W = a T^{ω(c)} τ^{ω(c)-1} ∈ A′` of `t`-degree `1`, `W τ = a`.
* `exists_smul_D_eq`: for `x` homogeneous of `t`-degree `n`,
  `a^m dx = g d(b) + c dτ` with `b ∈ A`, `g` of `t`-degree `n`.
* `exists_wedge_eq`: `a^m z_0 dτ ∧ dz_1 ∧ … ∧ dz_n = ψτ(η)` for homogeneous `z_i` of total
  `t`-degree `0`.
* `unit_forward`: `y` of `t`-degree `0` ⟹ `a^m τ y = ψτ(η)`
  (`-τ y = contr(dτ ∧ y) + dτ ∧ contr(y)`, `contr` the contraction with the Euler derivation).
* `unit_backward`: `τ y = ψτ(η)` ⟹ `a y = W ψτ(η)` has `t`-degree `0`.
-/
public import QHKernels.TopForms.StepRoot.StepKPsiEuler
public import QHKernels.TopForms.ProjStart.StepTopBasis

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3

universe u

/-- Multiplicativity of an alternating map in the coordinates after the first one. -/
theorem alt_cons_smul_univ {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E]
    {N : Type*} [AddCommGroup N] [Module S N] {n : ℕ} (f : E [⋀^Fin (n + 1)]→ₗ[S] N) (u : E)
    (cc : Fin n → S) (v : Fin n → E) :
    f (Fin.cons u (fun j => cc j • v j)) = (∏ j, cc j) • f (Fin.cons u v) := by
  have h := f.toMultilinearMap.map_smul_univ (Fin.cons 1 cc) (Fin.cons u v)
  have e : (fun i => (Fin.cons 1 cc : Fin (n + 1) → S) i • (Fin.cons u v : Fin (n + 1) → E) i) =
      Fin.cons u (fun j => cc j • v j) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [e, Fin.prod_univ_succ] at h
  simpa using h

section Gen

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem D_pow_eq (τ : S) (p : ℕ) :
    D k S (τ ^ p) = ((p : S) * τ ^ (p - 1)) • D k S τ := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

theorem smul_D_eq_pos (τ W x β α : S) (p : ℕ) (e : τ ^ p * x = β) (hWτ : W * τ = α) :
    ∃ c : S, α ^ p • D k S x = W ^ p • D k S β + c • D k S τ := by
  have e2 := congrArg (D k S) e
  rw [Derivation.leibniz, D_pow_eq] at e2
  refine ⟨-(W ^ p * x * ((p : S) * τ ^ (p - 1))), ?_⟩
  have e3 : α ^ p = W ^ p * τ ^ p := by rw [← hWτ, mul_pow]
  rw [e3, ← e2]
  module

theorem smul_D_eq_neg (τ x β : S) (p : ℕ) (e : x = β * τ ^ p) :
    ∃ c : S, D k S x = τ ^ p • D k S β + c • D k S τ := by
  refine ⟨β * ((p : S) * τ ^ (p - 1)), ?_⟩
  rw [e, Derivation.leibniz, D_pow_eq]
  module

/-- `dτ ∧ dz_1 ∧ … ∧ dz_n` when `α^{m_j} dz_j = g_j dβ_j + c_j dτ`. -/
theorem wedge_eq_gen (τ α : S) {n : ℕ} (z β g c : Fin n → S) (m : Fin n → ℕ)
    (h : ∀ j, α ^ m j • D k S (z j) = g j • D k S (β j) + c j • D k S τ) :
    α ^ (∑ j, m j) • exteriorPower.ιMulti S (n + 1) (Fin.cons (D k S τ) (fun j => D k S (z j))) =
      (∏ j, g j) • exteriorPower.ιMulti S (n + 1)
        (Fin.cons (D k S τ) (fun j => D k S (β j))) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← alt_cons_smul_univ, ← alt_cons_smul_univ]
  simp only [h]
  have h2 := alt_cons_sub (exteriorPower.ιMulti S (n + 1)) (D k S τ)
    (fun j => g j • D k S (β j) + c j • D k S τ) c
  simp only [add_sub_cancel_right] at h2
  exact h2.symm

/-- `db_1 ∧ … ∧ db_n ∧ dt = (-1)^n dt ∧ db_1 ∧ … ∧ db_n`. -/
theorem ιMulti_lastCases (t : S) {n : ℕ} (w : Fin n → S) :
    exteriorPower.ιMulti S (n + 1) (fun j => D k S (Fin.lastCases t w j)) =
      (-1 : ℤ) ^ n • exteriorPower.ιMulti S (n + 1)
        (Fin.cons (D k S t) (fun j => D k S (w j))) := by
  have hsnoc : (fun j => D k S (Fin.lastCases t w j)) =
      (Fin.snoc (fun j => D k S (w j)) (D k S t) : Fin (n + 1) → Ω[S⁄k]) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  rw [hsnoc, alt_snoc]

end Gen

section GenMod

variable {S : Type*} [CommRing S] {M M' : Type*} [AddCommGroup M] [Module S M]
  [AddCommGroup M'] [Module S M']

theorem wedge_final (αM z0 G b' : S) (F0 F1 L : M) (n : ℕ) (h1 : αM • F0 = G • F1)
    (hb : z0 * G = b') (hL : L = (-1 : ℤ) ^ n • F1) :
    αM • z0 • F0 = (-1 : ℤ) ^ n • (b' • L) := by
  rw [smul_comm, h1, ← mul_smul, hb, hL, smul_comm b', smul_smul, ← mul_pow]
  simp

theorem pow_add_smul (α : S) (m1 m2 : ℕ) (v : M) : α ^ (m1 + m2) • v = α ^ m1 • α ^ m2 • v := by
  rw [← mul_smul, ← pow_add]

theorem pow_add_smul' (α : S) (m1 m2 : ℕ) (v : M) : α ^ (m1 + m2) • v = α ^ m2 • α ^ m1 • v := by
  rw [← mul_smul, ← pow_add, add_comm m2 m1]

theorem eq_of_contr_id (t : S) (y C1 W2 : M) (hid : C1 = (-t) • y - W2) : t • y = -C1 - W2 := by
  rw [hid, neg_smul]
  abel

theorem map_term (L : M →ₗ[S] M') (x0 ε : S) (zi : ℤ) (F : M) :
    L (x0 • (zi • (ε • F))) = zi • ((x0 * ε) • L F) := by
  rw [map_smul, map_zsmul, map_smul, smul_comm x0, mul_smul]

theorem map_smul_sum (L : M →ₗ[S] M') (x0 : S) {I : Type*} (s : Finset I) (f : I → M) :
    L (x0 • ∑ i ∈ s, f i) = ∑ i ∈ s, L (x0 • f i) := by
  rw [Finset.smul_sum, map_sum]

theorem smul_eq_of_mul (W t α : S) (h : W * t = α) (y z : M) (hz : t • y = z) :
    α • y = W • z := by
  rw [← h, mul_smul, hz]

end GenMod

section Unit

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
  (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
  (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1))

include hτ in
omit [GradedAlgebra 𝒜] in
theorem tau_mem : τ ∈ reesTPiece 𝒜 1 (-1) := (mem_reesTPiece 𝒜).mpr ⟨1, by simp [hτ]⟩

theorem reesC_mem (b : A) : reesC 𝒜 b ∈ reesTPiece 𝒜 1 0 :=
  (mem_reesTPiece 𝒜).mpr ⟨b, by simp [reesC_coe]⟩

theorem eq_reesC_of_mem_zero {x : weightedReesAdjoin 𝒜 1} (hx : x ∈ reesTPiece 𝒜 1 0) :
    ∃ b : A, x = reesC 𝒜 b := by
  obtain ⟨b, e⟩ := (mem_reesTPiece 𝒜).mp hx
  exact ⟨b, Subtype.ext (by simpa [reesC_coe] using e)⟩

include hτ in
theorem tau_pow_mul (p : ℕ) (x : weightedReesAdjoin 𝒜 1) (b : A)
    (hx : (x : A[T;T⁻¹]) = C b * T (p : ℤ)) : τ ^ p * x = reesC 𝒜 b := by
  refine Subtype.ext ?_
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hτ, hx, reesC_coe, T_pow, mul_left_comm,
    ← T_add]
  simp

include hτ in
theorem eq_reesC_mul_tau_pow (p : ℕ) (x : weightedReesAdjoin 𝒜 1) (b : A)
    (hx : (x : A[T;T⁻¹]) = C b * T (-(p : ℤ))) : x = reesC 𝒜 b * τ ^ p := by
  refine Subtype.ext ?_
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hτ, hx, reesC_coe, T_pow]
  simp

theorem reesEuler_mem {n : ℤ} {x : weightedReesAdjoin 𝒜 1} (hx : x ∈ reesTPiece 𝒜 1 n) :
    reesEuler 𝒜 x ∈ reesTPiece 𝒜 1 n := by
  obtain ⟨b, e⟩ := (mem_reesTPiece 𝒜).mp hx
  refine (mem_reesTPiece 𝒜).mpr ⟨n • b, ?_⟩
  rw [reesEuler_coe, e, eulerL_C_mul_T, map_zsmul, smul_mul_assoc]

include hτ in
/-- `W` of `t`-degree `1` with `W τ = a`, for `a` homogeneous of non-zero degree. -/
theorem exists_unit_elem {c : ZMod r} (hc : c ≠ 0) {a : A} (ha : a ∈ 𝒜 c) :
    ∃ W : weightedReesAdjoin 𝒜 1, W ∈ reesTPiece 𝒜 1 1 ∧ W * τ = reesC 𝒜 a := by
  have h1 : 1 ≤ c.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero c).mpr hc)
  let Y : weightedReesAdjoin 𝒜 1 := ⟨C a * T (c.val : ℤ), C_mul_T_mem_rees 𝒜 1 ha⟩
  have hY : Y ∈ reesTPiece 𝒜 1 (c.val : ℤ) := (mem_reesTPiece 𝒜).mpr ⟨a, rfl⟩
  refine ⟨Y * τ ^ (c.val - 1), ?_, ?_⟩
  · refine mem_of_deg_eq (mul_mem_reesTPiece 𝒜 _ _ _ _ hY
      (pow_mem_reesTPiece 𝒜 (tau_mem 𝒜 τ hτ) (c.val - 1))) ?_
    push_cast [Nat.cast_sub h1]
    ring
  · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h1, mul_comm]
    exact tau_pow_mul 𝒜 τ hτ c.val Y a rfl

variable (a : A) (W : weightedReesAdjoin 𝒜 1) (hW : W ∈ reesTPiece 𝒜 1 1)
  (hWτ : W * τ = reesC 𝒜 a)

include hτ hW hWτ in
/-- See the file header. -/
theorem exists_smul_D_eq (n : ℤ) (x : weightedReesAdjoin 𝒜 1) (hx : x ∈ reesTPiece 𝒜 1 n) :
    ∃ (m : ℕ) (g : weightedReesAdjoin 𝒜 1) (b : A) (c : weightedReesAdjoin 𝒜 1),
      g ∈ reesTPiece 𝒜 1 n ∧
      reesC 𝒜 a ^ m • D k (weightedReesAdjoin 𝒜 1) x =
        g • D k (weightedReesAdjoin 𝒜 1) (reesC 𝒜 b) + c • D k (weightedReesAdjoin 𝒜 1) τ := by
  obtain ⟨b, hb⟩ := (mem_reesTPiece 𝒜).mp hx
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · obtain ⟨c, hc⟩ := smul_D_eq_pos k τ W x (reesC 𝒜 b) (reesC 𝒜 a) p
      (tau_pow_mul 𝒜 τ hτ p x b hb) hWτ
    exact ⟨p, W ^ p, b, c, mem_of_deg_eq (pow_mem_reesTPiece 𝒜 hW p) (by ring), hc⟩
  · obtain ⟨c, hc⟩ := smul_D_eq_neg k τ x (reesC 𝒜 b) p (eq_reesC_mul_tau_pow 𝒜 τ hτ p x b hb)
    refine ⟨0, τ ^ p, b, c,
      mem_of_deg_eq (pow_mem_reesTPiece 𝒜 (tau_mem 𝒜 τ hτ) p) (by ring), ?_⟩
    rw [pow_zero]
    exact (one_smul (weightedReesAdjoin 𝒜 1) _).trans hc

include hτ hW hWτ in
/-- See the file header. -/
theorem exists_wedge_eq (n : ℕ) (z0 : weightedReesAdjoin 𝒜 1) (q0 : ℤ)
    (hz0 : z0 ∈ reesTPiece 𝒜 1 q0) (z : Fin n → weightedReesAdjoin 𝒜 1) (e : Fin n → ℤ)
    (hz : ∀ j, z j ∈ reesTPiece 𝒜 1 (e j)) (hsum : q0 + ∑ j, e j = 0) :
    ∃ (m : ℕ) (η : ⋀[A]^n Ω[A⁄k]),
      reesC 𝒜 a ^ m • z0 • exteriorPower.ιMulti (weightedReesAdjoin 𝒜 1) (n + 1)
        (Fin.cons (D k (weightedReesAdjoin 𝒜 1) τ)
          (fun j => D k (weightedReesAdjoin 𝒜 1) (z j))) = reesPsi 𝒜 τ n η := by
  choose m g b c hg heq using fun j => exists_smul_D_eq 𝒜 τ hτ a W hW hWτ (e j) (z j) (hz j)
  have h1 := wedge_eq_gen k τ (reesC 𝒜 a) z (fun j => reesC 𝒜 (b j)) g c m heq
  have hprod : z0 * ∏ j, g j ∈ reesTPiece 𝒜 1 0 := by
    refine mem_of_deg_eq (mul_mem_reesTPiece 𝒜 _ _ _ _ hz0
      (prod_mem_graded (reesTPiece 𝒜 1) (one_mem_reesTPiece 𝒜)
        (fun a c x y hx hy => mul_mem_reesTPiece 𝒜 a c x y hx hy) Finset.univ g e
        (fun j _ => hg j))) hsum
  obtain ⟨b', hb'⟩ := eq_reesC_of_mem_zero 𝒜 hprod
  refine ⟨∑ j, m j, (-1 : ℤ) ^ n • (b' • exteriorPower.ιMulti A n (fun j => D k A (b j))), ?_⟩
  rw [map_zsmul, reesPsi_smul_ιMulti]
  exact wedge_final _ z0 _ _ _ _ _ n h1 hb'
    (ιMulti_lastCases k τ (fun j => reesC 𝒜 (b j)))

/-- The forms `v` with `a^m v ∈ ψτ(⋀^d Ω_A)` for some `m`. -/
def psiSub (d : ℕ) :
    AddSubgroup (⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]) where
  carrier := {v | ∃ (m : ℕ) (η : ⋀[A]^d Ω[A⁄k]), reesC 𝒜 a ^ m • v = reesPsi 𝒜 τ d η}
  zero_mem' := ⟨0, 0, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro v1 v2 ⟨m1, η1, h1⟩ ⟨m2, η2, h2⟩
    refine ⟨m1 + m2, a ^ m2 • η1 + a ^ m1 • η2, ?_⟩
    have e1 := pow_add_smul' (reesC 𝒜 a) m1 m2 v1
    have e2 := pow_add_smul (reesC 𝒜 a) m1 m2 v2
    rw [smul_add, e1, e2, h1, h2, map_add, reesPsi_smul, reesPsi_smul, map_pow, map_pow]
  neg_mem' := by
    rintro v ⟨m, η, h⟩
    exact ⟨m, -η, by rw [smul_neg, h, map_neg]⟩

theorem mem_psiSub {d : ℕ}
    {v : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]} :
    v ∈ psiSub 𝒜 τ a d ↔
      ∃ (m : ℕ) (η : ⋀[A]^d Ω[A⁄k]), reesC 𝒜 a ^ m • v = reesPsi 𝒜 τ d η := Iff.rfl

include hτ hW hWτ in
theorem unit_forward_gen (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k]))
    (x0 : weightedReesAdjoin 𝒜 1) (q : ℤ) (hx0 : x0 ∈ reesTPiece 𝒜 1 q)
    (x : Fin (d + 1) → weightedReesAdjoin 𝒜 1) (e : Fin (d + 1) → ℤ)
    (hx : ∀ j, x j ∈ reesTPiece 𝒜 1 (e j)) (hsum : q + ∑ j, e j = 0) :
    τ • x0 • exteriorPower.ιMulti (weightedReesAdjoin 𝒜 1) (d + 1)
      (fun j => D k (weightedReesAdjoin 𝒜 1) (x j)) ∈ psiSub 𝒜 τ a d := by
  set y := x0 • exteriorPower.ιMulti (weightedReesAdjoin 𝒜 1) (d + 1)
      (fun j => D k (weightedReesAdjoin 𝒜 1) (x j)) with hy
  have hid := contr_wedgeL_succ (eulerForm 𝒜) (D k (weightedReesAdjoin 𝒜 1) τ) d y
  rw [eulerForm_tau 𝒜 τ hτ] at hid
  rw [eq_of_contr_id τ y _ _ hid]
  refine sub_mem (neg_mem ?_) ?_
  · -- `dτ ∧ y` is killed by a power of `a`
    obtain ⟨m, η', h'⟩ := exists_wedge_eq 𝒜 τ hτ a W hW hWτ (d + 1) x0 q hx0 x e hx hsum
    rw [Subsingleton.elim η' 0, map_zero] at h'
    refine (mem_psiSub 𝒜 τ a).mpr ⟨m, 0, ?_⟩
    rw [hy, map_smul, wedgeL_ιMulti, ← map_smul, h', map_zero, map_zero]
  · rw [hy, map_smul, contr_ιMulti, map_smul_sum]
    refine sum_mem fun i _ => ?_
    have hE : reesEuler 𝒜 (x i) ∈ reesTPiece 𝒜 1 (e i) := reesEuler_mem 𝒜 (hx i)
    have hdeg : (q + e i) + ∑ j, e (i.succAbove j) = 0 := by
      rw [← hsum, Fin.sum_univ_succAbove e i]
      ring
    obtain ⟨m, η, h'⟩ := exists_wedge_eq 𝒜 τ hτ a W hW hWτ d (x0 * reesEuler 𝒜 (x i)) (q + e i)
      (mul_mem_reesTPiece 𝒜 _ _ _ _ hx0 hE) (fun j => x (i.succAbove j))
      (fun j => e (i.succAbove j)) (fun j => hx _) hdeg
    have hrem : i.removeNth (fun j => D k (weightedReesAdjoin 𝒜 1) (x j)) =
        fun j => D k (weightedReesAdjoin 𝒜 1) (x (i.succAbove j)) := rfl
    rw [hrem, eulerForm_D, map_term, wedgeL_ιMulti]
    exact zsmul_mem ((mem_psiSub 𝒜 τ a).mpr ⟨m, η, h'⟩) _

include hτ hW hWτ in
/-- See the file header. -/
theorem unit_forward (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k]))
    {y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]}
    (hy : y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0) : τ • y ∈ psiSub 𝒜 τ a d := by
  refine AddSubgroup.closure_induction (p := fun y _ => τ • y ∈ psiSub 𝒜 τ a d) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, x0, e, x, hx0, hx, hsum, rfl⟩
    exact unit_forward_gen 𝒜 τ hτ a W hW hWτ d hd x0 q hx0 x e hx hsum
  · rw [smul_zero]; exact zero_mem _
  · intro y1 y2 _ _ h1 h2
    rw [smul_add]; exact add_mem h1 h2
  · intro y1 _ h1
    rw [smul_neg]; exact neg_mem h1

include hτ hW hWτ in
/-- See the file header. -/
theorem unit_backward (d : ℕ)
    {y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]}
    (h : ∃ η, τ • y = reesPsi 𝒜 τ d η) :
    reesC 𝒜 a • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0 := by
  obtain ⟨η, hη⟩ := h
  rw [smul_eq_of_mul W τ _ hWτ y _ hη]
  have h1 := RationalOmega2.kaehlerTopPieceSmul k (weightedReesAdjoin 𝒜 1) ℤ
    (AddSubgroup (weightedReesAdjoin 𝒜 1)) (reesTPiece 𝒜 1) (d + 1) 1 (-1) W hW _
    (reesPsi_mem 𝒜 τ hτ d η)
  exact mem_of_deg_eq h1 (by norm_num)

end Unit

end QHKernels.RationalOmega4

end
