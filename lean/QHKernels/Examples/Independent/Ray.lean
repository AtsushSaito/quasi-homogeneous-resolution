module

/-
Examples/Independent/Ray.lean — elementary lemmas for the ray subring of the starting stage `R[s]`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `away_sub_eq`: an identity `W/(fg)^N = a − b` in `(S_{fg})_0` as an identity in `S`.
* `IsStartRay`, `exists_isStartRay`: `IsRaySubring` for a starting stage, unfolded
  (`φ(ℬ_j) = reesPiece 𝒜 j`).
* `IsStartRay.mem_span`: `ℬ_j ⊆ (F₀, F₁, F₂)` for `j > 0`.
* `exists_decomp`: `R_{d+1} = x₀ R_d + x₁ R_d + x₂ R_d` for a quotient of `k[X₀, X₁, X₂]` graded
  with the variables in degree 1.
Mathlib and Spec definitions only.
-/
public import QHKernels.Spec.TestsIndependent
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace QHKernels.TestsIndependent

open QHKernels.Spec HomogeneousLocalization

universe u

/-! ### An identity in `(S_{fg})_0` as an identity in `S` -/

section Away

variable {S : Type u} [CommRing S] {τ : Type u} [SetLike τ S] [AddSubgroupClass τ S]
  (ℬ : ℕ → τ) [GradedRing ℬ]

/-- If `W / (f g)^N = a − b` with `a ∈ (S_f)_0`, `b ∈ (S_g)_0`, then in `S`, up to a power of
`f g`: `(f g)^{n₁ + n₂} W = (f g)^{N + n₂} a₁ g^{n₁} − (f g)^{N + n₁} b₁ f^{n₂}`. -/
theorem away_sub_eq {f g : S} {m n : ℕ} (hf : f ∈ ℬ m) (hg : g ∈ ℬ n) (N : ℕ) (W : S)
    (hW : W ∈ ℬ (N • (m + n))) (a : Away ℬ f) (b : Away ℬ g)
    (h : awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b =
      Away.mk ℬ (SetLike.mul_mem_graded hf hg) N W hW) :
    ∃ (M n₁ n₂ : ℕ) (a₁ b₁ : S),
      (f * g) ^ M * ((f * g) ^ (n₁ + n₂) * W) =
        (f * g) ^ M * ((f * g) ^ (N + n₂) * (a₁ * g ^ n₁) - (f * g) ^ (N + n₁) * (b₁ * f ^ n₂)) := by
  obtain ⟨n₁, a₁, ha₁, rfl⟩ := Away.mk_surjective ℬ hf a
  obtain ⟨n₂, b₁, hb₁, rfl⟩ := Away.mk_surjective ℬ hg b
  rw [awayMap_mk, awayMap_mk] at h
  have hv := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_sub, Away.val_mk, Away.val_mk, Away.val_mk, sub_eq_iff_eq_add,
    Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
  obtain ⟨⟨c, M, rfl⟩, hc⟩ := hv
  refine ⟨M, n₁, n₂, a₁, b₁, ?_⟩
  simp only [Submonoid.coe_mul] at hc
  linear_combination -hc

end Away

/-! ### The ray subring of the starting stage `R[s]` -/

section Rees

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R)

/-- `a s^e ∈ B_i` for `a ∈ R_{i+e}`. -/
theorem monomial_mem_reesPiece {i e : ℕ} {a : R} (ha : a ∈ 𝒜 (i + e)) :
    Polynomial.C a * Polynomial.X ^ e ∈ reesPiece 𝒜 (i : ℤ) := by
  intro a'
  refine ⟨fun _ => ?_, fun h => by omega⟩
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    have : ((i : ℤ) + (a' : ℤ)).toNat = i + a' := by omega
    rwa [this]
  · exact zero_mem _

variable {S : Type u} [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S)
  (φ : S →+* Polynomial R)

/-- The hypothesis `IsRaySubring` for the starting stage, unfolded. -/
def IsStartRay : Prop :=
  Function.Injective φ ∧
    ∀ (j : ℕ) (a : Polynomial R), (∃ b ∈ ℬ j, φ b = a) ↔ a ∈ reesPiece 𝒜 (j : ℤ)

variable {𝒜 ℬ φ}

theorem IsStartRay.exists_lift (h : IsStartRay 𝒜 ℬ φ) {i e : ℕ} {a : R} (ha : a ∈ 𝒜 (i + e)) :
    ∃ b ∈ ℬ i, φ b = Polynomial.C a * Polynomial.X ^ e :=
  (h.2 i _).2 (monomial_mem_reesPiece 𝒜 ha)

theorem IsStartRay.exists_lift_C (h : IsStartRay 𝒜 ℬ φ) {i : ℕ} {a : R} (ha : a ∈ 𝒜 i) :
    ∃ b ∈ ℬ i, φ b = Polynomial.C a := by
  obtain ⟨b, hb, hφ⟩ := h.exists_lift (i := i) (e := 0) (a := a) ha
  exact ⟨b, hb, by simpa using hφ⟩

/-- If every element of `R_{d+1}` is `x₀ a₀ + x₁ a₁ + x₂ a₂` with `a_i ∈ R_d`, then every element
of `ℬ_j`, `j > 0`, lies in the ideal `(F₀, F₁, F₂)`, `φ F_i = x_i`. -/
theorem IsStartRay.mem_span (h : IsStartRay 𝒜 ℬ φ) (x : Fin 3 → R) (F : Fin 3 → S)
    (hF : ∀ i, φ (F i) = Polynomial.C (x i))
    (hdec : ∀ (d : ℕ) (r : R), r ∈ 𝒜 (d + 1) → ∃ a : Fin 3 → R, (∀ i, a i ∈ 𝒜 d) ∧
      r = x 0 * a 0 + x 1 * a 1 + x 2 * a 2)
    {j : ℕ} (hj : 0 < j) {b : S} (hb : b ∈ ℬ j) : b ∈ Ideal.span (Set.range F) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hp : φ b ∈ reesPiece 𝒜 ((j + 1 : ℕ) : ℤ) := (h.2 _ _).1 ⟨b, hb, rfl⟩
  have hterm : ∀ e : ℕ, ∃ t ∈ Ideal.span (Set.range F),
      φ t = Polynomial.C ((φ b).coeff e) * Polynomial.X ^ e := by
    intro e
    have hc : (φ b).coeff e ∈ 𝒜 (j + e + 1) := by
      have := (hp e).1 (by omega)
      have h2 : (((j + 1 : ℕ) : ℤ) + (e : ℤ)).toNat = j + e + 1 := by omega
      rwa [h2] at this
    obtain ⟨a, ha, hr⟩ := hdec _ _ hc
    choose A hA hφA using fun i => h.exists_lift (i := j) (e := e) (ha i)
    refine ⟨F 0 * A 0 + F 1 * A 1 + F 2 * A 2, ?_, ?_⟩
    · exact add_mem (add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨2, rfl⟩))
    · rw [map_add, map_add, map_mul, map_mul, map_mul, hF, hF, hF, hφA, hφA, hφA, hr]
      simp only [map_add, map_mul]
      ring
  choose t ht hφt using hterm
  have hsum : φ (∑ e ∈ (φ b).support, t e) = φ b := by
    rw [map_sum]
    conv_rhs => rw [(φ b).as_sum_support_C_mul_X_pow]
    exact Finset.sum_congr rfl fun e _ => hφt e
  rw [← h.1 hsum]
  exact Ideal.sum_mem _ fun e _ => ht e

end Rees

/-- A ray subring of a starting stage is a ray subring of `R[s]` in the sense of `IsStartRay`. -/
theorem exists_isStartRay {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) (s : RouteCStage k R) (hs : s.IsStart 𝒜)
    {S : Type u} [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) (φ : S →ₐ[k] s.A)
    (hray : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A)) :
    ∃ φ' : S →+* Polynomial R, IsStartRay 𝒜 ℬ φ' := by
  obtain ⟨ℬ', _, n, f, deg, θ, hpiece, -, -, -, rfl⟩ := hs
  refine ⟨(φ : S →+* Polynomial R), hray.1, fun j a => ?_⟩
  rw [hray.2 j a, ← SetLike.mem_coe, hpiece]
  simp

/-! ### Quotients of `k[X₀, X₁, X₂]` with the variables in degree 1 -/

section Quot

variable {k : Type u} [Field k] (I : Ideal (MvPolynomial (Fin 3) k))
  (𝒜 : ℕ → Submodule k (MvPolynomial (Fin 3) k ⧸ I)) [GradedAlgebra 𝒜]

theorem exists_const_add (P : MvPolynomial (Fin 3) k) :
    ∃ (c : k) (Q : Fin 3 → MvPolynomial (Fin 3) k), P = MvPolynomial.C c +
      (MvPolynomial.X 0 * Q 0 + MvPolynomial.X 1 * Q 1 + MvPolynomial.X 2 * Q 2) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨c, fun _ => 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, Q, rfl⟩ := hp
    obtain ⟨c', Q', rfl⟩ := hq
    exact ⟨c + c', fun i => Q i + Q' i, by simp only [map_add]; ring⟩
  | mul_X p i hp =>
    refine ⟨0, fun l => if l = i then p else 0, ?_⟩
    fin_cases i <;> simp [mul_comm]

/-- A homogeneous element of degree `d + 1` is `x₀ a₀ + x₁ a₁ + x₂ a₂` with `a_i` homogeneous of
degree `d`, when the classes `x_i` of the variables have degree 1. -/
theorem exists_decomp (hx : ∀ i, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ 𝒜 1) (d : ℕ)
    (r : MvPolynomial (Fin 3) k ⧸ I) (hr : r ∈ 𝒜 (d + 1)) :
    ∃ a : Fin 3 → MvPolynomial (Fin 3) k ⧸ I, (∀ i, a i ∈ 𝒜 d) ∧
      r = Ideal.Quotient.mk I (MvPolynomial.X 0) * a 0 +
        Ideal.Quotient.mk I (MvPolynomial.X 1) * a 1 +
        Ideal.Quotient.mk I (MvPolynomial.X 2) * a 2 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨c, Q, rfl⟩ := exists_const_add P
  refine ⟨fun i => (DirectSum.decompose 𝒜 (Ideal.Quotient.mk I (Q i)) d : _),
    fun i => SetLike.coe_mem _, ?_⟩
  have hr' : Ideal.Quotient.mk I (MvPolynomial.C c +
      (MvPolynomial.X 0 * Q 0 + MvPolynomial.X 1 * Q 1 + MvPolynomial.X 2 * Q 2)) =
      Ideal.Quotient.mk I (MvPolynomial.C c) +
      (Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (Q 0) +
        Ideal.Quotient.mk I (MvPolynomial.X 1) * Ideal.Quotient.mk I (Q 1) +
        Ideal.Quotient.mk I (MvPolynomial.X 2) * Ideal.Quotient.mk I (Q 2)) := by
    simp only [map_add, map_mul]
  rw [hr'] at hr ⊢
  rw [add_comm d 1] at hr
  have h1 := DirectSum.decompose_of_mem_same 𝒜 hr
  have hc : (DirectSum.decompose 𝒜 (Ideal.Quotient.mk I (MvPolynomial.C c)) (1 + d) :
      MvPolynomial (Fin 3) k ⧸ I) = 0 := by
    have h0 : Ideal.Quotient.mk I (MvPolynomial.C c) ∈ 𝒜 0 :=
      SetLike.algebraMap_mem_graded 𝒜 c
    exact DirectSum.decompose_of_mem_ne 𝒜 h0 (by omega)
  conv_lhs => rw [← h1]
  rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hc, zero_add,
    DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
    DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hx 0),
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hx 1),
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hx 2)]

end Quot

end QHKernels.TestsIndependent

end
