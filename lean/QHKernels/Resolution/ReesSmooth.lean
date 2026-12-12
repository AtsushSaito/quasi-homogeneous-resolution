module

/-
Resolution/ReesSmooth.lean — proofs for Spec/RouteCRees.lean, part (vi), the algebra `A′` (task T054 =
M3 of lean/PLAN-scheme-M.md; note docs/notes-ja/route-c-proof-2026-12-10.md §7, stages 1, 2, 6
and S1(7)).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `smooth_away_of_localization`: transfer of smoothness to `Localization.Away g` along a map
  satisfying the three conditions of a localisation.
* Stage 1: `smooth_away_T` (`A′_τ = A[T;T⁻¹]`).
* S1(7): `fixedIdeal_awayPiece`, `smooth_away_C` (`A′_h = (A_h)′` for `h ∈ A_0`).
* Stage 2 and the conclusion: target `extendedWeightedReesSmooth`.
-/
public import QHKernels.Spec.RouteCRees
public import QHKernels.Resolution.ReesCoords
public import QHKernels.Resolution.ReesBaseChange
public import QHKernels.Resolution.M2Graded
public import Mathlib.RingTheory.RingHom.Smooth

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Algebra LaurentPolynomial
open QHKernels.Spec (fixedIdeal reesGenerators weightedReesAdjoin)

universe u v

/-- If `θ : R → S` satisfies the conditions of a localisation away from `g` and `S` is smooth
over `k`, then `Localization.Away g` is smooth over `k`. -/
theorem smooth_away_of_localization {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (θ : R →ₐ[k] S) (g : R) (h1 : IsUnit (θ g))
    (h2 : ∀ z : S, ∃ (n : ℕ) (x : R), z * θ g ^ n = θ x)
    (h3 : ∀ x : R, θ x = 0 → ∃ n : ℕ, g ^ n * x = 0) [Algebra.Smooth k S] :
    Algebra.Smooth k (Localization.Away g) := by
  let : Algebra R S := θ.toRingHom.toAlgebra
  have hθ : ∀ x : R, algebraMap R S x = θ x := fun _ => rfl
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hθ, AlgHom.commutes]
  have : IsLocalization (Submonoid.powers g) S := by
    refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [hθ, map_pow]
      exact h1.pow n
    · intro z
      obtain ⟨n, x, h⟩ := h2 z
      exact ⟨(x, ⟨g ^ n, n, rfl⟩), by rw [hθ, hθ, map_pow]; exact h⟩
    · intro x y hxy
      obtain ⟨n, hn⟩ := h3 (x - y) (by rw [map_sub, sub_eq_zero]; exact hxy)
      exact ⟨⟨g ^ n, n, rfl⟩, by rw [mul_sub, sub_eq_zero] at hn; exact hn⟩
  exact Algebra.Smooth.of_equiv
    ((Localization.algEquiv (Submonoid.powers g) S).symm.restrictScalars k)

section Rees

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- `τ = T⁻¹` as an element of `A′`. -/
noncomputable def reesTau : weightedReesAdjoin 𝒜 1 := ⟨T (-((1 : ℕ) : ℤ)), T_mem_rees 𝒜 1⟩

/-- `A → A′`, `a ↦ a`. -/
noncomputable def reesC : A →+* weightedReesAdjoin 𝒜 1 :=
  (C : A →+* A[T;T⁻¹]).codRestrict (weightedReesAdjoin 𝒜 1) (C_mem_rees_one 𝒜)

theorem reesC_coe (a : A) : ((reesC 𝒜 a : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = C a := rfl

omit [GradedAlgebra 𝒜] in
theorem T_neg_nat_mem (n : ℕ) : (T (-(n : ℤ)) : A[T;T⁻¹]) ∈ weightedReesAdjoin 𝒜 1 := by
  simpa using T_neg_mul_mem (T_mem_rees 𝒜 1) n

/-- Stage 1: every Laurent polynomial is in `A′` after multiplication by a power of `T⁻¹`. -/
theorem exists_mul_T_mem (z : A[T;T⁻¹]) : ∃ n : ℕ, z * T (-(n : ℤ)) ∈ weightedReesAdjoin 𝒜 1 := by
  have hadd : ∀ z₁ z₂ : A[T;T⁻¹], (∃ n : ℕ, z₁ * T (-(n : ℤ)) ∈ weightedReesAdjoin 𝒜 1) →
      (∃ n : ℕ, z₂ * T (-(n : ℤ)) ∈ weightedReesAdjoin 𝒜 1) →
      ∃ n : ℕ, (z₁ + z₂) * T (-(n : ℤ)) ∈ weightedReesAdjoin 𝒜 1 := by
    rintro z₁ z₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    have e : (z₁ + z₂) * T (-((n₁ + n₂ : ℕ) : ℤ)) =
        z₁ * T (-(n₁ : ℤ)) * T (-(n₂ : ℤ)) + z₂ * T (-(n₂ : ℤ)) * T (-(n₁ : ℤ)) := by
      have e1 : (-((n₁ + n₂ : ℕ) : ℤ)) = -(n₁ : ℤ) + -(n₂ : ℤ) := by push_cast; ring
      rw [e1, T_add]; ring
    rw [e]
    exact add_mem (mul_mem h₁ (T_neg_nat_mem 𝒜 n₂)) (mul_mem h₂ (T_neg_nat_mem 𝒜 n₁))
  induction z using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | C_mul_T m a =>
    induction a using Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, by simp⟩
    | @homogeneous c x =>
      refine ⟨m.toNat, ?_⟩
      have e : C (x : A) * T m * T (-(m.toNat : ℤ)) =
          (C (x : A) * T (c.val : ℤ)) * T (-(((c.val : ℤ) - m + m.toNat).toNat : ℤ)) := by
        rw [mul_assoc, mul_assoc, ← T_add, ← T_add]
        congr 2
        omega
      rw [e]
      exact mul_mem (C_mul_T_mem_rees 𝒜 1 x.2) (T_neg_nat_mem 𝒜 _)
    | add x y hx hy =>
      rw [map_add, add_mul]
      exact hadd _ _ hx hy

theorem smooth_away_T [Algebra.Smooth k A] :
    Algebra.Smooth k (Localization.Away (reesTau 𝒜)) := by
  have h1 : Algebra.Smooth A (Polynomial A) := ⟨inferInstance, inferInstance⟩
  have h2 : Algebra.Smooth (Polynomial A) A[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial A)
  have : IsScalarTower A (Polynomial A) A[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun a => by
    simp [LaurentPolynomial.algebraMap_apply, algebraMap_eq_toLaurent]
  have h3 : Algebra.Smooth A A[T;T⁻¹] := Algebra.Smooth.comp A (Polynomial A) A[T;T⁻¹]
  have h4 : Algebra.Smooth k A[T;T⁻¹] := Algebra.Smooth.comp k A A[T;T⁻¹]
  refine smooth_away_of_localization (weightedReesAdjoin 𝒜 1).val (reesTau 𝒜) (isUnit_T _) ?_ ?_
  · intro z
    obtain ⟨n, hn⟩ := exists_mul_T_mem 𝒜 z
    refine ⟨n, ⟨_, hn⟩, ?_⟩
    change z * (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ n = z * T (-(n : ℤ))
    rw [T_pow]; simp
  · intro x hx
    exact ⟨0, by rw [pow_zero, one_mul]; exact Subtype.ext hx⟩

end Rees

section Away

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] {h : A} (hh : h ∈ 𝒜 0)

theorem awayPiece_iff {c : ZMod r} {x : Localization.Away h} :
    x ∈ awayPiece 𝒜 hh c ↔ ∃ n : ℕ, ∃ a ∈ 𝒜 c,
      x * algebraMap A (Localization.Away h) h ^ n = algebraMap A (Localization.Away h) a := by
  rw [mem_awayPiece]
  simp only [smul_zero, add_zero]

/-- S1(7) for the ideal `I`: `I(A_h) = I · A_h` for `h ∈ A_0`. -/
theorem fixedIdeal_awayPiece :
    fixedIdeal (awayPiece 𝒜 hh) =
      Ideal.map (algebraMap A (Localization.Away h)) (fixedIdeal 𝒜) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro x ⟨c, hc, hx⟩
    obtain ⟨n, a, ha, e⟩ := (awayPiece_iff 𝒜 hh).mp hx
    have hu : IsUnit (algebraMap A (Localization.Away h) h ^ n) :=
      (IsLocalization.map_units (Localization.Away h) ⟨h, Submonoid.mem_powers h⟩).pow n
    refine (Ideal.mul_unit_mem_iff_mem _ hu).mp ?_
    rw [e]
    exact Ideal.mem_map_of_mem _ (mem_fixedIdeal_of_mem 𝒜 hc ha)
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro a ⟨c, hc, ha⟩
    exact mem_fixedIdeal_of_mem (awayPiece 𝒜 hh) hc (algebraMap_mem_awayPiece 𝒜 hh ha)

/-- The coefficientwise map `A[T;T⁻¹] → A_h[T;T⁻¹]`. -/
noncomputable def laurentAway (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (h : A) : A[T;T⁻¹] →ₐ[k] (Localization.Away h)[T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom k A (Localization.Away h))

theorem laurentAway_C_mul_T (a : A) (n : ℤ) :
    laurentAway k h (C a * T n) = C (algebraMap A (Localization.Away h) a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, laurentAway, AddMonoidAlgebra.mapAlgHom_single]
  rfl

theorem laurentAway_T (n : ℤ) : laurentAway k h (T n : A[T;T⁻¹]) = T n := by
  simpa using laurentAway_C_mul_T (k := k) (h := h) 1 n

theorem laurentAway_C (a : A) :
    laurentAway k h (C a) = C (algebraMap A (Localization.Away h) a) := by
  simpa using laurentAway_C_mul_T (k := k) (h := h) a 0

theorem exists_pow_mul_eq_zero {z : A[T;T⁻¹]} (hz : laurentAway k h z = 0) :
    ∃ N : ℕ, (C h : A[T;T⁻¹]) ^ N * z = 0 := by
  have hc : ∀ j : ℤ, ∃ n : ℕ, h ^ n * z.coeff j = 0 := by
    intro j
    have h0 : algebraMap A (Localization.Away h) (z.coeff j) = 0 := by
      have := congrArg (fun y : (Localization.Away h)[T;T⁻¹] => y.coeff j) hz
      simpa [laurentAway, AddMonoidAlgebra.coeff_mapAlgHom] using this
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers h) (Localization.Away h) _).mp h0
    exact ⟨n, hn⟩
  choose n hn using hc
  refine ⟨∑ j ∈ z.coeff.support, n j, ?_⟩
  rw [← map_pow, ← smul_eq_C_mul]
  apply AddMonoidAlgebra.coeff_injective
  ext j
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hj : j ∈ z.coeff.support
  · rw [← Finset.add_sum_erase _ _ hj, pow_add, mul_right_comm, hn j, zero_mul]
    rfl
  · rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    rfl

/-- The elements of `A_h[T;T⁻¹]` which become images of elements of `A′` after multiplication by
a power of `h`. -/
noncomputable def awayZ : Subalgebra k (Localization.Away h)[T;T⁻¹] where
  carrier := {z | ∃ n : ℕ, ∃ x ∈ weightedReesAdjoin 𝒜 1,
    z * C (algebraMap A (Localization.Away h) h) ^ n = laurentAway k h x}
  mul_mem' := by
    rintro z₁ z₂ ⟨n₁, x₁, hx₁, e₁⟩ ⟨n₂, x₂, hx₂, e₂⟩
    exact ⟨n₁ + n₂, x₁ * x₂, mul_mem hx₁ hx₂, by rw [map_mul, ← e₁, ← e₂, pow_add]; ring⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨n₁, x₁, hx₁, e₁⟩ ⟨n₂, x₂, hx₂, e₂⟩
    refine ⟨n₁ + n₂, x₁ * C h ^ n₂ + x₂ * C h ^ n₁,
      add_mem (mul_mem hx₁ (pow_mem (C_mem_rees_one 𝒜 h) _))
        (mul_mem hx₂ (pow_mem (C_mem_rees_one 𝒜 h) _)), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, laurentAway_C, ← e₁, ← e₂, pow_add]
    ring
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  algebraMap_mem' := fun c => ⟨0, algebraMap k _ c, Subalgebra.algebraMap_mem _ c, by
    rw [pow_zero, mul_one, AlgHom.commutes]⟩

theorem rees_away_le_awayZ : weightedReesAdjoin (awayPiece 𝒜 hh) 1 ≤ awayZ (k := k) 𝒜 (h := h) := by
  refine Algebra.adjoin_le ?_
  rintro y (rfl | ⟨c, b, hb, rfl⟩)
  · exact ⟨0, T (-((1 : ℕ) : ℤ)), T_mem_rees 𝒜 1, by rw [pow_zero, mul_one, laurentAway_T]⟩
  · obtain ⟨m, a, ha, e⟩ := (awayPiece_iff 𝒜 hh).mp hb
    refine ⟨m, C a * T (c.val : ℤ), C_mul_T_mem_rees 𝒜 1 ha, ?_⟩
    rw [laurentAway_C_mul_T, ← e, map_mul, map_pow]
    ring

theorem laurentAway_mem {x : A[T;T⁻¹]} (hx : x ∈ weightedReesAdjoin 𝒜 1) :
    laurentAway k h x ∈ weightedReesAdjoin (awayPiece 𝒜 hh) 1 := by
  have : weightedReesAdjoin 𝒜 1 ≤ (weightedReesAdjoin (awayPiece 𝒜 hh) 1).comap (laurentAway k h) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨c, a, ha, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_T]
      exact T_mem_rees _ 1
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_C_mul_T]
      exact C_mul_T_mem_rees _ 1 (algebraMap_mem_awayPiece 𝒜 hh ha)
  exact this hx

/-- S1(7): `A′_h = (A_h)′` for `h ∈ A_0`, in the form: if `(A_h)′` is smooth, so is `A′_h`. -/
theorem smooth_away_C [Algebra.Smooth k (weightedReesAdjoin (awayPiece 𝒜 hh) 1)] :
    Algebra.Smooth k (Localization.Away (reesC 𝒜 h)) := by
  let θ' : weightedReesAdjoin 𝒜 1 →ₐ[k] weightedReesAdjoin (awayPiece 𝒜 hh) 1 :=
    ((laurentAway k h).comp (weightedReesAdjoin 𝒜 1).val).codRestrict _
      fun x => laurentAway_mem 𝒜 hh x.2
  have hθ' : ∀ x, ((θ' x : weightedReesAdjoin (awayPiece 𝒜 hh) 1) :
      (Localization.Away h)[T;T⁻¹]) = laurentAway k h x := fun _ => rfl
  have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈ awayPiece 𝒜 hh 0 :=
    (awayPiece_iff 𝒜 hh).mpr ⟨1, 1, SetLike.GradedOne.one_mem, by
      rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
  refine smooth_away_of_localization θ' (reesC 𝒜 h) ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h),
      C_zero_mem_rees _ 1 hinv⟩ (Subtype.ext ?_)
    change laurentAway k h (C h) * C (IsLocalization.Away.invSelf (S := Localization.Away h) h) = 1
    rw [laurentAway_C, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  · rintro ⟨z, hz⟩
    obtain ⟨n, x, hx, e⟩ := rees_away_le_awayZ (k := k) 𝒜 hh hz
    refine ⟨n, ⟨x, hx⟩, Subtype.ext ?_⟩
    change z * (laurentAway k h (C h)) ^ n = laurentAway k h x
    rw [laurentAway_C]
    exact e
  · intro x hx
    have hx' : laurentAway k h (x : A[T;T⁻¹]) = 0 := by
      rw [← hθ', hx]; rfl
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero hx'
    exact ⟨N, Subtype.ext hN⟩

end Away

theorem extendedWeightedReesSmooth : Spec.ExtendedWeightedReesSmooth.{u} := by
  intro k _ A _ _ r _ 𝒜 _ hA
  let s : Set (weightedReesAdjoin 𝒜 1) := {g | Algebra.Smooth k (Localization.Away g)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
    have hmp : m.IsPrime := hm.isPrime
    by_cases hτ : reesTau 𝒜 ∈ m
    · -- a point over the fixed locus
      have hq : fixedIdeal 𝒜 ≤ Ideal.comap (reesC 𝒜) m := by
        refine Ideal.span_le.mpr ?_
        rintro a ⟨c, hc, ha⟩
        have e : reesC 𝒜 a = ⟨C a * T (c.val : ℤ), C_mul_T_mem_rees 𝒜 1 ha⟩ * reesTau 𝒜 ^ c.val := by
          apply Subtype.ext
          change C a = C a * T (c.val : ℤ) * (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ c.val
          rw [T_pow, mul_assoc, ← T_add]
          simp
        change reesC 𝒜 a ∈ m
        rw [e]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hτ _ (ZMod.val_pos.mpr hc))
      obtain ⟨h, hh0, hhq, n, w, f, hf, hE, hI⟩ :=
        linearisation k A r 𝒜 hA (Ideal.comap (reesC 𝒜) m) inferInstance hq
      let B := Localization.Away h
      let P := MvPolynomial (Fin n) k
      let : Algebra P B := ((algebraMap A B).comp
        (MvPolynomial.aeval f : P →ₐ[k] A).toRingHom).toAlgebra
      have hPB : ∀ p : P, algebraMap P B p = algebraMap A B (MvPolynomial.aeval f p) :=
        fun _ => rfl
      have : IsScalarTower k P B := IsScalarTower.of_algebraMap_eq fun c => by
        rw [hPB, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply]
      have hEt : Algebra.Etale P B := hE
      have hX : ∀ i, algebraMap P B (MvPolynomial.X i) = algebraMap A B (f i) := fun i => by
        rw [hPB, MvPolynomial.aeval_X]
      have hfB : ∀ i, algebraMap P B (MvPolynomial.X i) ∈ awayPiece 𝒜 hh0 (w i) := fun i => by
        rw [hX]; exact algebraMap_mem_awayPiece 𝒜 hh0 (hf i)
      have hIB : fixedIdeal (awayPiece 𝒜 hh0) = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
          algebraMap P B (MvPolynomial.X i)) := by
        rw [fixedIdeal_awayPiece, hI]
        congr 2
        funext i
        exact (hX i).symm
      obtain ⟨ψ, -, -, hψ⟩ := weightedReesEtaleOverMonomial.{u, 0} k B r (awayPiece 𝒜 hh0)
        (Fin n) w hfB hIB hEt
      let : Algebra (MvPolynomial (Option (Fin n)) k) (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) :=
        ψ.toRingHom.toAlgebra
      have hEt' : Algebra.Etale (MvPolynomial (Option (Fin n)) k)
          (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) := hψ
      have : IsScalarTower k (MvPolynomial (Option (Fin n)) k)
          (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) :=
        IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
      have hsm' : Algebra.Smooth (MvPolynomial (Option (Fin n)) k)
          (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) := ⟨inferInstance, inferInstance⟩
      have : Algebra.Smooth k (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) :=
        Algebra.Smooth.comp k (MvPolynomial (Option (Fin n)) k) _
      have hmem : reesC 𝒜 h ∈ s := smooth_away_C 𝒜 hh0
      exact hhq (hsm (Ideal.subset_span hmem))
    · have hmem : reesTau 𝒜 ∈ s := smooth_away_T 𝒜
      exact hτ (hsm (Ideal.subset_span hmem))
  have H := RingHom.Smooth.ofLocalizationSpanTarget (algebraMap k (weightedReesAdjoin 𝒜 1)) s hs
    (fun g => by
      rw [← IsScalarTower.algebraMap_eq k (weightedReesAdjoin 𝒜 1) (Localization.Away g.1)]
      exact RingHom.smooth_algebraMap.mpr g.2)
  exact RingHom.smooth_algebraMap.mp H

end QHKernels.RouteC

end
