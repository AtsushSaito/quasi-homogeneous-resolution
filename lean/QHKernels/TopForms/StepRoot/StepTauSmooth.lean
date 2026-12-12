module

/-
TopForms/StepRoot/StepTauSmooth.lean — the weighted extended Rees algebra `A′` of a smooth
`ZMod r`-graded `k`-algebra is smooth over `k[τ]`, `τ = T⁻¹` (Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md, first input; F1 of the route C note over the
base `k[τ]`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

The proof is that of Resolution/ReesSmooth.lean (`extendedWeightedReesSmooth`) with the base `k`
replaced by `k[τ]`, in terms of ring homomorphisms.
* `smooth_comp_away_of_localization`: transfer of smoothness of `R → S` to `R → R[1/g]`.
* `smooth_aeval_T_neg`: `k[τ] → A[T;T⁻¹]`, `τ ↦ T⁻¹`, is smooth for `A` smooth over `k`.
* `smooth_X_none`: `k[τ] → k[Y_i, τ]` is smooth.
* `reesSmoothOverTau`, `reesFormallySmoothOverTau`: the targets.
-/
public import QHKernels.Resolution.ReesSmooth
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial
open QHKernels.Spec (fixedIdeal weightedReesAdjoin)
open QHKernels.RouteC

universe u

/-- If `θ : R → S` satisfies the conditions of a localisation away from `g` and `θ ∘ φ` is
smooth, then `P → R → R[1/g]` is smooth. -/
theorem smooth_comp_away_of_localization {P R S : Type u} [CommRing P] [CommRing R] [CommRing S]
    (φ : P →+* R) (θ : R →+* S) (g : R) (h1 : IsUnit (θ g))
    (h2 : ∀ z : S, ∃ (n : ℕ) (x : R), z * θ g ^ n = θ x)
    (h3 : ∀ x : R, θ x = 0 → ∃ n : ℕ, g ^ n * x = 0) (hS : (θ.comp φ).Smooth) :
    ((algebraMap R (Localization.Away g)).comp φ).Smooth := by
  let : Algebra R S := θ.toAlgebra
  have hθ : ∀ x : R, algebraMap R S x = θ x := fun _ => rfl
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
  let e : S ≃ₐ[R] Localization.Away g := (Localization.algEquiv (Submonoid.powers g) S).symm
  have he : (algebraMap R (Localization.Away g)).comp φ =
      (e : S →+* Localization.Away g).comp (θ.comp φ) := by
    ext x
    exact (e.commutes (φ x)).symm
  rw [he]
  exact hS.comp (RingHom.Smooth.of_bijective e.bijective)

attribute [local instance] Polynomial.algebra in
/-- `k[τ] → A[T;T⁻¹]`, `τ ↦ T⁻¹`, is smooth if `A` is smooth over `k`. -/
theorem smooth_aeval_T_neg (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] :
    (Polynomial.aeval (T (-1) : A[T;T⁻¹]) : Polynomial k →ₐ[k] A[T;T⁻¹]).toRingHom.Smooth := by
  have h1 : (algebraMap (Polynomial k) (Polynomial A)).Smooth :=
    RingHom.Smooth.isStableUnderBaseChange k A (Polynomial k) (Polynomial A)
      (RingHom.smooth_algebraMap.mpr inferInstance)
  have h2 : (algebraMap (Polynomial A) A[T;T⁻¹]).Smooth :=
    RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial A))
  have h3 : ((LaurentPolynomial.invert : A[T;T⁻¹] ≃ₐ[A] A[T;T⁻¹]) :
      A[T;T⁻¹] →+* A[T;T⁻¹]).Smooth := RingHom.Smooth.of_bijective (AlgEquiv.bijective _)
  have h4 := (h1.comp h2).comp h3
  convert h4 using 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [Polynomial.algebraMap_def, algebraMap_eq_toLaurent]
  · simp [Polynomial.algebraMap_def, algebraMap_eq_toLaurent]

/-- `k[τ] → k[Y_i, τ]` is smooth (finitely many `Y_i`). -/
theorem smooth_X_none (k : Type u) [CommRing k] (σ : Type) [Finite σ] :
    (((MvPolynomial.optionEquivRight k σ).symm : MvPolynomial σ (Polynomial k) →+*
      MvPolynomial (Option σ) k).comp (MvPolynomial.C : Polynomial k →+* _)).Smooth := by
  have h1 : (algebraMap (Polynomial k) (MvPolynomial σ (Polynomial k))).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact h1.comp (RingHom.Smooth.of_bijective (AlgEquiv.bijective _))

/-- `A′` is smooth over `k[τ]`. -/
theorem reesSmoothOverTau (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (r : ℕ) [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] (hA : Algebra.Smooth k A) :
    (Polynomial.aeval (reesTau 𝒜) : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 1).toRingHom.Smooth := by
  set φ : Polynomial k →+* weightedReesAdjoin 𝒜 1 :=
    (Polynomial.aeval (reesTau 𝒜) : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 1).toRingHom with hφ
  let s : Set (weightedReesAdjoin 𝒜 1) :=
    {g | RingHom.Smooth (R := Polynomial k) (S := Localization.Away g)
      ((algebraMap (weightedReesAdjoin 𝒜 1) (Localization.Away g)).comp φ)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
    have hmp : m.IsPrime := hm.isPrime
    by_cases hτ : reesTau 𝒜 ∈ m
    · have hq : fixedIdeal 𝒜 ≤ Ideal.comap (reesC 𝒜) m := by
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
      obtain ⟨ψ, hψτ, -, hψ⟩ := weightedReesEtaleOverMonomial.{u, 0} k B r (awayPiece 𝒜 hh0)
        (Fin n) w hfB hIB hEt
      have hψs : ψ.toRingHom.Smooth := by
        let : Algebra (MvPolynomial (Option (Fin n)) k) (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) :=
          ψ.toRingHom.toAlgebra
        have hEt' : Algebra.Etale (MvPolynomial (Option (Fin n)) k)
            (weightedReesAdjoin (awayPiece 𝒜 hh0) 1) := hψ
        exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
      let θ' : weightedReesAdjoin 𝒜 1 →ₐ[k] weightedReesAdjoin (awayPiece 𝒜 hh0) 1 :=
        ((laurentAway k h).comp (weightedReesAdjoin 𝒜 1).val).codRestrict _
          fun x => laurentAway_mem 𝒜 hh0 x.2
      have hθ' : ∀ x, ((θ' x : weightedReesAdjoin (awayPiece 𝒜 hh0) 1) :
          (Localization.Away h)[T;T⁻¹]) = laurentAway k h x := fun _ => rfl
      have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈ awayPiece 𝒜 hh0 0 :=
        (awayPiece_iff 𝒜 hh0).mpr ⟨1, 1, SetLike.GradedOne.one_mem, by
          rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
      have hcomp : θ'.toRingHom.comp φ =
          ψ.toRingHom.comp (((MvPolynomial.optionEquivRight k (Fin n)).symm :
            MvPolynomial (Fin n) (Polynomial k) →+* MvPolynomial (Option (Fin n)) k).comp
              (MvPolynomial.C : Polynomial k →+* _)) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · have e1 : (MvPolynomial.optionEquivRight k (Fin n)).symm
              (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
            rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivRight_C]
          simp only [hφ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.aeval_C, AlgHom.commutes, e1]
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        · have e1 : (MvPolynomial.optionEquivRight k (Fin n)).symm
              (MvPolynomial.C Polynomial.X) = MvPolynomial.X none := by
            rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivRight_X_none]
          simp only [hφ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.aeval_X, e1]
          apply Subtype.ext
          rw [hψτ, hθ']
          change laurentAway k h (T (-((1 : ℕ) : ℤ))) = _
          rw [laurentAway_T]
          simp
      have hmem : reesC 𝒜 h ∈ s := by
        refine smooth_comp_away_of_localization φ θ'.toRingHom
          (reesC 𝒜 h) ?_ ?_ ?_ ?_
        · refine IsUnit.of_mul_eq_one ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h),
            C_zero_mem_rees _ 1 hinv⟩ (Subtype.ext ?_)
          change laurentAway k h (C h) *
            C (IsLocalization.Away.invSelf (S := Localization.Away h) h) = 1
          rw [laurentAway_C, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        · rintro ⟨z, hz⟩
          obtain ⟨n, x, hx, e⟩ := rees_away_le_awayZ (k := k) 𝒜 hh0 hz
          refine ⟨n, ⟨x, hx⟩, Subtype.ext ?_⟩
          change z * (laurentAway k h (C h)) ^ n = laurentAway k h x
          rw [laurentAway_C]
          exact e
        · intro x hx
          have hx' : laurentAway k h (x : A[T;T⁻¹]) = 0 := by
            rw [← hθ']
            exact congrArg Subtype.val hx
          obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero hx'
          exact ⟨N, Subtype.ext hN⟩
        · rw [hcomp]
          exact (smooth_X_none k (Fin n)).comp hψs
      exact hhq (hsm (Ideal.subset_span hmem))
    · have hmem : reesTau 𝒜 ∈ s := by
        refine smooth_comp_away_of_localization φ
          ((weightedReesAdjoin 𝒜 1).val : weightedReesAdjoin 𝒜 1 →+* A[T;T⁻¹])
          (reesTau 𝒜) (isUnit_T _) ?_ ?_ ?_
        · intro z
          obtain ⟨n, hn⟩ := exists_mul_T_mem 𝒜 z
          refine ⟨n, ⟨_, hn⟩, ?_⟩
          change z * (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ n = z * T (-(n : ℤ))
          rw [T_pow]; simp
        · intro x hx
          exact ⟨0, by rw [pow_zero, one_mul]; exact Subtype.ext hx⟩
        · convert smooth_aeval_T_neg k A using 1
          refine Polynomial.ringHom_ext (fun c => ?_) ?_
          · simp [hφ]
          · simp [hφ, reesTau]
      exact hτ (hsm (Ideal.subset_span hmem))
  exact RingHom.Smooth.ofLocalizationSpanTarget φ s hs (fun g => g.2)

/-- `A′` is formally smooth over `k[τ]`, `τ = T⁻¹`. -/
theorem reesFormallySmoothOverTau (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] (r : ℕ) [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    (hA : Algebra.Smooth k A) (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1)) :
    (Polynomial.aeval τ : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 1).toRingHom.FormallySmooth := by
  have e : τ = reesTau 𝒜 := Subtype.ext (by rw [hτ]; rfl)
  rw [e]
  exact (reesSmoothOverTau k A r 𝒜 hA).formallySmooth

end QHKernels.RationalOmega4

end
