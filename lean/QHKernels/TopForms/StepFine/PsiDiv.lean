module

/-
TopForms/StepFine/PsiDiv.lean — the forms `ψτ η = η ∧ dτ` are divisible by `τ` in
`⋀^{d+1} Ω_{A′/k}` (`reesOmegaPsiDivisible : ReesOmegaPsiDivisible` of HIffFine.lean), the half
of Lemma K-ω (`ψ(Ω^d_A) ⊆ (Ω^{d+1}_{A′})_0`) that `Spec.ReesOmegaPsiDegreeZero` does not state.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  Local on `Spec A` (the ideal of the `a` with `a ψτ η ∈ τ M′`):
* at a prime not containing the ideal of the fixed locus: `a = W τ`, so `a ψτ η = τ (W ψτ η)`;
* at a prime containing it: `h`, `f_i` from `linearisation`, `B = A_h`; in `⋀ Ω_{B′}` the form
  `ψτ η` is a multiple of `df_1 ∧ … ∧ df_d ∧ dτ`, some `f_i` has non-zero weight
  (`fixedIdeal ≠ ⊥`, `A` a domain), `f_i = W τ`, `d f_i = τ dW + W dτ`, and the form is `τ` times
  the one with `dW` in place of `d f_i`.  No assumption on the characteristic.
-/
public import QHKernels.TopForms.StepFine.HIffFine
public import QHKernels.TopForms.StepRoot.StepKPsi

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3
  QHKernels.RationalOmega4

universe u v

/-- An alternating map on a family with `v i = τ m + W v j`, `i ≠ j`. -/
theorem alt_div {S : Type*} [CommRing S] {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[S] N) (v : Fin n → M)
    {i j : Fin n} (hij : i ≠ j) (τ W : S) (m : M) (h : v i = τ • m + W • v j) :
    f v = τ • f (Function.update v i m) := by
  conv_lhs => rw [← Function.update_eq_self i v, h]
  rw [f.map_update_add, f.map_update_smul, f.map_update_smul, f.map_update_self _ hij, smul_zero,
    add_zero]

/-- `topLoc` is surjective up to powers of `x`. -/
theorem topLoc_surj (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (T : Type*) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (x : S) [IsLocalization.Away x T] (d : ℕ) (y' : ⋀[T]^d Ω[T⁄k]) :
    ∃ (N : ℕ) (y : ⋀[S]^d Ω[S⁄k]), topLoc k S T x d y = algebraMap S T x ^ N • y' := by
  obtain ⟨⟨m, ⟨_, N, rfl⟩⟩, hN⟩ := IsLocalizedModule.surj (Submonoid.powers x)
    (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1) ((topLocEquiv k S T x d).symm y')
  refine ⟨N, m, ?_⟩
  have h1 : TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1 m =
      x ^ N • (topLocEquiv k S T x d).symm y' := hN.symm
  rw [topLoc_apply]
  change topLocEquiv k S T x d (TensorProduct.mk S T (⋀[S]^d Ω[S⁄k]) 1 m) = _
  rw [h1, ← algebraMap_smul T, map_smul, LinearEquiv.apply_symm_apply, map_pow]

/-- The step at a prime containing the ideal of the fixed locus. -/
theorem psi_div_fixed_prime {k : Type u} [CommRing k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    (hfix : fixedIdeal 𝒜 ≠ ⊥)
    {h : A} (hh : h ∈ 𝒜 0) (hh0 : h ≠ 0) (N : ℕ) (w : Fin N → ZMod r)
    (f : Fin N → A) (hf : ∀ i, f i ∈ 𝒜 (w i))
    (hét : ((algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom).Etale)
    (hIh : Ideal.map (algebraMap A (Localization.Away h)) (fixedIdeal 𝒜) =
      Ideal.span (Set.range fun i : {i // w i ≠ 0} => algebraMap A (Localization.Away h) (f i)))
    (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1))
    (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) (η : ⋀[A]^d Ω[A⁄k]) :
    ∃ (m : ℕ) (y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]),
      τ • y = reesC 𝒜 h ^ m • reesPsi 𝒜 τ d η := by
  classical
  let ρ : MvPolynomial (Fin N) k →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom
  let : Algebra (MvPolynomial (Fin N) k) (Localization.Away h) := ρ.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin N) k) (Localization.Away h) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap k (Localization.Away h) x =
        algebraMap A (Localization.Away h) (MvPolynomial.aeval f (algebraMap k _ x))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hX : ∀ i, algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i) =
      algebraMap A (Localization.Away h) (f i) := fun i => by
    change algebraMap A (Localization.Away h) (MvPolynomial.aeval f (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  have hE : Algebra.Etale (MvPolynomial (Fin N) k) (Localization.Away h) := hét
  have hf' : ∀ i, algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i) ∈
      awayPiece 𝒜 hh (w i) := fun i => by
    rw [hX]
    exact algebraMap_mem_awayPiece 𝒜 hh (hf i)
  have hI' : fixedIdeal (awayPiece 𝒜 hh) = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i)) := by
    rw [fixedIdeal_awayPiece, hIh]
    simp only [hX]
  have hinjAB : Function.Injective (algebraMap A (Localization.Away h)) :=
    IsLocalization.injective (Localization.Away h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh0))
  have hntB : Nontrivial (Localization.Away h) := hinjAB.nontrivial
  -- some coordinate has non-zero weight
  obtain ⟨i0, hi0⟩ : ∃ i0, w i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfix
    have hemp : (Set.range fun i : {i // w i ≠ 0} => algebraMap A (Localization.Away h) (f i)) =
        ∅ := by
      rw [Set.range_eq_empty_iff]
      exact ⟨fun i => i.2 (hall i.1)⟩
    rw [hemp, Ideal.span_empty] at hIh
    exact (Ideal.map_eq_bot_iff_of_injective hinjAB).mp hIh
  have hNd : N ≤ d := by
    by_contra hlt
    have hsubL : Subsingleton (LocalizedModule (Submonoid.powers h) (⋀[A]^(d + 1) Ω[A⁄k])) :=
      ⟨fun z z' => by
        induction z using LocalizedModule.induction_on with
        | h m s =>
          induction z' using LocalizedModule.induction_on with
          | h m' s' => rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
              LocalizedModule.zero_mk]⟩
    have hsubB : Subsingleton (⋀[Localization.Away h]^(d + 1) Ω[Localization.Away h⁄k]) :=
      (topAwayEquiv k A h (d + 1)).symm.injective.subsingleton
    have := (extPow_subsingleton_iff (etaleBasis k (Fin N) (Localization.Away h)) (d + 1)).mp hsubB
    omega
  let : Algebra (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) :=
    (reesAwayHom 𝒜 hh).toRingHom.toAlgebra
  have : IsScalarTower k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) :=
    IsScalarTower.of_algebraMap_eq fun x => ((reesAwayHom 𝒜 hh).commutes x).symm
  have : IsLocalization.Away (reesC 𝒜 h) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) :=
    reesAway_isLocalization 𝒜 hh
  have hθ : ∀ x : weightedReesAdjoin 𝒜 1,
      ((algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) x :
        weightedReesAdjoin (awayPiece 𝒜 hh) 1) : (Localization.Away h)[T;T⁻¹]) =
        laurentAway k h x := fun _ => rfl
  have hθC : ∀ a : A, algebraMap (weightedReesAdjoin 𝒜 1)
      (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 a) =
        reesC (awayPiece 𝒜 hh) (algebraMap A (Localization.Away h) a) := fun a =>
    Subtype.ext (by rw [hθ, reesC_coe, reesC_coe, laurentAway_C])
  rcases Nat.lt_or_ge N d with hlt | hge
  · -- the module over `(A_h)′` is zero
    obtain ⟨ψ, hψτ, hψY, -⟩ :=
      weightedReesEtaleOverMonomial k (Localization.Away h) r (awayPiece 𝒜 hh) (Fin N) w hf' hI' hE
    obtain ⟨b, -, -, -⟩ := exists_rees_basis (awayPiece 𝒜 hh) w hf' hI' hE ψ hψτ hψY
    have hsub : Subsingleton (⋀[weightedReesAdjoin (awayPiece 𝒜 hh) 1]^(d + 1)
        Ω[weightedReesAdjoin (awayPiece 𝒜 hh) 1⁄k]) := by
      rcases subsingleton_or_nontrivial (weightedReesAdjoin (awayPiece 𝒜 hh) 1) with h' | h'
      · exact Module.subsingleton (weightedReesAdjoin (awayPiece 𝒜 hh) 1) _
      · exact (extPow_subsingleton_iff b (d + 1)).mpr (by omega)
    obtain ⟨M, hM⟩ := topLoc_eq_zero k (weightedReesAdjoin 𝒜 1)
      (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h) (d + 1) (y := reesPsi 𝒜 τ d η)
      (Subsingleton.elim _ _)
    exact ⟨M, 0, by rw [smul_zero, hM]⟩
  · obtain rfl : d = N := le_antisymm hge hNd
    set τB : weightedReesAdjoin (awayPiece 𝒜 hh) 1 :=
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) τ with hτBdef
    have hτB : (τB : (Localization.Away h)[T;T⁻¹]) = T (-1) := by
      rw [hτBdef, hθ, hτ, laurentAway_T]
    let cB : Fin d → weightedReesAdjoin (awayPiece 𝒜 hh) 1 := fun i =>
      reesC (awayPiece 𝒜 hh)
        (algebraMap (MvPolynomial (Fin d) k) (Localization.Away h) (MvPolynomial.X i))
    obtain ⟨aB, haB⟩ := exists_topLoc_reesPsi_eq 𝒜 (awayPiece 𝒜 hh) h hθC τ η
    obtain ⟨W, -, hWτ⟩ := exists_unit_elem (awayPiece 𝒜 hh) τB hτB hi0 (hf' i0)
    have hdiv := alt_div (exteriorPower.ιMulti (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (d + 1))
      (fun j => D k (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (Fin.lastCases τB cB j))
      (i := Fin.castSucc i0) (j := Fin.last d) (Fin.castSucc_lt_last i0).ne τB W
      (D k _ W) (by
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        change D k _ (reesC (awayPiece 𝒜 hh) _) = _
        rw [← hWτ, Derivation.leibniz, add_comm])
    rw [hdiv, smul_comm] at haB
    obtain ⟨M, y0, hy0⟩ := topLoc_surj k (weightedReesAdjoin 𝒜 1)
      (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h) (d + 1)
      (reesC (awayPiece 𝒜 hh) aB • exteriorPower.ιMulti (weightedReesAdjoin (awayPiece 𝒜 hh) 1)
        (d + 1) (Function.update (fun j => D k (weightedReesAdjoin (awayPiece 𝒜 hh) 1)
          (Fin.lastCases τB cB j)) (Fin.castSucc i0) (D k _ W)))
    have h0 : topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1)
        (reesC 𝒜 h) (d + 1) (reesC 𝒜 h ^ M • reesPsi 𝒜 τ d η - τ • y0) = 0 := by
      rw [map_sub, topLoc_smul, topLoc_smul, haB, hy0, map_pow, smul_comm, sub_self]
    obtain ⟨M', hM'⟩ := topLoc_eq_zero k _ _ _ _ h0
    refine ⟨M' + M, reesC 𝒜 h ^ M' • y0, ?_⟩
    rw [smul_sub, sub_eq_zero] at hM'
    rw [pow_add, mul_smul, hM', smul_comm]

/-- The `a ∈ A` with `a ψτ η ∈ τ M′`. -/
def divIdeal {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
    (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] (τ : weightedReesAdjoin 𝒜 1) {d : ℕ}
    (z : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]) : Ideal A where
  carrier := {a | ∃ y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k],
    τ • y = reesC 𝒜 a • z}
  add_mem' := by
    rintro a1 a2 ⟨y1, h1⟩ ⟨y2, h2⟩
    exact ⟨y1 + y2, by rw [smul_add, h1, h2, map_add, add_smul]⟩
  zero_mem' := ⟨0, by rw [smul_zero, map_zero, zero_smul]⟩
  smul_mem' := by
    rintro c a ⟨y, h⟩
    exact ⟨reesC 𝒜 c • y, by rw [smul_comm, h, smul_eq_mul, map_mul, mul_smul]⟩

/-- Divisibility of `ψτ η` by `τ`, for a `ZMod r`-grading. -/
theorem psi_divisible {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    (hsm : Algebra.Smooth k A) (hfix : fixedIdeal 𝒜 ≠ ⊥)
    (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1))
    (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) (η : ⋀[A]^d Ω[A⁄k]) :
    ∃ y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k],
      τ • y = reesPsi 𝒜 τ d η := by
  have htop : divIdeal 𝒜 τ (reesPsi 𝒜 τ d η) = ⊤ := by
    refine ideal_eq_top_of_local _ fun q hq => ?_
    by_cases hIq : fixedIdeal 𝒜 ≤ q
    · obtain ⟨h, hh, hhq, N, w, f, hf, hét, hIh⟩ := linearisation.{u} k A r 𝒜 hsm q hq hIq
      have hh0 : h ≠ 0 := fun h0 => hhq (h0 ▸ q.zero_mem)
      obtain ⟨m, y, e⟩ := psi_div_fixed_prime 𝒜 hfix hh hh0 N w f hf hét hIh τ hτ d hd η
      exact ⟨h, hhq, m, y, by rw [map_pow]; exact e⟩
    · obtain ⟨a, ⟨c, hc, ha⟩, haq⟩ : ∃ a ∈ {a | ∃ c : ZMod r, c ≠ 0 ∧ a ∈ 𝒜 c}, a ∉ q := by
        by_contra hall
        push Not at hall
        exact hIq (Ideal.span_le.mpr hall)
      obtain ⟨W, -, hWτ⟩ := exists_unit_elem 𝒜 τ hτ hc ha
      exact ⟨a, haq, 1, W • reesPsi 𝒜 τ d η, by rw [pow_one, ← mul_smul, mul_comm, hWτ]⟩
  obtain ⟨y, e⟩ := (htop ▸ Submodule.mem_top : (1 : A) ∈ divIdeal 𝒜 τ (reesPsi 𝒜 τ d η))
  rw [map_one, one_smul] at e
  exact ⟨y, e⟩

/-- The forms `ψτ η` are divisible by `τ`. -/
theorem reesOmegaPsiDivisible : ReesOmegaPsiDivisible.{u, v} := by
  intro k _ A _ _ _ ι _ _ 𝒜 _ r _ ω _ hsm hfix τ inc hτ hinc d hd a b
  let := stepCoarseGradedAlgebra 𝒜 ω
  obtain rfl : inc = reesC (stepCoarse 𝒜 ω) := RingHom.ext fun a => Subtype.ext (hinc a)
  obtain ⟨y, e⟩ := psi_divisible (stepCoarse 𝒜 ω) hsm hfix τ hτ d hd
    (a • exteriorPower.ιMulti A d (fun j => D k A (b j)))
  exact ⟨y, e.trans (reesPsi_smul_ιMulti (stepCoarse 𝒜 ω) τ d a b)⟩

end QHKernels.RationalOmega5

end
