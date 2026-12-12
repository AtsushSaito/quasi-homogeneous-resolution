module

/-
TopForms/StepRoot/StepKRees.lean — Lemma K-ω of docs/notes-ja/rationality-route-c-2026-12-10.md
§5.3, exactness: target `reesOmegaCechDegreeZero` (`Spec.ReesOmegaCechDegreeZero` of
Spec/RationalOmega3Step.lean, exactly as stated there).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method (the analogue of Foundations/CechRees/ReesDegreeZero.lean at the level of the localised modules; no
ambient group, the modules may have torsion): local-to-global over the primes `q` of `A`
(`locCechExactOfLocal`).
* `q ⊉ I`: some `a_j ∉ q`, and `a_j = τ^{ω_j} y_j`; the one-element homotopy
  (`exists_cob_pow_full`, StepKUnit.lean).
* `q ⊇ I`: `h`, `f_i` from `linearisation`; `B = A_h`; `(A_h)′` is the localisation of `A′` away
  from `h` (`reesAway_isLocalization`), `⋀ Ω_{(A_h)′}` is the localisation of `⋀ Ω_{A′}`
  (StepKTop.lean), the pieces correspond, and exactness for `B` (`omega_exact_of_local_model`,
  StepKModel.lean) is pulled back (`exists_cob_of_exact`, StepKTransfer.lean).
Not used: `2 ≤ r`, `c j ≠ 0`, `fixedIdeal 𝒜 ≠ ⊥`, and that `k` is a field.
-/
public import QHKernels.TopForms.StepRoot.StepKModel
public import QHKernels.TopForms.StepRoot.StepKUnit
public import QHKernels.TopForms.StepRoot.StepKTransfer
public import QHKernels.TopForms.StepRoot.StepKTop

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3

universe u

/-- "`c` becomes a coboundary inside `G` after multiplication by a power of `u`" (the conclusion
of the local hypothesis of `Spec.LocCechExactOfLocal`), stated for a general module. -/
def CobUpTo {R : Type*} [CommRing R] {J : Type} [LinearOrder J] (x : J → R) (M : Type*)
    [AddCommGroup M] [Module R M] (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)) (p : ℕ)
    (u : R) (c : LocCechCochain x M) : Prop :=
  ∃ (m : ℕ) (b : LocCechCochain x M), (∀ σ, b σ ∈ G σ) ∧
    (∀ σ : Finset J, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD x M b = u ^ m • c

section Away

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] {h : A} (hh : h ∈ 𝒜 0)

/-- `A′ → (A_h)′`. -/
noncomputable def reesAwayHom :
    weightedReesAdjoin 𝒜 1 →ₐ[k] weightedReesAdjoin (awayPiece 𝒜 hh) 1 :=
  ((laurentAway k h).comp (weightedReesAdjoin 𝒜 1).val).codRestrict _
    fun x => laurentAway_mem 𝒜 hh x.2

theorem reesAwayHom_coe (x : weightedReesAdjoin 𝒜 1) :
    ((reesAwayHom 𝒜 hh x : weightedReesAdjoin (awayPiece 𝒜 hh) 1) :
      (Localization.Away h)[T;T⁻¹]) = laurentAway k h x := rfl

/-- S1(7): `(A_h)′` is the localisation of `A′` away from `h`. -/
theorem reesAway_isLocalization :
    letI : Algebra (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) :=
      (reesAwayHom 𝒜 hh).toRingHom.toAlgebra
    IsLocalization.Away (reesC 𝒜 h) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) := by
  let : Algebra (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) :=
    (reesAwayHom 𝒜 hh).toRingHom.toAlgebra
  have hθ : ∀ x : weightedReesAdjoin 𝒜 1,
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) x =
        reesAwayHom 𝒜 hh x := fun _ => rfl
  have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈ awayPiece 𝒜 hh 0 :=
    (awayPiece_iff 𝒜 hh).mpr ⟨1, 1, SetLike.GradedOne.one_mem, by
      rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
  have h1 : IsUnit (reesAwayHom 𝒜 hh (reesC 𝒜 h)) := by
    refine IsUnit.of_mul_eq_one ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h),
      C_zero_mem_rees _ 1 hinv⟩ (Subtype.ext ?_)
    change laurentAway k h (C h) * C (IsLocalization.Away.invSelf (S := Localization.Away h) h) = 1
    rw [laurentAway_C, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [hθ, map_pow]
    exact h1.pow n
  · rintro ⟨z, hz⟩
    obtain ⟨n, x, hx, e⟩ := rees_away_le_awayZ (k := k) 𝒜 hh hz
    refine ⟨(⟨x, hx⟩, ⟨reesC 𝒜 h ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z * laurentAway k h ((reesC 𝒜 h ^ n : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) =
      laurentAway k h x
    rw [SubmonoidClass.coe_pow, reesC_coe, map_pow, laurentAway_C]
    exact e
  · intro x y hxy
    have hx' : laurentAway k h ((x - y : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = 0 := by
      have := congrArg (fun z : weightedReesAdjoin (awayPiece 𝒜 hh) 1 =>
        (z : (Localization.Away h)[T;T⁻¹])) hxy
      simp only [hθ, reesAwayHom_coe] at this
      rw [AddSubgroupClass.coe_sub, map_sub, this, sub_self]
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero hx'
    refine ⟨⟨reesC 𝒜 h ^ N, N, rfl⟩, ?_⟩
    have h0 : reesC 𝒜 h ^ N * (x - y) = 0 := Subtype.ext (by
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, reesC_coe]
      exact hN)
    rw [mul_sub, sub_eq_zero] at h0
    exact h0

end Away

/-- The step at a prime not containing the ideal of the fixed locus. -/
theorem omega_unit_prime_step {k : Type u} [CommRing k] {A : Type u} [CommRing A]
    [Algebra k A] {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    {J : Type} [LinearOrder J] [Fintype J] (c : J → ZMod r) (a : J → A)
    (y : J → weightedReesAdjoin 𝒜 1)
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T ((c j).val : ℤ)) (D : ℕ) (p : ℕ) (j : J)
    (c' : LocCechCochain y (⋀[weightedReesAdjoin 𝒜 1]^D Ω[weightedReesAdjoin 𝒜 1⁄k]))
    (hc' : ∀ σ, c' σ ∈ locCechPiece y _ (kaehlerTopPiece k (reesTPiece 𝒜 1) D)
      (fun j => ((c j).val : ℤ)) 0 σ)
    (hsupp : ∀ σ : Finset J, σ.card ≠ p → c' σ = 0) (hcoc : locCechD y _ c' = 0) :
    CobUpTo y _ (locCechPiece y _ (kaehlerTopPiece k (reesTPiece 𝒜 1) D)
      (fun j => ((c j).val : ℤ)) 0) p (reesC 𝒜 (a j)) c' := by
  have hC := rees_pieceCompat 𝒜 D y a (fun j => ((c j).val : ℤ)) hy
  have hτ : reesTau 𝒜 ∈ reesTPiece 𝒜 1 (-1) :=
    (mem_reesTPiece 𝒜).mpr ⟨1, by simp [reesTau]⟩
  have hτp : reesTau 𝒜 ^ (c j).val ∈ reesTPiece 𝒜 1 (0 - ((c j).val : ℤ)) :=
    mem_of_deg_eq (pow_mem_reesTPiece 𝒜 hτ (c j).val) (by ring)
  obtain ⟨m, b, hb, hbs, hbd⟩ := exists_cob_pow_full hC j hτp c' hc' hsupp hcoc
  have e1 : reesTau 𝒜 ^ (c j).val * y j = reesC 𝒜 (a j) := Subtype.ext (by
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hy, reesC_coe]
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ (c j).val * (C (a j) * T ((c j).val : ℤ)) = C (a j)
    rw [T_pow, mul_left_comm, ← T_add]
    simp)
  rw [e1] at hbd
  exact ⟨m, b, fun σ => piece_cast (hb σ) (by ring), hbs, hbd⟩

/-- The step at a prime containing the ideal of the fixed locus. -/
theorem omega_fixed_prime_step {k : Type u} [CommRing k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    {h : A} (hh : h ∈ 𝒜 0) (hh0 : h ≠ 0) (N : ℕ) (w : Fin N → ZMod r)
    (f : Fin N → A) (hf : ∀ i, f i ∈ 𝒜 (w i))
    (hét : ((algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom).Etale)
    (hIh : Ideal.map (algebraMap A (Localization.Away h)) (fixedIdeal 𝒜) =
      Ideal.span (Set.range fun i : {i // w i ≠ 0} => algebraMap A (Localization.Away h) (f i)))
    {J : Type} [LinearOrder J] [Fintype J] (c : J → ZMod r) (a : J → A)
    (ha : ∀ j, a j ∈ 𝒜 (c j)) (hspan : Ideal.span (Set.range a) = fixedIdeal 𝒜)
    (y : J → weightedReesAdjoin 𝒜 1)
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T ((c j).val : ℤ))
    (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) (p : ℕ)
    (c' : LocCechCochain y (⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]))
    (hc' : ∀ σ, c' σ ∈ locCechPiece y _ (kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1))
      (fun j => ((c j).val : ℤ)) 0 σ)
    (hsupp : ∀ σ : Finset J, σ.card ≠ p → c' σ = 0) (hcoc : locCechD y _ c' = 0) :
    CobUpTo y _ (locCechPiece y _ (kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1))
      (fun j => ((c j).val : ℤ)) 0) p (reesC 𝒜 h) c' := by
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
  -- `N ≤ d`
  have hinjAB : Function.Injective (algebraMap A (Localization.Away h)) :=
    IsLocalization.injective (Localization.Away h)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hh0))
  have hntB : Nontrivial (Localization.Away h) := hinjAB.nontrivial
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
  -- the complex of `(A_h)′`
  let aB : J → Localization.Away h := fun j => algebraMap A (Localization.Away h) (a j)
  have ha' : ∀ j, aB j ∈ awayPiece 𝒜 hh (c j) := fun j => algebraMap_mem_awayPiece 𝒜 hh (ha j)
  have hspan' : Ideal.span (Set.range aB) = fixedIdeal (awayPiece 𝒜 hh) := by
    rw [fixedIdeal_awayPiece, ← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  let yB : J → weightedReesAdjoin (awayPiece 𝒜 hh) 1 := fun j => reesAwayHom 𝒜 hh (y j)
  have hyB : ∀ j, (yB j : (Localization.Away h)[T;T⁻¹]) = C (aB j) * T ((c j).val : ℤ) :=
    fun j => by
      change laurentAway k h (y j) = _
      rw [hy, laurentAway_C_mul_T]
  have hex := omega_exact_of_local_model k (awayPiece 𝒜 hh) w hf' hI' hE c aB ha' hspan' yB hyB
    d hNd 0 (by norm_num) p
  -- transfer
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
  have hC := rees_pieceCompat 𝒜 (d + 1) y a (fun j => ((c j).val : ℤ)) hy
  have hh' : reesC 𝒜 h ∈ reesTPiece 𝒜 1 0 := (mem_reesTPiece 𝒜).mpr ⟨h, by simp [reesC_coe]⟩
  have h𝒮 : ∀ n, ∀ z ∈ reesTPiece 𝒜 1 n,
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) z ∈
        reesTPiece (awayPiece 𝒜 hh) 1 n := fun n z hz => by
    obtain ⟨a₀, e⟩ := (mem_reesTPiece 𝒜).mp hz
    exact (mem_reesTPiece _).mpr ⟨algebraMap A (Localization.Away h) a₀, by
      rw [hθ, e, laurentAway_C_mul_T]⟩
  have hl : ∀ n, ∀ b' ∈ reesTPiece (awayPiece 𝒜 hh) 1 n, ∃ (M : ℕ) (b : weightedReesAdjoin 𝒜 1),
      b ∈ reesTPiece 𝒜 1 n ∧
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) b =
        algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1)
          (reesC 𝒜 h) ^ M * b' := fun n b' hb' => by
    obtain ⟨a', e⟩ := (mem_reesTPiece _).mp hb'
    have hx' : a' ∈ reesI (awayPiece 𝒜 hh) n := by
      rw [mem_reesI, ← e]
      exact b'.2
    obtain ⟨M, x, hx, e2⟩ := exists_pow_mul_of_mem_reesI_away (k := k) 𝒜 hh hx'
    refine ⟨M, ⟨C x * T n, (mem_reesI 𝒜).mp hx⟩, (mem_reesTPiece 𝒜).mpr ⟨x, rfl⟩,
      Subtype.ext ?_⟩
    rw [hθ, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hθ, reesC_coe, laurentAway_C,
      laurentAway_C_mul_T, ← e2, e, map_mul, map_pow]
    ring
  exact exists_cob_of_exact
    (algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1))
    (x := y) (x' := yB) (fun _ => rfl)
    (topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h) (d + 1))
    (topLoc_smul k _ _ _ _) hC hh'
    (fun n m hm => topLoc_mem_piece h𝒮 hm)
    (fun n m' hm' => exists_topLoc_eq hh' hl hm')
    (fun m hm => topLoc_eq_zero k _ _ _ _ hm) hex c' hc' hsupp hcoc

/-- Lemma K-ω, exactness. -/
theorem reesOmegaCechDegreeZero : ReesOmegaCechDegreeZero.{u} := by
  intro k _ A _ _ _ r _ 𝒜 _ _ hsm hI J _ _ c a _ ha hspan y hy d hd p
  have hC := rees_pieceCompat 𝒜 (d + 1) y a (fun j => ((c j).val : ℤ)) hy
  refine locCechExactOfLocal _ J y _ _ A (reesC 𝒜) p (fun a' σ z hz => ?_) fun q hq => ?_
  · have h0 : reesC 𝒜 a' ∈ reesTPiece 𝒜 1 0 := (mem_reesTPiece 𝒜).mpr ⟨a', by simp [reesC_coe]⟩
    exact piece_cast (piece_smul hC h0 hz) (by ring)
  by_cases hIq : fixedIdeal 𝒜 ≤ q
  · obtain ⟨h, hh, hhq, N, w, f, hf, hét, hIh⟩ := linearisation.{u} k A r 𝒜 hsm q hq hIq
    have hh0 : h ≠ 0 := fun h0 => hhq (h0 ▸ q.zero_mem)
    exact ⟨h, hhq, omega_fixed_prime_step 𝒜 hh hh0 N w f hf hét hIh c a ha hspan y hy d hd p⟩
  · have hex : ∃ j, a j ∉ q := by
      by_contra hall
      push Not at hall
      refine hIq (hspan ▸ Ideal.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact hall j
    obtain ⟨j, hj⟩ := hex
    exact ⟨a j, hj, omega_unit_prime_step 𝒜 c a y hy (d + 1) p j⟩

end QHKernels.RationalOmega4

end
