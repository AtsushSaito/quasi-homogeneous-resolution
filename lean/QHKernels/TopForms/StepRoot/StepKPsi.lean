module

/-
TopForms/StepRoot/StepKPsi.lean — Lemma K-ω of docs/notes-ja/rationality-route-c-2026-12-10.md §5.3,
the map `ψ = (·) ∧ dτ/τ`: target `reesOmegaPsiDegreeZero` (`Spec.ReesOmegaPsiDegreeZero` of
Spec/RationalOmega3Step.lean, exactly as stated there).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

`ψτ`, its formula and its injectivity: StepKPsiEuler.lean.  The characterisation of the
`t`-degree `0` is local on `Spec A` (two ideals of `A`):
* at a prime not containing the ideal of the fixed locus: StepKPsiUnit.lean;
* at a prime containing it (`psi_fixed_prime`): `h`, `f_i` from `linearisation`, `B = A_h`,
  `⋀ Ω_{(A_h)′}` is the localisation of `⋀ Ω_{A′}` (StepKTop.lean), and the local model
  `reesOmegaLocalDegreeZero`; for `d > N` the module over `(A_h)′` is zero.
Not used: `2 ≤ r`, `fixedIdeal 𝒜 ≠ ⊥`.
-/
public import QHKernels.TopForms.StepRoot.StepKPsiUnit
public import QHKernels.TopForms.StepRoot.StepKRees
public import QHKernels.TopForms.ProjStart.StepLocalPsi

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalOmega3

universe u

theorem ideal_eq_top_of_local {A : Type*} [CommRing A] (𝔞 : Ideal A)
    (h : ∀ q : Ideal A, q.IsPrime → ∃ u ∉ q, ∃ m : ℕ, u ^ m ∈ 𝔞) : 𝔞 = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔞 hne
  obtain ⟨u, hu, m, hm⟩ := h M hM.isPrime
  exact hu (hM.isPrime.mem_of_pow_mem m (hle hm))

theorem smul_chain {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M] [Module S M]
    (c p g : S) (Θ Z : M) (hc : c = p * g) (hZ : Z = g • Θ) : c • Θ = p • Z := by
  rw [hc, mul_smul, hZ]

section Descend

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
  {T : Type*} [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  {x : S} [IsLocalization.Away x T] {d : ℕ}

theorem topLoc_descend {y z : ⋀[S]^d Ω[S⁄k]} (M : ℕ)
    (h : topLoc k S T x d y = algebraMap S T x ^ M • topLoc k S T x d z) :
    ∃ M' : ℕ, x ^ M' • y = x ^ (M' + M) • z := by
  have h0 : topLoc k S T x d (y - x ^ M • z) = 0 := by
    rw [map_sub, topLoc_smul, map_pow, h, sub_self]
  obtain ⟨N, hN⟩ := topLoc_eq_zero k S T x d h0
  refine ⟨N, ?_⟩
  rw [smul_sub, sub_eq_zero] at hN
  rw [hN, ← mul_smul, ← pow_add]

end Descend

/-- In the étale local model with `N = d`: `dβ_1 ∧ … ∧ dβ_d ∧ dτ = δ · df_1 ∧ … ∧ df_d ∧ dτ`,
`δ` the coefficient of `dβ_1 ∧ … ∧ dβ_d` on `df_1 ∧ … ∧ df_d`. -/
theorem model_psi_eq {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {r : ℕ}
    (ℬ : ZMod r → Submodule k B) [GradedAlgebra ℬ] {d : ℕ}
    [Algebra (MvPolynomial (Fin d) k) B] [IsScalarTower k (MvPolynomial (Fin d) k) B]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) k) B]
    (τB : weightedReesAdjoin ℬ 1) (β : Fin d → B) :
    reesPsi ℬ τB d (exteriorPower.ιMulti B d (fun j => D k B (β j))) =
      reesC ℬ (topCoeff (etaleBasis k (Fin d) B)
          (exteriorPower.ιMulti B d (fun j => D k B (β j)))) •
        exteriorPower.ιMulti (weightedReesAdjoin ℬ 1) (d + 1) (fun j =>
          D k (weightedReesAdjoin ℬ 1) (Fin.lastCases τB (fun i =>
            reesC ℬ (algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X i))) j)) := by
  have e1 := eq_topCoeff_smul (etaleBasis k (Fin d) B)
    (exteriorPower.ιMulti B d (fun j => D k B (β j)))
  have e2 : topForm (etaleBasis k (Fin d) B) = exteriorPower.ιMulti B d
      (fun j => D k B (algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X j))) := by
    rw [topForm]
    simp only [etaleBasis_apply]
  rw [e2] at e1
  conv_lhs => rw [e1]
  exact reesPsi_smul_ιMulti ℬ τB d _ _

theorem reesPsi_ιMulti {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
    (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] (τ : weightedReesAdjoin 𝒜 1) (d : ℕ)
    (b : Fin d → A) :
    reesPsi 𝒜 τ d (exteriorPower.ιMulti A d (fun j => D k A (b j))) =
      exteriorPower.ιMulti (weightedReesAdjoin 𝒜 1) (d + 1) (fun j =>
        D k (weightedReesAdjoin 𝒜 1) (Fin.lastCases τ (fun i => reesC 𝒜 (b i)) j)) := by
  have h := reesPsi_smul_ιMulti 𝒜 τ d 1 b
  rw [one_smul, map_one] at h
  exact h.trans (one_smul (weightedReesAdjoin 𝒜 1) _)

section Loc

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
  (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
  {B : Type u} [CommRing B] [Algebra k B] (ℬ : ZMod r → Submodule k B) [GradedAlgebra ℬ]
  [Algebra A B] (h : A)
  [Algebra (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1)]
  [IsScalarTower k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1)]
  [IsLocalization.Away (reesC 𝒜 h) (weightedReesAdjoin ℬ 1)]
  (hθC : ∀ a : A, algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 a) =
    reesC ℬ (algebraMap A B a))
  (τ : weightedReesAdjoin 𝒜 1) {d : ℕ}

include hθC in
/-- `topLoc ∘ ψτ` on generators. -/
theorem topLoc_reesPsi (a0 : A) (b : Fin d → A) :
    topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) (d + 1)
        (reesPsi 𝒜 τ d (a0 • exteriorPower.ιMulti A d (fun j => D k A (b j)))) =
      reesC ℬ (algebraMap A B a0) •
        reesPsi ℬ (algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) τ) d
          (exteriorPower.ιMulti B d (fun j => D k B (algebraMap A B (b j)))) := by
  rw [reesPsi_smul_ιMulti, topLoc_smul_ιMulti, hθC, reesPsi_ιMulti]
  congr 2
  funext j
  congr 1
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
  · simp only [Fin.lastCases_castSucc]
    exact hθC _

variable [Algebra (MvPolynomial (Fin d) k) B] [IsScalarTower k (MvPolynomial (Fin d) k) B]
  [Algebra.FormallyEtale (MvPolynomial (Fin d) k) B]

include hθC in
/-- In the local model with `N = d`, `topLoc (ψτ η)` is a multiple of `df ∧ dτ` by an element
of `B`. -/
theorem exists_topLoc_reesPsi_eq (η : ⋀[A]^d Ω[A⁄k]) :
    ∃ aB : B, topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) (d + 1)
        (reesPsi 𝒜 τ d η) =
      reesC ℬ aB • exteriorPower.ιMulti (weightedReesAdjoin ℬ 1) (d + 1) (fun j =>
        D k (weightedReesAdjoin ℬ 1)
          (Fin.lastCases (algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) τ)
            (fun i => reesC ℬ (algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X i))) j)) := by
  induction η using top_induction k d with
  | h0 => exact ⟨0, by rw [map_zero, map_zero, map_zero, zero_smul]⟩
  | hadd x1 x2 h1 h2 =>
    obtain ⟨a1, h1⟩ := h1
    obtain ⟨a2, h2⟩ := h2
    exact ⟨a1 + a2, by rw [map_add, map_add, h1, h2, map_add, add_smul]⟩
  | hgen a0 b =>
    refine ⟨algebraMap A B a0 * topCoeff (etaleBasis k (Fin d) B)
      (exteriorPower.ιMulti B d (fun j => D k B (algebraMap A B (b j)))), ?_⟩
    rw [topLoc_reesPsi 𝒜 ℬ h hθC, model_psi_eq, ← mul_smul, ← map_mul]

omit [IsScalarTower k (MvPolynomial (Fin d) k) B]
  [Algebra.FormallyEtale (MvPolynomial (Fin d) k) B] in
include hθC in
/-- The forward step in the local model, from the conclusion of the local model. -/
theorem psi_forward_core (y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k])
    (aB : B)
    (hgeq : algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) τ •
        topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) (d + 1) y =
      reesC ℬ aB • exteriorPower.ιMulti (weightedReesAdjoin ℬ 1) (d + 1) (fun j =>
        D k (weightedReesAdjoin ℬ 1)
          (Fin.lastCases (algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) τ)
            (fun i => reesC ℬ (algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X i))) j)))
    (a0 : A) (M : ℕ) (e0 : aB * algebraMap A B h ^ M = algebraMap A B a0) (f : Fin d → A)
    (hX : ∀ i, algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X i) = algebraMap A B (f i)) :
    τ • y ∈ psiSub 𝒜 τ h d := by
  have hfX : (fun j => D k B (algebraMap A B (f j))) =
      fun j => D k B (algebraMap (MvPolynomial (Fin d) k) B (MvPolynomial.X j)) := by
    funext j
    rw [hX]
  have hT := topLoc_reesPsi 𝒜 ℬ h hθC τ a0 f
  rw [hfX, reesPsi_ιMulti] at hT
  have hc : reesC ℬ (algebraMap A B a0) =
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) ^ M *
        reesC ℬ aB := by
    rw [hθC, ← map_pow, ← map_mul, ← e0, mul_comm]
  have hT2 : topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) (d + 1)
        (reesPsi 𝒜 τ d (a0 • exteriorPower.ιMulti A d (fun j => D k A (f j)))) =
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) ^ M •
        topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin ℬ 1) (reesC 𝒜 h) (d + 1)
          (τ • y) := by
    rw [hT, topLoc_smul, hgeq, hc, mul_smul]
  obtain ⟨M', hM'⟩ := topLoc_descend M hT2
  refine (mem_psiSub 𝒜 τ h).mpr ⟨M' + M, h ^ M' • (a0 • exteriorPower.ιMulti A d
    (fun j => D k A (f j))), ?_⟩
  rw [← hM', reesPsi_smul 𝒜 τ d (h ^ M'), map_pow]

end Loc

/-- The step at a prime containing the ideal of the fixed locus. -/
theorem psi_fixed_prime {k : Type u} [CommRing k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    {h : A} (hh : h ∈ 𝒜 0) (hh0 : h ≠ 0) (N : ℕ) (w : Fin N → ZMod r)
    (f : Fin N → A) (hf : ∀ i, f i ∈ 𝒜 (w i))
    (hét : ((algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom).Etale)
    (hIh : Ideal.map (algebraMap A (Localization.Away h)) (fixedIdeal 𝒜) =
      Ideal.span (Set.range fun i : {i // w i ≠ 0} => algebraMap A (Localization.Away h) (f i)))
    (τ : weightedReesAdjoin 𝒜 1) (hτ : (τ : A[T;T⁻¹]) = T (-1))
    (d : ℕ) (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k]))
    (y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]) :
    (y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0 → τ • y ∈ psiSub 𝒜 τ h d) ∧
    ((∃ η, τ • y = reesPsi 𝒜 τ d η) →
      ∃ m : ℕ, reesC 𝒜 h ^ m • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0) := by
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
  have hh' : reesC 𝒜 h ∈ reesTPiece 𝒜 1 0 := reesC_mem 𝒜 h
  have hhpow : ∀ (M : ℕ) {z : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k]},
      z ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0 →
      reesC 𝒜 h ^ M • z ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0 := fun M z hz =>
    mem_of_deg_eq (RationalOmega2.kaehlerTopPieceSmul k (weightedReesAdjoin 𝒜 1) ℤ
      (AddSubgroup (weightedReesAdjoin 𝒜 1)) (reesTPiece 𝒜 1) (d + 1) (M * 0) 0 _
      (pow_mem_reesTPiece 𝒜 hh' M) z hz) (by ring)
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
      (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h) (d + 1) (y := y)
      (Subsingleton.elim _ _)
    refine ⟨fun _ => (mem_psiSub 𝒜 τ h).mpr ⟨M, 0, ?_⟩, fun _ => ⟨M, ?_⟩⟩
    · rw [map_zero, smul_comm, hM, smul_zero]
    · rw [hM]
      exact zero_mem _
  · obtain rfl : d = N := le_antisymm hge hNd
    have h𝒮 : ∀ n, ∀ z ∈ reesTPiece 𝒜 1 n,
        algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) z ∈
          reesTPiece (awayPiece 𝒜 hh) 1 n := fun n z hz => by
      obtain ⟨a₀, e⟩ := (mem_reesTPiece 𝒜).mp hz
      exact (mem_reesTPiece _).mpr ⟨algebraMap A (Localization.Away h) a₀, by
        rw [hθ, e, laurentAway_C_mul_T]⟩
    have hl : ∀ n, ∀ b' ∈ reesTPiece (awayPiece 𝒜 hh) 1 n,
        ∃ (M : ℕ) (b : weightedReesAdjoin 𝒜 1), b ∈ reesTPiece 𝒜 1 n ∧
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
    -- the local model
    set τB : weightedReesAdjoin (awayPiece 𝒜 hh) 1 :=
      algebraMap (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) τ with hτBdef
    have hτB : (τB : (Localization.Away h)[T;T⁻¹]) = T (-1) := by
      rw [hτBdef, hθ, hτ, laurentAway_T]
    let cB : Fin d → weightedReesAdjoin (awayPiece 𝒜 hh) 1 := fun i =>
      reesC (awayPiece 𝒜 hh)
        (algebraMap (MvPolynomial (Fin d) k) (Localization.Away h) (MvPolynomial.X i))
    have hmodel := reesOmegaLocalDegreeZero.{u} k (Localization.Away h) r (awayPiece 𝒜 hh) d w
      hf' hI' hE τB cB hτB (fun i => rfl)
      (topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h)
        (d + 1) y)
    have hF1 : topLoc k (weightedReesAdjoin 𝒜 1) (weightedReesAdjoin (awayPiece 𝒜 hh) 1)
        (reesC 𝒜 h) (d + 1) (τ • y) = τB • topLoc k (weightedReesAdjoin 𝒜 1)
          (weightedReesAdjoin (awayPiece 𝒜 hh) 1) (reesC 𝒜 h) (d + 1) y :=
      topLoc_smul k _ _ _ _ τ y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · -- forward
      obtain ⟨g, ⟨aB, hg⟩, hgeq⟩ := hmodel.mp (topLoc_mem_piece h𝒮 hy)
      have hgC : g = reesC (awayPiece 𝒜 hh) aB := Subtype.ext (by rw [hg, reesC_coe])
      obtain ⟨⟨a0, ⟨_, M, rfl⟩⟩, e0⟩ := IsLocalization.surj (Submonoid.powers h) aB
      have e0' : aB * algebraMap A (Localization.Away h) h ^ M =
          algebraMap A (Localization.Away h) a0 := by simpa using e0
      rw [hgC] at hgeq
      exact psi_forward_core 𝒜 (awayPiece 𝒜 hh) h hθC τ y aB hgeq a0 M e0' f hX
    · -- backward
      obtain ⟨η, hη⟩ := hy
      obtain ⟨aB, haB⟩ := exists_topLoc_reesPsi_eq 𝒜 (awayPiece 𝒜 hh) h hθC τ η
      have hmem := hmodel.mpr ⟨reesC (awayPiece 𝒜 hh) aB, ⟨aB, reesC_coe _ aB⟩, by
        rw [← hF1, hη]
        exact haB⟩
      obtain ⟨M, y0, hy0, e⟩ := exists_topLoc_eq hh' hl hmem
      obtain ⟨M', hM'⟩ := topLoc_descend M e
      exact ⟨M' + M, hM' ▸ hhpow M' hy0⟩

section Ideals

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
  (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] (τ : weightedReesAdjoin 𝒜 1) {d : ℕ}
  (y : ⋀[weightedReesAdjoin 𝒜 1]^(d + 1) Ω[weightedReesAdjoin 𝒜 1⁄k])

/-- The `a ∈ A` with `a τ y ∈ ψτ(⋀^d Ω_A)`. -/
def psiIdeal : Ideal A where
  carrier := {a | ∃ η, reesC 𝒜 a • τ • y = reesPsi 𝒜 τ d η}
  add_mem' := by
    rintro a1 a2 ⟨η1, h1⟩ ⟨η2, h2⟩
    exact ⟨η1 + η2, by rw [map_add, add_smul, h1, h2, map_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, zero_smul, map_zero]⟩
  smul_mem' := by
    rintro c a ⟨η, h⟩
    exact ⟨c • η, by rw [smul_eq_mul, map_mul, mul_smul, h, reesPsi_smul]⟩

theorem mem_psiIdeal {a : A} :
    a ∈ psiIdeal 𝒜 τ y ↔ ∃ η, reesC 𝒜 a • τ • y = reesPsi 𝒜 τ d η := Iff.rfl

/-- The `a ∈ A` with `a y` of `t`-degree `0`. -/
def pieceIdeal : Ideal A where
  carrier := {a | reesC 𝒜 a • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0}
  add_mem' := by
    intro a1 a2 h1 h2
    change reesC 𝒜 (a1 + a2) • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0
    rw [map_add, add_smul]
    exact add_mem h1 h2
  zero_mem' := by
    change reesC 𝒜 0 • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0
    rw [map_zero, zero_smul]
    exact zero_mem _
  smul_mem' := by
    intro c a h
    change reesC 𝒜 (c • a) • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0
    rw [smul_eq_mul, map_mul, mul_smul]
    exact mem_of_deg_eq (RationalOmega2.kaehlerTopPieceSmul k (weightedReesAdjoin 𝒜 1) ℤ
      (AddSubgroup (weightedReesAdjoin 𝒜 1)) (reesTPiece 𝒜 1) (d + 1) 0 0 _
      (reesC_mem 𝒜 c) _ h) (by norm_num)

theorem mem_pieceIdeal {a : A} :
    a ∈ pieceIdeal 𝒜 y ↔
      reesC 𝒜 a • y ∈ kaehlerTopPiece k (reesTPiece 𝒜 1) (d + 1) 0 := Iff.rfl

end Ideals

/-- Lemma K-ω, the map `ψ`. -/
theorem reesOmegaPsiDegreeZero : ReesOmegaPsiDegreeZero.{u} := by
  intro k _ A _ _ _ r _ 𝒜 _ _ hsm _ τ ι hτ hι d hd
  obtain rfl : ι = reesC 𝒜 := RingHom.ext fun a => Subtype.ext (hι a)
  have hunit : ∀ q : Ideal A, ¬ fixedIdeal 𝒜 ≤ q →
      ∃ a, a ∉ q ∧ ∃ W : weightedReesAdjoin 𝒜 1, W ∈ reesTPiece 𝒜 1 1 ∧ W * τ = reesC 𝒜 a := by
    intro q hIq
    obtain ⟨a, ⟨c, hc, ha⟩, haq⟩ : ∃ a ∈ {a | ∃ c : ZMod r, c ≠ 0 ∧ a ∈ 𝒜 c}, a ∉ q := by
      by_contra hall
      push Not at hall
      exact hIq (Ideal.span_le.mpr hall)
    exact ⟨a, haq, exists_unit_elem 𝒜 τ hτ hc ha⟩
  refine ⟨reesPsi 𝒜 τ d, fun a b => reesPsi_smul_ιMulti 𝒜 τ d a b, reesPsi_injective 𝒜 τ hτ d,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have htop : psiIdeal 𝒜 τ y = ⊤ := by
      refine ideal_eq_top_of_local _ fun q hq => ?_
      by_cases hIq : fixedIdeal 𝒜 ≤ q
      · obtain ⟨h, hh, hhq, N, w, f, hf, hét, hIh⟩ := linearisation.{u} k A r 𝒜 hsm q hq hIq
        have hh0 : h ≠ 0 := fun h0 => hhq (h0 ▸ q.zero_mem)
        obtain ⟨m, η, e⟩ := (psi_fixed_prime 𝒜 hh hh0 N w f hf hét hIh τ hτ d hd y).1 hy
        exact ⟨h, hhq, m, η, by rw [map_pow]; exact e⟩
      · obtain ⟨a, haq, W, hW, hWτ⟩ := hunit q hIq
        obtain ⟨m, η, e⟩ := unit_forward 𝒜 τ hτ a W hW hWτ d hd hy
        exact ⟨a, haq, m, η, by rw [map_pow]; exact e⟩
    obtain ⟨η, e⟩ := (mem_psiIdeal 𝒜 τ y).mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    rw [map_one, one_smul] at e
    exact ⟨η, e⟩
  · have htop : pieceIdeal 𝒜 y = ⊤ := by
      refine ideal_eq_top_of_local _ fun q hq => ?_
      by_cases hIq : fixedIdeal 𝒜 ≤ q
      · obtain ⟨h, hh, hhq, N, w, f, hf, hét, hIh⟩ := linearisation.{u} k A r 𝒜 hsm q hq hIq
        have hh0 : h ≠ 0 := fun h0 => hhq (h0 ▸ q.zero_mem)
        obtain ⟨m, e⟩ := (psi_fixed_prime 𝒜 hh hh0 N w f hf hét hIh τ hτ d hd y).2 hy
        exact ⟨h, hhq, m, (mem_pieceIdeal 𝒜 y).mpr (by rw [map_pow]; exact e)⟩
      · obtain ⟨a, haq, W, hW, hWτ⟩ := hunit q hIq
        exact ⟨a, haq, 1, (mem_pieceIdeal 𝒜 y).mpr (by
          rw [pow_one]
          exact unit_backward 𝒜 τ hτ a W hW hWτ d hy)⟩
    have h1 := (mem_pieceIdeal 𝒜 y).mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    rw [map_one, one_smul] at h1
    exact h1

end QHKernels.RationalOmega4

end
