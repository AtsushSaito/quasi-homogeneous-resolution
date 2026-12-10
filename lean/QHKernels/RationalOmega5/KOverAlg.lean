module

/-
RationalOmega5/KOverAlg.lean — the algebra behind `stepKOver` (KOverMain.lean; Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md §5.3–5.5, hypothesis `hK` of the product cover),
for one homogeneous `h ∈ 𝒜 mh` with `ω mh = 0`, `A₁ = A[1/h]` smooth and `⋀^{dd+1} Ω_{A/k}`
killed by powers of `h`.  `A₁″ ⊆ A₁′` are the weighted Rees algebras of `A₁` (weights `r`, `1`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `subsingleton_top_away`: `⋀^{dd+1} Ω_{A₁/k} = 0`.
* `exists_kOverTheta`: the map `Θ = Ψ ∘ topLoc : ⋀^{dd+1} Ω_{B/k} → ⋀^{dd+1} Ω_{A₁′/k}`
  (`topLoc` for the localisation `B → A₁″` of KOverAway.lean, `Ψ` of `reesRootTopFormFine`),
  semilinear over `gΘ : B → A₁′`; its kernel is `hB`-power torsion, it preserves the degrees and
  is onto the pieces of `A₁′` of degree in `stepLattice ω` up to powers of `hB`.
* `kOver_fine_exact`: `Spec.ReesOmegaCechFineZero` applied to `A₁` and the images of the `x β`.
* `kOver_smul_mem`, `kOver_unit_mem`, `kOver_inv_mem`: the pieces of `⋀^d Ω_{A′/k}` are
  compatible with the fine grading of `A′`; the image of `h` in `A₁′` is a homogeneous unit with
  homogeneous inverse.
-/
public import QHKernels.RationalOmega5.KOverAway
public import QHKernels.RationalOmega5.FineRootMain
public import QHKernels.RationalOmega5.KOverTop
public import QHKernels.RationalOmega3.StepAway

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalO
  QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u v

attribute [local instance] stepCoarseGradedAlgebra

/-- Monotonicity of `kaehlerTopPiece` along an additive map of the degrees. -/
theorem kOver_kaehlerTopPiece_le_of_map (k : Type*) [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] {ι ι' : Type*} [AddCommMonoid ι] [AddCommMonoid ι'] {σ σ' : Type*}
    [SetLike σ A] [SetLike σ' A] (𝒜 : ι → σ) (ℬ : ι' → σ') (φ : ι →+ ι')
    (h : ∀ (q : ι) (a : A), a ∈ 𝒜 q → a ∈ ℬ (φ q)) (d : ℕ) (m : ι) :
    kaehlerTopPiece k 𝒜 d m ≤ kaehlerTopPiece k ℬ d (φ m) := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
  exact AddSubgroup.subset_closure ⟨φ q, a, fun j => φ (e j), b, h q a ha,
    fun j => h _ _ (hb j), by rw [← hq, map_add, map_sum], rfl⟩

section Fine

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} (ω : ι →+ ZMod r) (s : ℕ)

/-- `(A′)_p · (⋀^d Ω_{A′/k})_n ⊆ (⋀^d Ω_{A′/k})_{p + n}` for the fine grading. -/
theorem kOver_smul_mem (d : ℕ) (p n : ι × ℤ) (a : weightedReesAdjoin (stepCoarse 𝒜 ω) s)
    (y : ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) s]^d Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) s⁄k])
    (ha : a ∈ reesFinePiece 𝒜 ω s p)
    (hy : y ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω s) d n) :
    a • y ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω s) d (p + n) := by
  have : SetLike.GradedMonoid (reesFinePiece 𝒜 ω s) :=
    { one_mem := one_mem_reesFinePiece 𝒜 ω s
      mul_mem := fun _ _ _ _ ha hb => mul_mem_reesFinePiece 𝒜 ω s ha hb }
  exact RationalOmega2.kaehlerTopPieceSmul k _ (ι × ℤ) _ (reesFinePiece 𝒜 ω s) d p n a ha y hy

end Fine

section Away

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)

omit [NeZero r] in
/-- The image of `h` in `A₁′` is homogeneous of degree `(mh, 0)`. -/
theorem kOver_unit_mem {u : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1}
    (hu : (u : (Localization.Away h)[T;T⁻¹]) = C (algebraMap A (Localization.Away h) h)) :
    u ∈ reesFinePiece (awayPiece 𝒜 hh) ω 1 (mh, 0) :=
  (mem_reesFinePiece (awayPiece 𝒜 hh) ω 1).mpr
    ⟨_, algebraMap_mem_awayPiece 𝒜 hh hh, by rw [hu, T_zero, mul_one]⟩

omit [NeZero r] in
/-- The image of `h` in `A₁′` has an inverse of degree `(-mh, 0)`. -/
theorem kOver_inv_mem (hω : ω mh = 0)
    {u : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1}
    (hu : (u : (Localization.Away h)[T;T⁻¹]) = C (algebraMap A (Localization.Away h) h)) :
    ∃ v ∈ reesFinePiece (awayPiece 𝒜 hh) ω 1 (-mh, 0), u * v = 1 := by
  have hinvm : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈
      awayPiece 𝒜 hh (-mh) :=
    (mem_awayPiece 𝒜 hh).mpr ⟨1, 1, by
      rw [one_smul, neg_add_cancel]; exact SetLike.GradedOne.one_mem, by
      rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
  have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈
      stepCoarse (awayPiece 𝒜 hh) ω 0 :=
    mem_stepCoarse_of_mem (awayPiece 𝒜 hh) ω (m := -mh) (by rw [map_neg, hω, neg_zero]) hinvm
  refine ⟨⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h),
    C_zero_mem_rees _ 1 hinv⟩, (mem_reesFinePiece (awayPiece 𝒜 hh) ω 1).mpr
      ⟨_, hinvm, by rw [T_zero, mul_one]⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rfl

omit [DecidableEq ι] [GradedAlgebra 𝒜] [NeZero r] in
/-- `⋀^{dd+1} Ω_{A₁/k} = 0` if `⋀^{dd+1} Ω_{A/k}` is `h`-power torsion. -/
theorem subsingleton_top_away (h : A) (dd : ℕ)
    (htors : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0) :
    Subsingleton (⋀[Localization.Away h]^(dd + 1) Ω[Localization.Away h⁄k]) := by
  have key : ∀ z : LocalizedModule (Submonoid.powers h) (⋀[A]^(dd + 1) Ω[A⁄k]), z = 0 :=
    fun z => by
      induction z using LocalizedModule.induction_on with
      | h m s =>
        obtain ⟨N, hN⟩ := htors m
        rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
        exact ⟨⟨h ^ N, N, rfl⟩, by
          rw [smul_zero, smul_zero, smul_comm]
          change s • (h ^ N • m) = 0
          rw [hN, smul_zero]⟩
  have hsubL : Subsingleton (LocalizedModule (Submonoid.powers h) (⋀[A]^(dd + 1) Ω[A⁄k])) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact (topAwayEquiv k A h (dd + 1)).symm.injective.subsingleton

/-- `Spec.ReesOmegaCechFineZero` for the localisation `A₁ = A[1/h]` and the images of a family
`x β` generating the homogeneous elements with `ω ≠ 0`. -/
theorem kOver_fine_exact (hfine : Spec.ReesOmegaCechFineZero.{u, v}) [IsDomain A] (hr : 2 ≤ r)
    (hω : ω mh = 0) (h0 : h ≠ 0) (hsm : Algebra.Smooth k (Localization.Away h)) (dd : ℕ)
    (htors : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0)
    {c : ℕ} (x : Fin c → A) (d : Fin c → ι) (hx : ∀ β, x β ∈ 𝒜 (d β))
    (hd : ∀ β, ω (d β) ≠ 0) (hx0 : ∀ β, x β ≠ 0)
    (hgen : ∀ (m : ι) (z : A), z ∈ 𝒜 m → ω m ≠ 0 → z ∈ Ideal.span (Set.range x)) (hc : 0 < c)
    (y' : Fin c → weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1)
    (hy' : ∀ β, (y' β : (Localization.Away h)[T;T⁻¹]) =
      C (algebraMap A (Localization.Away h) (x β)) * T (stepWeight ω (d β))) (p : ℕ) :
    LocCechExactAt y' (⋀[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1]^(dd + 1)
        Ω[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1⁄k])
      (locCechPieceG y' _ (kaehlerTopPiece k (reesFinePiece (awayPiece 𝒜 hh) ω 1) (dd + 1))
        (fun β => (d β, stepWeight ω (d β))) 0) p := by
  have hpow : Submonoid.powers h ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away h) := IsLocalization.isDomain_localization hpow
  have hinjAB : Function.Injective (algebraMap A (Localization.Away h)) :=
    IsLocalization.injective _ hpow
  have hx' : ∀ β, algebraMap A (Localization.Away h) (x β) ∈ awayPiece 𝒜 hh (d β) := fun β =>
    algebraMap_mem_awayPiece 𝒜 hh (hx β)
  have hgen' : ∀ (m : ι) (z : Localization.Away h), z ∈ awayPiece 𝒜 hh m → ω m ≠ 0 →
      z ∈ Ideal.span (Set.range fun β => algebraMap A (Localization.Away h) (x β)) := by
    intro m z hz hm
    obtain ⟨n, a, ha, e⟩ := (mem_awayPiece 𝒜 hh).mp hz
    have h1 : a ∈ Ideal.span (Set.range x) :=
      hgen _ a ha (by rw [map_add, map_nsmul, hω, smul_zero, add_zero]; exact hm)
    have h2 : algebraMap A (Localization.Away h) a ∈
        Ideal.span (Set.range fun β => algebraMap A (Localization.Away h) (x β)) := by
      have h3 := Ideal.mem_map_of_mem (algebraMap A (Localization.Away h)) h1
      rwa [Ideal.map_span, ← Set.range_comp] at h3
    rw [← e] at h2
    exact (Ideal.mul_unit_mem_iff_mem _
      ((IsLocalization.Away.algebraMap_isUnit h).pow n)).mp h2
  have hspan : Ideal.span (Set.range fun β => algebraMap A (Localization.Away h) (x β)) =
      fixedIdeal (stepCoarse (awayPiece 𝒜 hh) ω) :=
    span_range_eq_fixedIdeal_coarse (awayPiece 𝒜 hh) ω _ d hx' hd hgen'
  have hI : fixedIdeal (stepCoarse (awayPiece 𝒜 hh) ω) ≠ ⊥ := by
    intro hbot
    have h1 : algebraMap A (Localization.Away h) (x ⟨0, hc⟩) ∈
        fixedIdeal (stepCoarse (awayPiece 𝒜 hh) ω) :=
      hspan ▸ Ideal.subset_span ⟨⟨0, hc⟩, rfl⟩
    rw [hbot, Ideal.mem_bot] at h1
    exact hx0 _ (hinjAB (h1.trans (map_zero _).symm))
  exact hfine k (Localization.Away h) ι (awayPiece 𝒜 hh) r ω hr hsm hI (Fin c) d
    (fun β => algebraMap A (Localization.Away h) (x β)) hd hx' hspan y' hy' dd
    (subsingleton_top_away h dd htors) 0 p

variable {B : Type u} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)

include hstep in
/-- The map `Θ`; see the file header. -/
theorem exists_kOverTheta (hω : ω mh = 0) (hsm : Algebra.Smooth k (Localization.Away h))
    {hB : B} (hhB : φ hB = C h) (dd : ℕ)
    (htors : ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h ^ N • η = 0)
    (δ : stepLattice ω) (hδ : δ.1 = (mh, 0)) :
    ∃ (gΘ : B →+* weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1)
      (Θ : ⋀[B]^(dd + 1) Ω[B⁄k] →+
        ⋀[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1]^(dd + 1)
          Ω[weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1⁄k]),
      (∀ b, ((gΘ b : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1) :
        (Localization.Away h)[T;T⁻¹]) = laurentAway k h (φ b)) ∧
      (∀ b η, Θ (b • η) = gΘ b • Θ η) ∧
      (∀ η, Θ η = 0 → ∃ N : ℕ, hB ^ N • η = 0) ∧
      (∀ (p : stepLattice ω) (η : ⋀[B]^(dd + 1) Ω[B⁄k]), η ∈ kaehlerTopPiece k ℬ (dd + 1) p →
        Θ η ∈ kaehlerTopPiece k (reesFinePiece (awayPiece 𝒜 hh) ω 1) (dd + 1) p.1) ∧
      ∀ (p : stepLattice ω), ∀ m' ∈ kaehlerTopPiece k (reesFinePiece (awayPiece 𝒜 hh) ω 1)
        (dd + 1) p.1, ∃ (N : ℕ) (m : ⋀[B]^(dd + 1) Ω[B⁄k]),
          m ∈ kaehlerTopPiece k ℬ (dd + 1) (p + N • δ) ∧ Θ m = gΘ hB ^ N • m' := by
  have hsub1 := subsingleton_top_away (k := k) h dd htors
  have hτ1 : ((reesTau (stepCoarse (awayPiece 𝒜 hh) ω) :
      weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) 1) : (Localization.Away h)[T;T⁻¹]) =
      T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : (Localization.Away h)[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain ⟨Ψ, hΨsmul, -, hΨinj, hΨdeg, hΨsurj⟩ := reesRootTopFormFine.{u, v} k
    (Localization.Away h) ι (awayPiece 𝒜 hh) r ω hsm
    (reesInc (stepCoarse (awayPiece 𝒜 hh) ω)) (reesTauR (stepCoarse (awayPiece 𝒜 hh) ω))
    (reesTau (stepCoarse (awayPiece 𝒜 hh) ω)) (fun _ => rfl) rfl hτ1 dd hsub1
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (kOverAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have : IsScalarTower k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    IsScalarTower.of_algebraMap_eq fun x => ((kOverAwayHom 𝒜 ω hh hstep).commutes x).symm
  have : IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    kOverAway_isLocalization 𝒜 ω hh hstep hω hhB
  have halg : ∀ b : B, algebraMap B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) b =
      kOverAwayHom 𝒜 ω hh hstep b := fun _ => rfl
  -- the gradings as families of additive subgroups
  let 𝒮 : stepLattice ω → AddSubgroup B := fun p => (ℬ p).toAddSubgroup
  have h𝒮 : SetLike.GradedMonoid 𝒮 :=
    { one_mem := SetLike.GradedOne.one_mem (A := ℬ)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := ℬ) ha hb }
  have hmem : (mh, (0 : ℤ)) ∈ stepLattice ω := by rw [mem_stepLattice, hω]; simp
  have hδ' : δ = ⟨(mh, 0), hmem⟩ := Subtype.ext hδ
  have hhBm : hB ∈ 𝒮 δ := by
    rw [hδ']
    exact kOver_mem_piece_of_map_eq_C' 𝒜 ω hh hstep hhB hmem
  refine ⟨(reesInc (stepCoarse (awayPiece 𝒜 hh) ω)).toRingHom.comp
      (kOverAwayHom 𝒜 ω hh hstep).toRingHom,
    Ψ.comp (topLoc k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB (dd + 1)),
    fun _ => rfl, fun b η => ?_, fun η hη => ?_, fun p η hη => ?_, fun p m' hm' => ?_⟩
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, topLoc_smul, hΨsmul]
    rfl
  · rw [AddMonoidHom.comp_apply] at hη
    exact topLoc_eq_zero k B _ hB (dd + 1) (hΨinj (hη.trans (map_zero Ψ).symm))
  · rw [AddMonoidHom.comp_apply]
    refine hΨdeg p.1 _ ?_
    have h1 : topLoc k B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB (dd + 1) η ∈
        kaehlerTopPiece k (fun q : stepLattice ω => reesFinePiece (awayPiece 𝒜 hh) ω r q.1)
          (dd + 1) p :=
      topLoc_mem_piece (𝒮 := 𝒮) (fun n a ha => kOverAwayHom_mem_piece 𝒜 ω hh hstep ha) hη
    exact kOver_kaehlerTopPiece_le_of_map k
      (fun q : stepLattice ω => reesFinePiece (awayPiece 𝒜 hh) ω r q.1)
      (reesFinePiece (awayPiece 𝒜 hh) ω r) (stepLattice ω).subtype (fun _ _ ha => ha)
      (dd + 1) p h1
  · obtain ⟨η, hη, rfl⟩ := hΨsurj p.1 ((mem_stepLattice' ω).mp p.2) m' hm'
    have hlift : ∀ n', ∀ b' ∈ reesFinePiece (awayPiece 𝒜 hh) ω r n', b' ≠ 0 →
        ∃ (n : stepLattice ω) (N : ℕ) (b : B), (stepLattice ω).subtype n = n' ∧
          b ∈ 𝒮 (n + N • δ) ∧
          algebraMap B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) b =
            algebraMap B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) hB ^ N * b' := by
      intro n' b' hb' hb0
      have hn' : n' ∈ stepLattice ω := by
        by_contra hn'
        apply hb0
        have h1 := fineComp_eq_zero_of_not_cong (awayPiece 𝒜 hh) ω b' n'
          (fun h2 => hn' ((mem_stepLattice' ω).mpr h2))
        rwa [fineComp_of_mem (awayPiece 𝒜 hh) ω r hb' n', ite_eq_left rfl] at h1
      obtain ⟨N, hN, b, hb, e⟩ := kOver_exists_awayHom_eq' 𝒜 ω hh hstep hω hhB hn' hb'
      refine ⟨⟨n', hn'⟩, N, b, rfl, ?_, ?_⟩
      · have h3 : (⟨n', hn'⟩ : stepLattice ω) + N • δ = ⟨n' + N • (mh, (0 : ℤ)), hN⟩ := by
          rw [hδ']
          rfl
        rw [h3]
        exact hb
      · rw [halg, halg, e]
    obtain ⟨N, y, hy, e⟩ := exists_topLoc_eq_shift (k := k) (x := hB) (d := dd + 1)
      (𝒮 := 𝒮) (𝒯 := reesFinePiece (awayPiece 𝒜 hh) ω r) (stepLattice ω).subtype
      Subtype.val_injective hhBm hlift (n := p) hη
    refine ⟨N, y, hy, ?_⟩
    rw [AddMonoidHom.comp_apply, e, hΨsmul, map_pow]
    rfl

end Away

end QHKernels.RationalOmega5

end
