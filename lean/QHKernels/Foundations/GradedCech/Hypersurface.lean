module

/-
Foundations/GradedCech/Hypersurface.lean — package G4 of PLAN-rationality.md: hypersurfaces
`k[x]/(f)`, through the sequence `0 → P(-d) → P → P/(f) → 0` on the Laurent model.

STATUS: drafted by an AI assistant; compiles locally (draft).

* `localCohPieceVanishes_of_monPiece`: vanishing for `R` from exactness for `P` in degrees
  `n - d` (one place higher) and `n`.
* `not_localCohPieceVanishes_top`: the class of `x^{-1}` gives a non-zero class in degree
  `d - Σ w`.
* `hypersurfaceLocalCohomology : Spec.HypersurfaceLocalCohomology`,
  `hypersurfaceCMAndAInvariant : Spec.HypersurfaceCMAndAInvariant`.
-/
public import QHKernels.Foundations.GradedCech.Polynomial

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

universe u

theorem toL_injective {k : Type u} [Field k] {N : ℕ} :
    Function.Injective (toL : MvPolynomial (Fin N) k →+* Laurent k N) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hx0 : ∀ i : Fin N, (AlgHom.id k (MvPolynomial (Fin N) k)) (MvPolynomial.X i) ≠ 0 :=
    fun i => MvPolynomial.X_ne_zero i
  have h := piL_toL (AlgHom.id k (MvPolynomial (Fin N) k)) hx0 g
  rw [hg, map_zero] at h
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h.symm

section Hyp

variable {k : Type u} [Field k] {N : ℕ} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (φ : MvPolynomial (Fin N) k →ₐ[k] R) (w : Fin N → ℕ)
  {f : MvPolynomial (Fin N) k} {d : ℕ}

theorem toL_mul_mem_monPiece (hf : MvPolynomial.IsWeightedHomogeneous w f d) (n : ℤ) (p : ℕ)
    (s : Fin p → Fin N) (u : Laurent k N) (hu : u ∈ monPiece k w (n - d) p s) :
    toL f * u ∈ monPiece k w n p s := by
  refine mul_mem_suppSub (Q₁ := fun a => (∀ i, 0 ≤ a i) ∧ wdeg w a = d) ?_
    (toL_mem_suppSub f fun b hb => ⟨fun i => by simp, by rw [wdeg_castZ, hf hb]⟩) hu
  rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
  refine ⟨fun i hi => ?_, by rw [wdeg_add, ha2, hb2]; ring⟩
  have := ha1 i
  have := hb1 i hi
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

variable (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0)
  (hφ : Function.Surjective φ) (hφf : φ f = 0) (hker : ∀ g, φ g = 0 → f ∣ g)
  (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i)) (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0)

include hf hf0 hφ hφf hker hx hx0

/-- Vanishing for the hypersurface from vanishing for the polynomial ring in two places
(sequence `0 → P(-d) → P → R → 0`). -/
theorem localCohPieceVanishes_of_monPiece (n : ℤ) (p : ℕ)
    (h₁ : CechExact (monPiece k w (n - d)) (p + 1)) (h₂ : CechExact (monPiece k w n) p) :
    LocalCohPieceVanishes 𝒜 (fun i => φ (MvPolynomial.X i)) w p n :=
  cechExact_of_shortExact (A₁ := monPiece k w (n - d)) (A := monPiece k w n)
    (B := fun _ s => cechPiece 𝒜 (fun i => φ (MvPolynomial.X i)) w n s)
    (Fm := AddMonoidHom.mulLeft (toL f)) (π := (piL φ hx0).toAddMonoidHom)
    (mul_right_injective₀ fun h => hf0 (toL_injective (h.trans (map_zero _).symm)))
    (fun p s u hu => toL_mul_mem_monPiece w hf n p s u hu)
    (fun u => by
      change piL φ hx0 (toL f * u) = 0
      rw [map_mul, piL_toL, hφf, map_zero, zero_mul])
    (fun q s => cechPiece_eq_map 𝒜 φ w hφ hx hx0 n q s)
    (fun p s u hu h0 => exists_mul_of_piL_eq_zero φ w hx0 hf hker hu h0)
    (faceMono_monPiece w n) h₁ h₂

/-- Non-vanishing in the top degree: the class of `x^{-1}` in `H^N_m(P)_{-Σ w}` is killed by
`f`, hence comes from `H^{N-1}_m(R)_{d - Σ w}`. -/
theorem not_localCohPieceVanishes_top {M : ℕ} (hN : N = M + 2) (hd : 0 < d) :
    ¬ LocalCohPieceVanishes 𝒜 (fun i => φ (MvPolynomial.X i)) w M
      ((d : ℤ) - ∑ i, (w i : ℤ)) := by
  subst hN
  intro hEx
  set n : ℤ := (d : ℤ) - ∑ i, (w i : ℤ) with hn
  set α : Fin (M + 2) →₀ ℤ := -castZ (Finsupp.equivFunOnFinite.symm fun _ => 1) with hα
  have hαi : ∀ i, α i = -1 := fun i => by simp [hα]
  have hdeg : wdeg w α = n - d := by
    rw [hn, wdeg]
    simp [hαi]
  set e : (Fin (M + 2) → Fin (M + 2)) → Laurent k (M + 2) :=
    fun t => tupleDet (M + 2) t • AddMonoidAlgebra.single α (1 : k) with he
  have he_mem : ∀ t, e t ∈ monPiece k w (n - d) (M + 2) t := tupleDet_smul_mem w hdeg
  have hde : cechD e = 0 := cechD_tupleDet_smul _
  -- `f e` is a coboundary in the polynomial model
  obtain ⟨c, hc, hdc⟩ := monPiece_coboundary (Nat.succ_pos _) w n
    (fun t => toL f * e t) (fun t => toL_mul_mem_monPiece w hf n _ t _ (he_mem t))
    (fun t a ha => by
      have hmem : toL f * e t ∈ suppSub k fun a : Fin (M + 2) →₀ ℤ => ∃ i, 0 ≤ a i := by
        refine mul_mem_suppSub
          (Q₁ := fun a => ∃ b : Fin (M + 2) →₀ ℕ, a = castZ b ∧ Finsupp.weight w b = d)
          (Q₂ := fun a => a = α) ?_ (toL_mem_suppSub f fun b hb => ⟨b, rfl, hf hb⟩)
          (AddSubgroup.zsmul_mem _ (single_mem_suppSub (Q := fun a => a = α) (1 : k) rfl) _)
        rintro _ _ ⟨b, rfl, hb⟩ rfl
        have hb0 : b ≠ 0 := by
          rintro rfl
          rw [map_zero] at hb
          omega
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hb0
        refine ⟨i, ?_⟩
        have : 0 < b i := Nat.pos_of_ne_zero (by simpa using hi)
        simp only [Finsupp.coe_add, Pi.add_apply, castZ_apply, hαi]
        omega
      exact hmem a ha)
    (by
      rw [show (fun t => toL f * e t) = fun s => (AddMonoidHom.mulLeft (toL f)) (e s) from rfl,
        cechD_map, hde]
      funext t
      simp)
  obtain ⟨e', he', hde'⟩ := coboundary_of_cechExact_quot (A₁ := monPiece k w (n - d))
    (A := monPiece k w n)
    (B := fun _ s => cechPiece 𝒜 (fun i => φ (MvPolynomial.X i)) w n s)
    (Fm := AddMonoidHom.mulLeft (toL f)) (π := (piL φ hx0).toAddMonoidHom)
    (mul_right_injective₀ fun h => hf0 (toL_injective (h.trans (map_zero _).symm)))
    (fun u => by
      change piL φ hx0 (toL f * u) = 0
      rw [map_mul, piL_toL, hφf, map_zero, zero_mul])
    (fun q s => cechPiece_eq_map 𝒜 φ w hφ hx hx0 n q s)
    (fun p s u hu h0 => exists_mul_of_piL_eq_zero φ w hx0 hf hker hu h0)
    (faceMono_monPiece w n) hEx e c hc hdc
  exact tupleDet_smul_not_coboundary w (n - d) (fun i => by rw [hαi]; omega) e' he' hde'

end Hyp

/-- Draft proof of `Spec.HypersurfaceLocalCohomology`. -/
theorem hypersurfaceLocalCohomology : HypersurfaceLocalCohomology.{u} := by
  intro k _ N w d f hf hf0 hd hN _ 𝒜 _ hx hx0
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hφ : Function.Surjective (Ideal.Quotient.mkₐ k (Ideal.span {f})) :=
    Ideal.Quotient.mkₐ_surjective k _
  have hφf : Ideal.Quotient.mkₐ k (Ideal.span {f}) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  have hker : ∀ g, Ideal.Quotient.mkₐ k (Ideal.span {f}) g = 0 → f ∣ g := fun g hg =>
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hg)
  refine ⟨fun p hp n => ?_, fun n hn => ?_, ?_⟩
  · exact localCohPieceVanishes_of_monPiece 𝒜 (Ideal.Quotient.mkₐ k (Ideal.span {f})) w hf hf0
      hφ hφf hker hx hx0 n p (cechExact_monPiece_of_lt w _ (by omega))
      (cechExact_monPiece_of_lt w _ (by omega))
  · rw [show M + 2 - 2 = M from rfl]
    refine localCohPieceVanishes_of_monPiece 𝒜 (Ideal.Quotient.mkₐ k (Ideal.span {f})) w hf hf0
      hφ hφf hker hx hx0 n M ?_ (cechExact_monPiece_of_lt w _ (by omega))
    rw [cechExact_monPiece_top_iff]
    rintro ⟨a, ha, hna⟩
    have h1 : ∑ i, (w i : ℤ) ≤ -(n - d) := by
      rw [hna, neg_neg]
      exact Finset.sum_le_sum fun i _ => by
        have : (1 : ℤ) ≤ a i := by exact_mod_cast ha i
        nlinarith [Int.natCast_nonneg (w i)]
    omega
  · rw [show M + 2 - 2 = M from rfl]
    exact not_localCohPieceVanishes_top 𝒜 (Ideal.Quotient.mkₐ k (Ideal.span {f})) w hf hf0
      hφ hφf hker hx hx0 rfl hd

/-- Draft proof of `Spec.HypersurfaceCMAndAInvariant`. -/
theorem hypersurfaceCMAndAInvariant : HypersurfaceCMAndAInvariant.{u} := by
  intro k _ N w d f hf hf0 hd hN _ 𝒜 _ hx hx0
  obtain ⟨h1, h2, h3⟩ := hypersurfaceLocalCohomology k N w d f hf hf0 hd hN 𝒜 hx hx0
  have hN' : N - 1 - 1 = N - 2 := by omega
  refine ⟨fun p hp n => h1 p (by omega) n, ?_, ?_⟩
  · intro hA
    by_contra hcon
    refine h3 ?_
    have := hA ((d : ℤ) - ∑ i, (w i : ℤ)) (by
      have : ∑ i, w i ≤ d := not_lt.mp hcon
      have : ((∑ i, w i : ℕ) : ℤ) ≤ d := by exact_mod_cast this
      push_cast at this
      omega)
    rwa [hN'] at this
  · intro hlt n hn
    rw [hN']
    refine h2 n ?_
    have : ((d : ℕ) : ℤ) < ((∑ i, w i : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this
    omega

end QHKernels.GradedCech
