module

/-
Foundations/GradedCech/Bridge.lean — package G1 of PLAN-rationality.md, the link between the Spec pieces
`Spec.cechPiece` (subgroups of the fraction field) and the Laurent model, for a domain `R` that
is a quotient `φ : k[x] → R` of a polynomial ring with no `φ x_i` zero.

STATUS: drafted by an AI assistant; compiles locally (draft).

* `exists_homogeneous_lift`: a grading of `R` with `φ x_i ∈ 𝒜 (w i)` is the weighted grading.
* `piL`: the ring homomorphism `k[x^{±1}] → Frac R`.
* `cechPiece_eq_map`: `cechPiece 𝒜 (φ ∘ X) w n s` is the image of `monPiece k w n p s`.
* `piL_injective`: for `φ` injective.
* `exists_mul_of_piL_eq_zero`: for `ker φ = (f)`, `f` weighted homogeneous of degree `d`, the
  kernel of `piL` on the degree-`n` piece is `f` times the degree-`(n - d)` piece.
-/
public import QHKernels.Foundations.GradedCech.Laurent
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

universe u

variable {k : Type u} [Field k] {N : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (φ : MvPolynomial (Fin N) k →ₐ[k] R) (w : Fin N → ℕ)

/-! ### The grading of a quotient of a polynomial ring is the weighted grading -/

theorem map_monomial_mem (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i)) (b : Fin N →₀ ℕ) (c : k) :
    φ (MvPolynomial.monomial b c) ∈ 𝒜 (Finsupp.weight w b) := by
  induction b using Finsupp.induction with
  | zero =>
    rw [map_zero]
    have : φ (MvPolynomial.monomial 0 c) = c • (1 : R) := by
      rw [← MvPolynomial.C_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (SetLike.one_mem_graded 𝒜)
  | single_add i e b _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
    exact SetLike.mul_mem_graded (SetLike.pow_mem_graded e (hx i)) ih

theorem map_mem_of_isWeightedHomogeneous (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i))
    {g : MvPolynomial (Fin N) k} {j : ℕ} (hg : MvPolynomial.IsWeightedHomogeneous w g j) :
    φ g ∈ 𝒜 j := by
  rw [← g.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [← hg (MvPolynomial.mem_support_iff.mp hb)]
  exact map_monomial_mem 𝒜 φ w hx b _

theorem exists_homogeneous_lift (hφ : Function.Surjective φ)
    (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i)) {j : ℕ} {a : R} (ha : a ∈ 𝒜 j) :
    ∃ g : MvPolynomial (Fin N) k, MvPolynomial.IsWeightedHomogeneous w g j ∧ φ g = a := by
  classical
  obtain ⟨g₀, rfl⟩ := hφ a
  refine ⟨∑ b ∈ g₀.support with Finsupp.weight w b = j, MvPolynomial.monomial b (g₀.coeff b),
    ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun b hb => ?_
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (Finset.mem_filter.mp hb).2
  · have h1 : GradedRing.proj 𝒜 j (φ g₀) = φ g₀ := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
    rw [← h1]
    conv_rhs => rw [← g₀.support_sum_monomial_coeff]
    rw [map_sum, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := map_monomial_mem 𝒜 φ w hx b (g₀.coeff b)
    split_ifs with h
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (h ▸ hb)]
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hb h]

/-! ### The map from Laurent polynomials to the fraction field -/

theorem algebraMap_gen_ne_zero (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) (i : Fin N) :
    algebraMap R (FractionRing R) (φ (MvPolynomial.X i)) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (hx0 i)

variable [IsDomain R]

/-- The ring homomorphism `k[x^{±1}] → Frac R` induced by `φ : k[x] → R` when no `φ x_i` is
zero. -/
noncomputable def piL (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) : Laurent k N →+* FractionRing R :=
  evalL ((algebraMap R (FractionRing R)).comp (algebraMap k R))
    (fun i => algebraMap R (FractionRing R) (φ (MvPolynomial.X i))) (algebraMap_gen_ne_zero φ hx0)

theorem piL_toL (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) (g : MvPolynomial (Fin N) k) :
    piL φ hx0 (toL g) = algebraMap R (FractionRing R) (φ g) := by
  rw [piL, evalL_toL]
  have h : MvPolynomial.eval₂Hom ((algebraMap R (FractionRing R)).comp (algebraMap k R))
      (fun i => algebraMap R (FractionRing R) (φ (MvPolynomial.X i))) =
      (algebraMap R (FractionRing R)).comp φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [← MvPolynomial.algebraMap_eq]
    · intro i
      simp
  exact RingHom.congr_fun h g

theorem piL_single_mul (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) {p : ℕ} (s : Fin p → Fin N)
    (m : ℕ) : piL φ hx0 (AddMonoidAlgebra.single (m • tupleMult s) 1) =
      algebraMap R (FractionRing R) ((∏ i, φ (MvPolynomial.X (s i))) ^ m) := by
  rw [single_nsmul_tupleMult, piL_toL, map_pow, map_prod]

/-- (G1, bridge) the pieces of the Spec are the images of the monomial pieces. -/
theorem cechPiece_eq_map (hφ : Function.Surjective φ) (hx : ∀ i, φ (MvPolynomial.X i) ∈ 𝒜 (w i))
    (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) (n : ℤ) (p : ℕ) (s : Fin p → Fin N) :
    cechPiece 𝒜 (fun i => φ (MvPolynomial.X i)) w n s =
      (monPiece k w n p s).map (piL φ hx0).toAddMonoidHom := by
  have hD : ∀ m : ℕ, algebraMap R (FractionRing R) ((∏ i, φ (MvPolynomial.X (s i))) ^ m) ≠ 0 :=
    fun m => (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx0 _))
  apply le_antisymm
  · rw [cechPiece, AddSubgroup.closure_le]
    rintro z ⟨m, j, a, ha, hj, hz⟩
    obtain ⟨g, hg, rfl⟩ := exists_homogeneous_lift 𝒜 φ w hφ hx ha
    refine ⟨AddMonoidAlgebra.single (-(m • tupleMult s)) 1 * toL g, ?_, ?_⟩
    · refine mul_mem_suppSub (Q₁ := fun a => a = -(m • tupleMult s))
        (Q₂ := fun a => ∃ b : Fin N →₀ ℕ, a = castZ b ∧ Finsupp.weight w b = j) ?_
        (single_mem_suppSub (1 : k) rfl) (toL_mem_suppSub g fun b hb => ⟨b, rfl, hg hb⟩)
      rintro _ _ rfl ⟨b, rfl, hb⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · have : (-(m • tupleMult s) + castZ b) i = -(m * tupleMult s i) + (b i : ℤ) := by simp
        rw [this, tupleMult_eq_zero hi]
        simp
      · rw [wdeg_add, wdeg_neg, wdeg_nsmul, wdeg_tupleMult, wdeg_castZ, hb, hj]
        ring
    · apply mul_right_cancel₀ (hD m)
      change piL φ hx0 _ * _ = _
      rw [hz, ← piL_single_mul φ hx0 s m, ← map_mul, mul_right_comm, single_neg_mul_single,
        one_mul, piL_toL]
  · rw [AddSubgroup.map_le_iff_le_comap]
    intro u hu
    rw [AddSubgroup.mem_comap, ← AddMonoidAlgebra.sum_coeff_single u, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun a ha => AddSubgroup.subset_closure ?_
    obtain ⟨ha1, ha2⟩ := hu a (Finsupp.mem_support_iff.mp ha)
    obtain ⟨m, g, hg⟩ := exists_clear s (AddMonoidAlgebra.single a (u.coeff a))
      (fun a' ha' i hi => by
        classical
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha'
        by_cases h : a = a'
        · exact h ▸ ha1 i hi
        · simp [h] at ha')
    have hc : u.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have hmem : toL g ∈ suppSub k fun a' => ∃ b : Fin N →₀ ℕ, a' = castZ b :=
      toL_mem_suppSub g fun b _ => ⟨b, rfl⟩
    rw [hg, AddMonoidAlgebra.single_mul_single, one_mul] at hmem
    obtain ⟨b, hb⟩ := hmem (m • tupleMult s + a) (by simpa using hc)
    refine ⟨m, Finsupp.weight w b, φ (MvPolynomial.monomial b (u.coeff a)),
      map_monomial_mem 𝒜 φ w hx b _, ?_, ?_⟩
    · rw [← wdeg_castZ, ← hb, wdeg_add, wdeg_nsmul, wdeg_tupleMult, ha2]
      ring
    · change piL φ hx0 _ * _ = _
      rw [← piL_single_mul φ hx0 s m, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one,
        add_comm, hb, ← toL_monomial, piL_toL]

/-! ### Kernel of the map to the fraction field -/

theorem piL_injective (hφ : Function.Injective φ) (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0) :
    Function.Injective (piL φ hx0) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨m, g, hg⟩ := exists_clear (id : Fin N → Fin N) u
    (fun a _ i hi => absurd ⟨i, rfl⟩ hi)
  have h1 : algebraMap R (FractionRing R) (φ g) = 0 := by
    rw [← piL_toL φ hx0, hg, map_mul, hu, mul_zero]
  have h2 : g = 0 := by
    apply hφ
    rw [map_zero]
    exact (map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mp h1
  rw [h2, map_zero] at hg
  have := congrArg (AddMonoidAlgebra.single (-(m • tupleMult (id : Fin N → Fin N))) (1 : k) * ·) hg
  simpa [← mul_assoc, single_neg_mul_single] using this.symm

/-- If the kernel of `φ` is generated by a weighted homogeneous `f` of degree `d`, the kernel of
`piL` on the degree-`n` piece is `f` times the degree-`(n - d)` piece. -/
theorem exists_mul_of_piL_eq_zero (hx0 : ∀ i, φ (MvPolynomial.X i) ≠ 0)
    {f : MvPolynomial (Fin N) k} {d : ℕ} (hf : MvPolynomial.IsWeightedHomogeneous w f d)
    (hker : ∀ g, φ g = 0 → f ∣ g) {n : ℤ} {p : ℕ} {s : Fin p → Fin N} {u : Laurent k N}
    (hu : u ∈ monPiece k w n p s) (h0 : piL φ hx0 u = 0) :
    ∃ v ∈ monPiece k w (n - d) p s, toL f * v = u := by
  obtain ⟨m, g, hg⟩ := exists_clear s u (fun a ha i hi => (hu a ha).1 i hi)
  have h1 : algebraMap R (FractionRing R) (φ g) = 0 := by
    rw [← piL_toL φ hx0, hg, map_mul, h0, mul_zero]
  obtain ⟨h, rfl⟩ := hker g
    ((map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mp h1)
  set v₀ : Laurent k N := AddMonoidAlgebra.single (-(m • tupleMult s)) 1 * toL h with hv₀
  have hfv₀ : toL f * v₀ = u := by
    rw [hv₀, mul_left_comm, ← map_mul, hg, ← mul_assoc, single_neg_mul_single, one_mul]
  have hv₀mem : v₀ ∈ suppSub k fun a => ∀ i, i ∉ Set.range s → 0 ≤ a i := by
    refine mul_mem_suppSub (Q₁ := fun a => a = -(m • tupleMult s))
      (Q₂ := fun a => ∃ b : Fin N →₀ ℕ, a = castZ b) ?_
      (single_mem_suppSub (1 : k) rfl) (toL_mem_suppSub h fun b _ => ⟨b, rfl⟩)
    rintro _ _ rfl ⟨b, rfl⟩ i hi
    have : (-(m • tupleMult s) + castZ b) i = -(m * tupleMult s i) + (b i : ℤ) := by simp
    rw [this, tupleMult_eq_zero hi]
    simp
  have hfmem : toL f ∈ suppSub k fun a => wdeg w a = d :=
    toL_mem_suppSub f fun b hb => by rw [wdeg_castZ, hf hb]
  set Q : (Fin N →₀ ℤ) → Prop := fun a => wdeg w a = n - d with hQ
  have h2 : toL f * filt Q v₀ ∈ suppSub k fun a => wdeg w a = n :=
    mul_mem_suppSub (fun a b ha hb => by rw [wdeg_add, ha, hb]; ring) hfmem (filt_mem Q v₀)
  have h3 : toL f * filt (fun a => ¬ Q a) v₀ ∈ suppSub k fun a => ¬ wdeg w a = n :=
    mul_mem_suppSub (fun a b ha hb => by
      rw [wdeg_add, ha]; intro hh; exact hb (by rw [hQ]; omega)) hfmem (filt_mem _ v₀)
  have h4 : toL f * filt (fun a => ¬ Q a) v₀ = 0 := by
    refine eq_zero_of_mem_suppSub_not ?_ h3
    have : toL f * filt (fun a => ¬ Q a) v₀ = u - toL f * filt Q v₀ := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm, filt_add_filt_not, hfv₀]
    rw [this]
    exact AddSubgroup.sub_mem _ (suppSub_mono (fun a ha => ha.2) hu) h2
  refine ⟨filt Q v₀, ?_, ?_⟩
  · intro a ha
    exact ⟨filt_mem_of_mem Q hv₀mem a ha, filt_mem Q v₀ a ha⟩
  · have := congrArg (toL f * ·) (filt_add_filt_not Q v₀)
    simp only [mul_add, h4, add_zero] at this
    rw [this, hfv₀]

end QHKernels.GradedCech
