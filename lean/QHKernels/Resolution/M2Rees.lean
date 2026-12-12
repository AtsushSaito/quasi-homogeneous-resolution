module

/-
Resolution/M2Rees.lean — proofs for task T053 (= C08 of lean/PLAN-scheme-M.md, lemma L8): the
extended Rees algebra `B = R[s]` as a ℤ-graded `k`-algebra.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `reesSub 𝒜 n`: the set `Spec.reesPiece 𝒜 n` as a `k`-submodule of `R[X]`;
  `reesSub.gradedAlgebra`: the `GradedAlgebra` instance (decomposition map: `Polynomial.aevalTower`
  of `r ↦ Σ r_i` in degrees `i` and `X ↦ X` in degree `−1`).
  `reesGradedAlgebraExists : Spec.ReesGradedAlgebraExists`.
* `reesAwaySmooth : Spec.ReesAwaySmooth` (`R[s]_f ≅ R_f[s]` by `Polynomial.isLocalization`).
-/
public import QHKernels.Spec.RouteCM2
public import QHKernels.Early.Rees
public import QHKernels.Resolution.M2Graded
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Localization.Algebra

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Polynomial

universe u

section Rees

variable {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- The degree-`n` piece of `B = R[s]`, as a `k`-submodule: the set `Spec.reesPiece 𝒜 n`. -/
def reesSub (n : ℤ) : Submodule k R[X] where
  carrier := Spec.reesPiece 𝒜 n
  zero_mem' := zero_mem_reesPiece 𝒜 n
  add_mem' := add_mem_reesPiece 𝒜
  smul_mem' c p hp a :=
    ⟨fun h => by rw [AddMonoidAlgebra.coeff_smul_apply]; exact Submodule.smul_mem _ c ((hp a).1 h),
      fun h => by rw [AddMonoidAlgebra.coeff_smul_apply, (hp a).2 h, smul_zero]⟩

omit [GradedAlgebra 𝒜] in
theorem mem_reesSub {n : ℤ} {p : R[X]} : p ∈ reesSub 𝒜 n ↔ p ∈ Spec.reesPiece 𝒜 n := Iff.rfl

theorem C_mem_reesSub {d : ℕ} {r : R} (hr : r ∈ 𝒜 d) : C r ∈ reesSub 𝒜 (d : ℤ) :=
  (rees3 R (Submodule k R) 𝒜).2 d r hr

theorem X_mem_reesSub : (X : R[X]) ∈ reesSub 𝒜 (-1) := (rees3 R (Submodule k R) 𝒜).1

instance reesSub.gradedMonoid : SetLike.GradedMonoid (reesSub 𝒜) where
  one_mem := (rees2 R (Submodule k R) 𝒜).1
  mul_mem m n p q hp hq := (rees2 R (Submodule k R) 𝒜).2.1 m n p q hp hq

/-- `R → ⨁_n B_n`, a homogeneous `r` of degree `i` going to the constant `r` in degree `i`. -/
noncomputable def reesSigma : R →ₐ[k] ⨁ n, reesSub 𝒜 n :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i)
    (fun i => (DirectSum.lof k ℤ (fun n => reesSub 𝒜 n) (i : ℤ)).comp
      (LinearMap.codRestrict (reesSub 𝒜 (i : ℤ))
        ((CAlgHom (R := k) (A := R)).toLinearMap.comp (𝒜 i).subtype)
        (fun a => C_mem_reesSub 𝒜 a.2)))
    (by
      rw [DirectSum.one_def]
      refine of_congr_index (reesSub 𝒜) Nat.cast_zero _ _ ?_
      change C (1 : R) = 1
      rw [C_1])
    (by
      intro i j ai aj
      change DirectSum.of _ _ _ = DirectSum.of _ _ _ * DirectSum.of _ _ _
      rw [DirectSum.of_mul_of]
      refine of_congr_index (reesSub 𝒜) (Nat.cast_add i j) _ _ ?_
      change C ((ai : R) * (aj : R)) = _
      rw [C_mul]
      rfl)).comp (decomposeAlgEquiv 𝒜).toAlgHom

theorem reesSigma_of_mem {m : ℕ} {r : R} (hr : r ∈ 𝒜 m) :
    reesSigma 𝒜 r = DirectSum.of (fun n => reesSub 𝒜 n) (m : ℤ) ⟨C r, C_mem_reesSub 𝒜 hr⟩ := by
  lift r to 𝒜 m using hr
  rw [reesSigma, AlgHom.comp_apply]
  change DirectSum.toAlgebra k _ _ _ _ (decompose 𝒜 (r : R)) = _
  rw [decompose_coe]
  exact toAddMonoid_of (fun i : ℕ => ((DirectSum.lof k ℤ (fun n => reesSub 𝒜 n) (i : ℤ)).comp
      (LinearMap.codRestrict (reesSub 𝒜 (i : ℤ))
        ((CAlgHom (R := k) (A := R)).toLinearMap.comp (𝒜 i).subtype)
        (fun a => C_mem_reesSub 𝒜 a.2))).toAddMonoidHom) m r

theorem coe_reesSigma (r : R) :
    DirectSum.coeAlgHom (reesSub 𝒜) (reesSigma 𝒜 r) = C r := by
  induction r using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => rw [reesSigma_of_mem 𝒜 a.2, DirectSum.coeAlgHom_of]
  | add a b ha hb => rw [map_add, map_add, ha, hb, C_add]

/-- The decomposition map of `B = R[s]`. -/
noncomputable def reesDecomposeZ : R[X] →ₐ[k] ⨁ n, reesSub 𝒜 n :=
  aevalTower (reesSigma 𝒜)
    (DirectSum.of (fun n => reesSub 𝒜 n) (-1) ⟨X, X_mem_reesSub 𝒜⟩)

theorem reesDecomposeZ_monomial {m a : ℕ} {c : R} (hc : c ∈ 𝒜 m) {n : ℤ} (hn : (m : ℤ) - a = n)
    (h : monomial a c ∈ reesSub 𝒜 n) :
    reesDecomposeZ 𝒜 (monomial a c) = DirectSum.of (fun n => reesSub 𝒜 n) n ⟨monomial a c, h⟩ := by
  have hXa : (X : R[X]) ^ a ∈ reesSub 𝒜 (a • (-1 : ℤ)) :=
    SetLike.pow_mem_graded a (X_mem_reesSub 𝒜)
  have hmul : C c * X ^ a ∈ reesSub 𝒜 n := by rw [C_mul_X_pow_eq_monomial]; exact h
  have e : reesDecomposeZ 𝒜 (monomial a c) =
      DirectSum.of (fun n => reesSub 𝒜 n) n ⟨C c * X ^ a, hmul⟩ := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    unfold reesDecomposeZ
    rw [aevalTower_C, aevalTower_X, reesSigma_of_mem 𝒜 hc,
      of_pow_mem (reesSub 𝒜) (X_mem_reesSub 𝒜) a rfl hXa]
    exact of_mul_of_mem (reesSub 𝒜) _ hXa (by rw [← hn]; simp; ring) hmul
  rw [e]
  exact of_congr_index (reesSub 𝒜) rfl _ _ C_mul_X_pow_eq_monomial

/-- The ℤ-grading of the extended Rees algebra `B = R[s]`. -/
noncomputable instance reesSub.gradedAlgebra : GradedAlgebra (reesSub 𝒜) :=
  GradedAlgebra.ofAlgHom (reesSub 𝒜) (reesDecomposeZ 𝒜)
    (by
      apply Polynomial.algHom_ext'
      · refine AlgHom.ext fun r => ?_
        change DirectSum.coeAlgHom (reesSub 𝒜) (reesDecomposeZ 𝒜 (C r)) = C r
        unfold reesDecomposeZ
        rw [aevalTower_C, coe_reesSigma]
      · change DirectSum.coeAlgHom (reesSub 𝒜) (reesDecomposeZ 𝒜 X) = X
        unfold reesDecomposeZ
        rw [aevalTower_X, DirectSum.coeAlgHom_of])
    (by
      intro n x
      have hmon : ∀ a : ℕ, monomial a ((x : R[X]).coeff a) ∈ reesSub 𝒜 n := by
        intro a
        by_cases hna : 0 ≤ n + a
        · have h := monomial_mem_reesPiece 𝒜 (a := a) ((x.2 a).1 hna)
          rw [show (((n + a).toNat : ℕ) : ℤ) - a = n by omega] at h
          exact h
        · rw [(x.2 a).2 (by omega), map_zero]
          exact zero_mem _
      have hkey : ∀ a : ℕ, reesDecomposeZ 𝒜 (monomial a ((x : R[X]).coeff a)) =
          DirectSum.of (fun n => reesSub 𝒜 n) n ⟨monomial a ((x : R[X]).coeff a), hmon a⟩ := by
        intro a
        by_cases hna : 0 ≤ n + a
        · exact reesDecomposeZ_monomial 𝒜 ((x.2 a).1 hna) (by omega) (hmon a)
        · have h0 : (x : R[X]).coeff a = 0 := (x.2 a).2 (by omega)
          have : (⟨monomial a ((x : R[X]).coeff a), hmon a⟩ : reesSub 𝒜 n) = 0 :=
            Subtype.ext (by simp [h0])
          rw [this, map_zero]
          simp [h0]
      have hx : x = ∑ a ∈ (x : R[X]).support,
          (⟨monomial a ((x : R[X]).coeff a), hmon a⟩ : reesSub 𝒜 n) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact as_sum_support (x : R[X])
      conv_lhs => rw [as_sum_support (x : R[X])]
      rw [map_sum]
      simp only [hkey]
      rw [← map_sum, ← hx])

end Rees

/-- Target for `Spec.ReesGradedAlgebraExists`. -/
theorem reesGradedAlgebraExists : Spec.ReesGradedAlgebraExists.{u} := by
  intro k _ R _ _ 𝒜 _
  exact ⟨reesSub 𝒜, reesSub.gradedAlgebra 𝒜, fun n => rfl⟩

attribute [local instance] Polynomial.algebra in
/-- Target for `Spec.ReesAwaySmooth`. -/
theorem reesAwaySmooth : Spec.ReesAwaySmooth.{u} := by
  intro k _ R _ _ f hsm
  have hloc : IsLocalization (Submonoid.powers (C f)) (Localization.Away f)[X] := by
    have h := Polynomial.isLocalization (Submonoid.powers f) (Localization.Away f)
    rwa [Submonoid.map_powers] at h
  have htower : IsScalarTower k R[X] (Localization.Away f)[X] :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [Polynomial.algebraMap_def, IsScalarTower.algebraMap_apply k R (Localization.Away f)]
  have : Algebra.Smooth k (Localization.Away f) := hsm
  have : Algebra.Smooth (Localization.Away f) (Localization.Away f)[X] :=
    ⟨.of_equiv (MvPolynomial.uniqueAlgEquiv (R := Localization.Away f) PUnit.{1}), inferInstance⟩
  have : Algebra.Smooth k (Localization.Away f)[X] :=
    Algebra.Smooth.comp k (Localization.Away f) _
  have H : Submonoid.map (AlgEquiv.refl : R[X] ≃ₐ[k] R[X]) (Submonoid.powers (C f)) =
      Submonoid.powers (C f) := by
    rw [Submonoid.map_powers]
    rfl
  exact Algebra.Smooth.of_equiv (IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (C f)) (T := Submonoid.powers (C f)) (Localization.Away (C f))
    (Localization.Away f)[X] (AlgEquiv.refl : R[X] ≃ₐ[k] R[X]) H).symm

end QHKernels.RouteC

end
