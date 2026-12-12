module

/-
Witness/CechReesLocal.lean — non-vacuity witnesses for `LocCechExactOfLocal`,
`ReesCechExactOfLocal`, `ReesCechLocalModel` and `ReesCechDegreeZero` of Spec/CechRees.lean.

Instances.
* `LocCechExactOfLocal`: `R = M = ℚ[x, y, τ]`, weights `(1, 1, -1)`, Čech complex on `x, y`,
  `G` = the pieces of degree `0`, `A₀ = ℚ`, `ψ = C`, position `1`.  The local hypothesis is
  obtained with `u = 1` from the exactness given by `CechRees.kMonoExact`.
* The three Rees statements: the monomial model `k = ℚ`, `A = B = ℚ[X_0, X_1]` (over itself, the
  identity is étale), `r = 2`, the `ZMod 2`-grading with weights `(1, 0)` (the fixed locus is the
  line `X_0 = 0`), `y_0 = X_0 T`.  For `ReesCechExactOfLocal` the local hypothesis is obtained
  with `u = 1` from the exactness given by `CechRees.reesCechDegreeZero`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Witness.CechReesPoly
public import QHKernels.Foundations.CechRees.Monomial
public import QHKernels.Foundations.CechRees.ReesLocal
public import QHKernels.Foundations.CechRees.ReesDegreeZero

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec LaurentPolynomial

/-! ### `LocCechExactOfLocal` -/

/-- The variables `x, y` of `ℚ[x, y, τ]`. -/
noncomputable def cechReesX (j : Fin 2) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X (cechReesIota j)

/-- The pieces of degree `0` of the localisations of `ℚ[x, y, τ]` at products of `x, y`. -/
noncomputable def cechReesG (σ : Finset (Fin 2)) :
    AddSubgroup (LocCechObj cechReesX (MvPolynomial (Fin 3) ℚ) σ) :=
  locCechPiece cechReesX (MvPolynomial (Fin 3) ℚ)
    (fun m => (MvPolynomial.weightedHomogeneousSubmodule ℚ cechReesWt m).toAddSubgroup)
    (fun j => cechReesWt (cechReesIota j)) 0 σ

/-- Multiplication by a constant preserves the pieces. -/
theorem cechReesG_smul (a : ℚ) (σ : Finset (Fin 2))
    (z : LocCechObj cechReesX (MvPolynomial (Fin 3) ℚ) σ) (hz : z ∈ cechReesG σ) :
    (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3) ℚ) a • z ∈ cechReesG σ := by
  refine (AddSubgroup.closure_le
    (K := AddSubgroup.comap
      (DistribSMul.toAddMonoidHom (LocCechObj cechReesX (MvPolynomial (Fin 3) ℚ) σ)
        ((MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3) ℚ) a)) (cechReesG σ))).mpr ?_ hz
  rintro z ⟨k', m, hm, hz⟩
  refine AddSubgroup.subset_closure ⟨k', MvPolynomial.C a * m, ?_, ?_⟩
  · rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ a hm
  · change (∏ i ∈ σ, cechReesX i) ^ k' •
      ((MvPolynomial.C a : MvPolynomial (Fin 3) ℚ) • z) = _
    rw [smul_comm, hz, ← map_smul, smul_eq_mul]

/-- The complex of `ℚ[x, y, τ]` on `x, y` is exact in degree `0` at the position `1`. -/
theorem cechReesG_exact : LocCechExactAt cechReesX (MvPolynomial (Fin 3) ℚ) cechReesG 1 :=
  CechRees.kMonoExact ℚ (Fin 3) cechReesWt (Fin 2) cechReesIota cechReesIota_injective
    cechReesWt_pos cechReesWt_nonpos 0 cechReesWt_sum 1

/-- Witness for `Spec.LocCechExactOfLocal`: `R = M = ℚ[x, y, τ]`, Čech complex on `x, y`, pieces
of degree `0` for the weights `(1, 1, -1)`, `A₀ = ℚ`, `ψ = C`, position `1`, `u = 1`. -/
theorem locCechExactOfLocal :
    Nonempty (Σ' (R : Type) (_ : CommRing R) (J : Type) (_ : LinearOrder J) (x : J → R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
      (A₀ : Type) (_ : CommRing A₀) (ψ : A₀ →+* R) (p : ℕ)
      (_ : ∀ (a : A₀) (σ : Finset J), ∀ z ∈ G σ, ψ a • z ∈ G σ)
      (_ : ∀ q : Ideal A₀, q.IsPrime → ∃ u : A₀, u ∉ q ∧
        ∀ c : LocCechCochain x M, (∀ σ, c σ ∈ G σ) → (∀ σ, σ.card ≠ p → c σ = 0) →
          locCechD x M c = 0 →
          ∃ (m : ℕ) (b : LocCechCochain x M), (∀ σ, b σ ∈ G σ) ∧
            (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD x M b = ψ u ^ m • c), True) :=
  ⟨⟨MvPolynomial (Fin 3) ℚ, inferInstance, Fin 2, inferInstance, cechReesX,
    MvPolynomial (Fin 3) ℚ, inferInstance, inferInstance, cechReesG, ℚ, inferInstance,
    MvPolynomial.C, 1, cechReesG_smul,
    fun q hq => ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, fun c hc hc0 hd => by
      obtain ⟨b, hb, hb0, hdb⟩ := cechReesG_exact c hc hc0 hd
      exact ⟨0, b, hb, hb0, by simpa using hdb⟩⟩,
    trivial⟩⟩

/-! ### The monomial model `ℚ[X_0, X_1]`, weights `(1, 0)` in `ZMod 2` -/

/-- The weights `(1, 0)` in `ZMod 2`. -/
def cechReesW : Fin 2 → ZMod 2 := ![1, 0]

/-- The `ZMod 2`-grading of `ℚ[X_0, X_1]` with weights `(1, 0)`. -/
noncomputable abbrev cechReesGr : ZMod 2 → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ cechReesW

/-- The grading (an abbreviation, not a global instance). -/
noncomputable abbrev cechReesGraded : GradedAlgebra cechReesGr :=
  MvPolynomial.weightedGradedAlgebra ℚ cechReesW

theorem cechReesX_mem (i : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i) ∈
      cechReesGr (cechReesW i) :=
  MvPolynomial.isWeightedHomogeneous_X ℚ cechReesW i

theorem cechReesFixed :
    fixedIdeal cechReesGr = Ideal.span (Set.range fun i : {i // cechReesW i ≠ 0} =>
      algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i)) :=
  letI := cechReesGraded
  RouteC.fixedIdeal_eq_span_generators cechReesGr MvPolynomial.X cechReesW cechReesX_mem
    MvPolynomial.adjoin_range_X

theorem cechReesFixed_ne_bot : fixedIdeal cechReesGr ≠ ⊥ := by
  intro h
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ fixedIdeal cechReesGr :=
    Ideal.subset_span ⟨1, one_ne_zero, cechReesX_mem 0⟩
  rw [h, Ideal.mem_bot] at h0
  exact MvPolynomial.X_ne_zero 0 h0

/-- The variables of non-zero weight (here: `X_0` only). -/
abbrev cechReesJ : Type := {i : Fin 2 // cechReesW i ≠ 0}

/-- `y_i = X_i T^{ω_i}` for the `i` of non-zero weight. -/
noncomputable def cechReesY (i : cechReesJ) : weightedReesAdjoin cechReesGr 1 :=
  ⟨C (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X i.1)) *
    T ((cechReesW i.1).val : ℤ), RouteC.C_mul_T_mem_rees cechReesGr 1 (cechReesX_mem i.1)⟩

theorem cechReesSum : -(∑ i : cechReesJ, ((cechReesW i.1).val : ℤ)) < 0 := by
  decide

/-- The complex of the weighted Rees algebra of the monomial model on `y_0 = X_0 T` is exact in
`t`-degree `0` at the position `1`. -/
theorem cechReesExact :
    LocCechExactAt cechReesY (weightedReesAdjoin cechReesGr 1)
      (locCechPiece cechReesY _ (reesTPiece cechReesGr 1)
        (fun i => ((cechReesW i.1).val : ℤ)) 0) 1 :=
  letI := cechReesGraded
  CechRees.reesCechDegreeZero ℚ (MvPolynomial (Fin 2) ℚ) 2 cechReesGr le_rfl inferInstance
    cechReesFixed_ne_bot cechReesJ (fun i => cechReesW i.1) (fun i => MvPolynomial.X i.1)
    (fun i => i.2) (fun i => cechReesX_mem i.1) cechReesFixed.symm cechReesY (fun _ => rfl) 1

/-- Witness for `Spec.ReesCechExactOfLocal`: `A = ℚ[X_0, X_1]`, `ZMod 2`-weights `(1, 0)`,
`y_0 = X_0 T`, `t`-degree `0`, position `1`, `u = 1`. -/
theorem reesCechExactOfLocal :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A) (_ : GradedAlgebra 𝒜) (J : Type)
      (_ : LinearOrder J) (y : J → weightedReesAdjoin 𝒜 1) (e : J → ℤ) (n : ℤ) (p : ℕ)
      (_ : ∀ q : Ideal A, q.IsPrime → ∃ u : A, u ∉ q ∧ ∃ u' : weightedReesAdjoin 𝒜 1,
        (u' : A[T;T⁻¹]) = C u ∧
        ∀ c : LocCechCochain y (weightedReesAdjoin 𝒜 1),
          (∀ σ, c σ ∈ locCechPiece y _ (reesTPiece 𝒜 1) e n σ) → (∀ σ, σ.card ≠ p → c σ = 0) →
          locCechD y _ c = 0 →
          ∃ (m : ℕ) (b : LocCechCochain y (weightedReesAdjoin 𝒜 1)),
            (∀ σ, b σ ∈ locCechPiece y _ (reesTPiece 𝒜 1) e n σ) ∧
            (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧ locCechD y _ b = u' ^ m • c), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, 2, inferInstance,
    cechReesGr, cechReesGraded, cechReesJ, inferInstance, cechReesY,
    fun i => ((cechReesW i.1).val : ℤ), 0, 1,
    fun q hq => ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, 1, by simp, fun c hc hc0 hd => by
      obtain ⟨b, hb, hb0, hdb⟩ := cechReesExact c hc hc0 hd
      exact ⟨0, b, hb, hb0, by simpa using hdb⟩⟩,
    trivial⟩⟩

/-- Witness for `Spec.ReesCechLocalModel`: `B = ℚ[X_0, X_1]` over itself, `ZMod 2`-weights
`(1, 0)`, `y_0 = X_0 T`, `t`-degree `0 > -1`, position `1`. -/
theorem reesCechLocalModel :
    Nonempty (Σ' (k : Type) (_ : CommRing k) (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (r : ℕ) (_ : NeZero r) (ℬ : ZMod r → Submodule k B) (_ : GradedAlgebra ℬ) (N : ℕ)
      (w : Fin N → ZMod r) (_ : Algebra (MvPolynomial (Fin N) k) B)
      (_ : IsScalarTower k (MvPolynomial (Fin N) k) B)
      (_ : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
      (_ : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
        algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
      (_ : Algebra.Etale (MvPolynomial (Fin N) k) B)
      (y : {i : Fin N // w i ≠ 0} → weightedReesAdjoin ℬ 1)
      (_ : ∀ i, (y i : B[T;T⁻¹]) =
        C (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i.1)) * T ((w i.1).val : ℤ))
      (n : ℤ) (_ : -(∑ i : {i : Fin N // w i ≠ 0}, ((w i.1).val : ℤ)) < n) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, 2, inferInstance,
    cechReesGr, cechReesGraded, 2, cechReesW, inferInstance, inferInstance, cechReesX_mem,
    cechReesFixed, inferInstance, cechReesY, fun _ => rfl, 0, cechReesSum, 1, trivial⟩⟩

/-- Witness for `Spec.ReesCechDegreeZero`: `A = ℚ[X_0, X_1]`, `ZMod 2`-weights `(1, 0)`,
`I = (X_0)`, the generator `a_0 = X_0` of degree `1`, `y_0 = X_0 T`, position `1`. -/
theorem reesCechDegreeZero :
    Nonempty (Σ' (k : Type) (_ : Field k) (A : Type) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (r : ℕ) (_ : NeZero r) (𝒜 : ZMod r → Submodule k A)
      (_ : GradedAlgebra 𝒜) (_ : 2 ≤ r) (_ : Algebra.Smooth k A) (_ : fixedIdeal 𝒜 ≠ ⊥)
      (J : Type) (_ : LinearOrder J) (_ : Fintype J) (c : J → ZMod r) (a : J → A)
      (_ : ∀ j, c j ≠ 0) (_ : ∀ j, a j ∈ 𝒜 (c j))
      (_ : Ideal.span (Set.range a) = fixedIdeal 𝒜) (y : J → weightedReesAdjoin 𝒜 1)
      (_ : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T ((c j).val : ℤ)) (_ : ℕ), True) :=
  ⟨⟨ℚ, inferInstance, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, inferInstance, 2,
    inferInstance, cechReesGr, cechReesGraded, le_rfl, inferInstance, cechReesFixed_ne_bot,
    cechReesJ, inferInstance, inferInstance, fun i => cechReesW i.1,
    fun i => MvPolynomial.X i.1, fun i => i.2, fun i => cechReesX_mem i.1, cechReesFixed.symm,
    cechReesY, fun _ => rfl, 1, trivial⟩⟩

end QHKernels.Witness

end
