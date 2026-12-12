module

/-
Witness/TestsInd.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/TestsIndependent.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).

Instances: the resolution `X′ = Proj ℬ` of the `A_1` cone over `ℚ` with weights `(1, 1, 1)` and its
two charts (for the Mayer–Vietoris and `Proj` statements); the cubic cone over `ℚ` with a valid
starting stage.  No degenerate instance.  The witnesses use theorems of the repository
(existence of stages and ray subrings, affine vanishing); they are not part of the independent
computation.
-/
public import QHKernels.Examples.Independent.Compare
public import QHKernels.Witness.ModelLib
public import QHKernels.Foundations.ProjCoh.Main

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec QHKernels.Examples QHKernels.ExamplesRational Model AlgebraicGeometry
  CategoryTheory HomogeneousLocalization

/-- The `A_1` cone over `ℚ` with weights `(1, 1, 1)`: a starting stage and a ray subring of it. -/
theorem a1Std_start : ∃ (s : RouteCStage ℚ (A1Cone ℚ)) (_ : s.IsStart a1Std)
    (S : Type) (_ : CommRing S) (_ : Algebra ℚ S) (ℬ : ℕ → Submodule ℚ S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[ℚ] s.A), IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A) := by
  obtain ⟨s, hs, hsv⟩ := RouteC.routeCStageStart ℚ (A1Cone ℚ) a1Std a1Std_qhSetting
  obtain ⟨S, i1, i2, ℬ, i3, φ, ψ, hray, -⟩ := ProjCoh.rayModelExists ℚ _ _ s hsv
  exact ⟨s, hs, S, i1, i2, ℬ, i3, φ, hray⟩

/-- The two-chart data of the resolution of the `A_1` cone over `ℚ`. -/
theorem a1Std_charts : ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S)
    (ℬ : ℕ → Submodule ℚ S) (_ : GradedAlgebra ℬ) (F G : S) (hF : F ∈ ℬ 1) (hG : G ∈ ℬ 1),
    (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {F, G}).radical ∧
    (∀ U : (Proj ℬ).Opens, IsAffineOpen U → ∀ i : ℕ, 0 < i →
      CohomologyVanishesOn (structureModule (Proj ℬ)) i U) ∧
    (∀ c : Away ℬ (F * G), ∃ (a : Away ℬ F) (b : Away ℬ G),
      awayMap ℬ hG (rfl : F * G = F * G) a - awayMap ℬ hF (mul_comm F G) b = c) ∧
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule (Proj ℬ)) i ⊤ := by
  obtain ⟨s, hs, S, i1, i2, ℬ, i3, φ, hray⟩ := a1Std_start
  obtain ⟨F, G, hF, hG, hirr, hc⟩ :=
    TestsIndependent.a1StartTwoChartCech ℚ a1Std a1Std_isA1Grading s hs S ℬ φ hray
  exact ⟨S, i1, i2, ℬ, i3, F, G, hF, hG, hirr,
    fun U hU i hi => SchemeCoh.affineVanishingStructure _ U hU i hi, hc,
    TestsIndependent.a1StartVanishingTwoCharts ℚ a1Std a1Std_isA1Grading s hs S ℬ φ hray⟩

theorem structureH0Nonvanishing : Nonempty (Σ' (X : Scheme.{0}) (_ : Nonempty X), True) :=
  ⟨⟨Spec (CommRingCat.of ℚ), inferInstance, trivial⟩⟩

theorem mayerVietorisH1Necessary : Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules)
    (U V : X.Opens) (_ : CohomologyVanishesOn M 1 (U ⊔ V)) (_ : Γ(M, U ⊓ V)), True) := by
  obtain ⟨S, _, _, ℬ, _, F, G, hF, hG, hirr, -, -, hv⟩ := a1Std_charts
  refine ⟨⟨Proj ℬ, structureModule _, Proj.basicOpen ℬ F, Proj.basicOpen ℬ G, ?_, 0, trivial⟩⟩
  rw [TestsIndependent.basicOpen_sup_eq_top ℬ F G hirr]
  exact hv 1 one_pos

theorem mayerVietorisH1Iff : Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules)
    (U V : X.Opens) (_ : CohomologyVanishesOn M 1 U) (_ : CohomologyVanishesOn M 1 V), True) := by
  obtain ⟨S, _, _, ℬ, _, F, G, hF, hG, hirr, haff, -, -⟩ := a1Std_charts
  exact ⟨⟨Proj ℬ, structureModule _, Proj.basicOpen ℬ F, Proj.basicOpen ℬ G,
    haff _ (Proj.isAffineOpen_basicOpen ℬ F hF one_pos) 1 one_pos,
    haff _ (Proj.isAffineOpen_basicOpen ℬ G hG one_pos) 1 one_pos, trivial⟩⟩

theorem mayerVietorisHigher : Nonempty (Σ' (X : Scheme.{0}) (M : X.Modules)
    (U V : X.Opens) (i : ℕ) (_ : CohomologyVanishesOn M i (U ⊓ V))
    (_ : CohomologyVanishesOn M (i + 1) U) (_ : CohomologyVanishesOn M (i + 1) V), True) := by
  obtain ⟨S, _, _, ℬ, _, F, G, hF, hG, hirr, haff, -, -⟩ := a1Std_charts
  refine ⟨⟨Proj ℬ, structureModule _, Proj.basicOpen ℬ F, Proj.basicOpen ℬ G, 1, ?_,
    haff _ (Proj.isAffineOpen_basicOpen ℬ F hF one_pos) 2 (by norm_num),
    haff _ (Proj.isAffineOpen_basicOpen ℬ G hG one_pos) 2 (by norm_num), trivial⟩⟩
  rw [← Proj.basicOpen_mul]
  exact haff _ (Proj.isAffineOpen_basicOpen ℬ (F * G) (SetLike.mul_mem_graded hF hG)
    (by norm_num)) 1 one_pos

theorem projH1NecessaryAway : Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type)
    (_ : SetLike τ S) (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (f g : S)
    (m n : ℕ) (_ : f ∈ ℬ m) (_ : g ∈ ℬ n) (_ : 0 < m) (_ : 0 < n)
    (_ : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical)
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) 1 ⊤) (_ : Away ℬ (f * g)), True) := by
  obtain ⟨S, i1, ia, ℬ, i2, F, G, hF, hG, hirr, -, -, hv⟩ := a1Std_charts
  exact ⟨⟨S, i1, Submodule ℚ S, (inferInstance : SetLike (Submodule ℚ S) S),
    (inferInstance : AddSubgroupClass (Submodule ℚ S) S), ℬ, (inferInstance : GradedRing ℬ), F, G, 1, 1, hF, hG, one_pos, one_pos,
    hirr, hv 1 one_pos, 1, trivial⟩⟩

theorem projH1IffAway : Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type)
    (_ : SetLike τ S) (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (f g : S)
    (m n : ℕ) (_ : f ∈ ℬ m) (_ : g ∈ ℬ n) (_ : 0 < m) (_ : 0 < n)
    (_ : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical)
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) 1 (Proj.basicOpen ℬ f))
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) 1 (Proj.basicOpen ℬ g)), True) := by
  obtain ⟨S, i1, ia, ℬ, i2, F, G, hF, hG, hirr, haff, -, -⟩ := a1Std_charts
  exact ⟨⟨S, i1, Submodule ℚ S, (inferInstance : SetLike (Submodule ℚ S) S),
    (inferInstance : AddSubgroupClass (Submodule ℚ S) S), ℬ, (inferInstance : GradedRing ℬ), F, G, 1, 1, hF, hG, one_pos, one_pos,
    hirr, haff _ (Proj.isAffineOpen_basicOpen ℬ F hF one_pos) 1 one_pos,
    haff _ (Proj.isAffineOpen_basicOpen ℬ G hG one_pos) 1 one_pos, trivial⟩⟩

theorem projHigherOfCharts : Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type)
    (_ : SetLike τ S) (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (f g : S)
    (_ : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical) (i : ℕ)
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) i (Proj.basicOpen ℬ (f * g)))
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) (Proj.basicOpen ℬ f))
    (_ : CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) (Proj.basicOpen ℬ g)),
    True) := by
  obtain ⟨S, i1, ia, ℬ, i2, F, G, hF, hG, hirr, haff, -, -⟩ := a1Std_charts
  exact ⟨⟨S, i1, Submodule ℚ S, (inferInstance : SetLike (Submodule ℚ S) S),
    (inferInstance : AddSubgroupClass (Submodule ℚ S) S), ℬ, (inferInstance : GradedRing ℬ), F, G, hirr, 1,
    haff _ (Proj.isAffineOpen_basicOpen ℬ (F * G) (SetLike.mul_mem_graded hF hG)
      (by norm_num)) 1 one_pos,
    haff _ (Proj.isAffineOpen_basicOpen ℬ F hF one_pos) 2 (by norm_num),
    haff _ (Proj.isAffineOpen_basicOpen ℬ G hG one_pos) 2 (by norm_num), trivial⟩⟩

theorem projTwoChartsVanishing : Nonempty (Σ' (S : Type) (_ : CommRing S) (τ : Type)
    (_ : SetLike τ S) (_ : AddSubgroupClass τ S) (ℬ : ℕ → τ) (_ : GradedRing ℬ) (f g : S)
    (m n : ℕ) (hf : f ∈ ℬ m) (hg : g ∈ ℬ n) (_ : 0 < m) (_ : 0 < n)
    (_ : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span {f, g}).radical)
    (_ : ∀ U : (Proj ℬ).Opens, IsAffineOpen U → ∀ i : ℕ, 0 < i →
      CohomologyVanishesOn (structureModule (Proj ℬ)) i U)
    (_ : ∀ c : Away ℬ (f * g), ∃ (a : Away ℬ f) (b : Away ℬ g),
      awayMap ℬ hg (rfl : f * g = f * g) a - awayMap ℬ hf (mul_comm f g) b = c)
    (i : ℕ) (_ : 0 < i), True) := by
  obtain ⟨S, i1, ia, ℬ, i2, F, G, hF, hG, hirr, haff, hc, -⟩ := a1Std_charts
  exact ⟨⟨S, i1, Submodule ℚ S, (inferInstance : SetLike (Submodule ℚ S) S),
    (inferInstance : AddSubgroupClass (Submodule ℚ S) S), ℬ, (inferInstance : GradedRing ℬ), F, G, 1, 1, hF, hG, one_pos, one_pos,
    hirr, haff, hc, 1, one_pos, trivial⟩⟩

theorem cubic_exponents : ∀ i, (((![3, 3, 3] : Fin 3 → ℕ) i : ℕ) : ℚ) ≠ 0 := by
  intro i
  fin_cases i <;> norm_num

theorem cubicStartAgreesWithTheoremO : Nonempty (Σ' (k : Type) (_ : Field k) (_ : (3 : k) ≠ 0)
    (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) (_ : GradedAlgebra 𝒜)
    (_ : ∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) (s : RouteCStage k (FermatRing k ![3, 3, 3]))
    (_ : s.IsStart 𝒜)
    (_ : s.Valid {ρ : FermatRing k ![3, 3, 3] | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n})
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] s.A) (_ : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A)), True) := by
  have h : ∀ i, (![3, 3, 3] : Fin 3 → ℕ) i * (fun _ : Fin 3 => 1) i = 3 := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨-, 𝒜, inst, hx⟩ := fermatGradingExists ℚ 3 ![3, 3, 3] (fun _ => 1) 3 h
  have := fermatIsDomain ℚ 3 ![3, 3, 3] le_rfl cubic_exponents
  have hQ := fermatQHSetting ℚ 3 ![3, 3, 3] cubic_exponents 𝒜 (fun _ => 1) (fun _ => one_pos) hx
  obtain ⟨s, hs, hsv⟩ := RouteC.routeCStageStart ℚ (FermatRing ℚ ![3, 3, 3]) 𝒜 hQ
  obtain ⟨S, i1, i2, ℬ, i3, φ, ψ, hray, -⟩ := ProjCoh.rayModelExists ℚ _ _ s hsv
  exact ⟨⟨ℚ, inferInstance, by norm_num, 𝒜, inst, hx, s, hs, hsv, S, i1, i2, ℬ, i3, φ, hray,
    trivial⟩⟩

theorem cubicStartH1Nonvanishing : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (FermatRing k ![3, 3, 3])) (_ : GradedAlgebra 𝒜)
    (_ : ∀ i, fermatGen k ![3, 3, 3] i ∈ 𝒜 1) (s : RouteCStage k (FermatRing k ![3, 3, 3]))
    (_ : s.IsStart 𝒜)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] s.A) (_ : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A)), True) := by
  obtain ⟨⟨k, i0, -, 𝒜, inst, hx, s, hs, -, S, i1, i2, ℬ, i3, φ, hray, -⟩⟩ :=
    cubicStartAgreesWithTheoremO
  exact ⟨⟨k, i0, 𝒜, inst, hx, s, hs, S, i1, i2, ℬ, i3, φ, hray, trivial⟩⟩

theorem a1ConeDegreeSplit : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1)
    (n m : ℕ) (r : A1Cone k) (_ : r ∈ 𝒜 (2 * n + m)), True) :=
  ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, 1, 1,
    a1Gen ℚ 0 ^ 1 * a1Gen ℚ 1 ^ 1 * a1Gen ℚ 2 ^ 1,
    TestsIndependent.a1_monomial_mem a1Std a1Std_isA1Grading 1 1 1, trivial⟩⟩

theorem a1StartTwoChartCech : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1)
    (s : RouteCStage k (A1Cone k)) (_ : s.IsStart 𝒜)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] s.A) (_ : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A)), True) := by
  obtain ⟨s, hs, S, i1, i2, ℬ, i3, φ, hray⟩ := a1Std_start
  exact ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, s, hs, S, i1, i2, ℬ, i3, φ,
    hray, trivial⟩⟩

theorem a1StartVanishingOfAffine : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1)
    (s : RouteCStage k (A1Cone k)) (_ : s.IsStart 𝒜)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] s.A) (_ : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A))
    (_ : ∀ U : (Proj ℬ).Opens, IsAffineOpen U → ∀ i : ℕ, 0 < i →
      CohomologyVanishesOn (structureModule (Proj ℬ)) i U) (i : ℕ) (_ : 0 < i), True) := by
  obtain ⟨s, hs, S, i1, i2, ℬ, i3, φ, hray⟩ := a1Std_start
  exact ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, s, hs, S, i1, i2, ℬ, i3, φ,
    hray, fun U hU i hi => SchemeCoh.affineVanishingStructure _ U hU i hi, 1, one_pos, trivial⟩⟩

theorem a1StartVanishingTwoCharts : Nonempty (Σ' (k : Type) (_ : Field k)
    (𝒜 : ℕ → Submodule k (A1Cone k)) (_ : GradedAlgebra 𝒜) (_ : IsA1Grading 𝒜 1 1 1)
    (s : RouteCStage k (A1Cone k)) (_ : s.IsStart 𝒜)
    (S : Type) (_ : CommRing S) (_ : Algebra k S) (ℬ : ℕ → Submodule k S) (_ : GradedAlgebra ℬ)
    (φ : S →ₐ[k] s.A) (_ : IsRaySubring s.𝒜 s.χ ℬ (φ : S →+* s.A)) (i : ℕ) (_ : 0 < i),
    True) := by
  obtain ⟨s, hs, S, i1, i2, ℬ, i3, φ, hray⟩ := a1Std_start
  exact ⟨⟨ℚ, inferInstance, a1Std, inferInstance, a1Std_isA1Grading, s, hs, S, i1, i2, ℬ, i3, φ,
    hray, 1, one_pos, trivial⟩⟩

end QHKernels.Witness

end
