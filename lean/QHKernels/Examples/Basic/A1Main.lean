module

/-
Examples/Basic/A1Main.lean — proofs for task T059, part 4: the `A_1` cone is in the setting
`QHSetting`, and `statementMSchemeIsoOffVertex` applies to it.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `proj_zero_eq`: for a grading as in `Spec.IsA1Grading`, the degree-0 component of the class of
  a polynomial `p` is its constant coefficient; hence `R_0 = k` and `R_+ = (x, y, z)`.
* `a1_puncturedSpec_eq`: the punctured cone is `D(x) ∪ D(y)` (`D(z) ⊆ D(x)` as `x y = z²`).
* `smooth_ι_iSup`, `smooth_basicOpen_ι`: smoothness of an open subscheme of `Spec R` covered by
  basic opens `D(f)` with `R_f` smooth.
-/
public import QHKernels.Spec.Examples
public import QHKernels.Examples.Basic.A1Domain
public import QHKernels.Examples.Basic.A1Charts
public import QHKernels.Resolution.M5Main

@[expose] public section

namespace QHKernels.Examples

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u

section Scheme

/-- An open subscheme covered by opens that are smooth over `Y` is smooth over `Y`. -/
theorem smooth_ι_iSup {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*} (U : ι → X.Opens)
    (h : ∀ i, Smooth ((U i).ι ≫ g)) : Smooth ((⨆ i, U i).ι ≫ g) := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (Scheme.Opens.iSupOpenCover U)]
  intro i
  change Smooth (X.homOfLE (le_iSup U i) ≫ (⨆ i, U i).ι ≫ g)
  rw [Scheme.homOfLE_ι_assoc]
  exact h i

/-- `D(f) → Spec R → Spec k` is smooth if `R_f` is a smooth `k`-algebra. -/
theorem smooth_basicOpen_ι {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (f : R)
    (h : Algebra.Smooth k (Localization.Away f)) :
    Smooth (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen f) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  have H : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    rw [← RingHom.smooth_algebraMap] at h
    convert h using 1
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) f, Category.assoc]
  exact IsZariskiLocalAtSource.comp H _

end Scheme

section A1

variable {k : Type u} [Field k] (𝒜 : ℕ → Submodule k (A1Cone k)) [GradedAlgebra 𝒜] {a b c : ℕ}
  (h𝒜 : IsA1Grading 𝒜 a b c)

/-- The ideal `(x, y, z)` of the cone. -/
noncomputable def a1Vertex (k : Type u) [Field k] : Ideal (A1Cone k) :=
  Ideal.span (Set.range (a1Gen k))

theorem mk_sub_constantCoeff_mem (p : MvPolynomial (Fin 3) k) :
    Ideal.Quotient.mk (Ideal.span {a1Eq k}) p -
      algebraMap k (A1Cone k) (MvPolynomial.constantCoeff p) ∈ a1Vertex k := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.constantCoeff_C]
    change Ideal.Quotient.mk _ (MvPolynomial.C c) - Ideal.Quotient.mk _ (MvPolynomial.C c) ∈ _
    rw [sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    have := add_mem hp hq
    rwa [add_sub_add_comm]
  | mul_X p l _ =>
    rw [map_mul, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)

include h𝒜

theorem a1Gen_mem_irrelevant (l : Fin 3) :
    a1Gen k l ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  obtain ⟨ha, hb, hc, hx, hy, hz⟩ := h𝒜
  fin_cases l
  · exact RouteC.mem_irrelevant_of_mem_pos 𝒜 ha hx
  · exact RouteC.mem_irrelevant_of_mem_pos 𝒜 hb hy
  · exact RouteC.mem_irrelevant_of_mem_pos 𝒜 hc hz

theorem a1Vertex_le_irrelevant : a1Vertex k ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
  Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact a1Gen_mem_irrelevant 𝒜 h𝒜 l)

/-- The degree-0 component of the class of `p` is the constant coefficient of `p`. -/
theorem proj_zero_eq (p : MvPolynomial (Fin 3) k) :
    GradedRing.proj 𝒜 0 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) p) =
      algebraMap k (A1Cone k) (MvPolynomial.constantCoeff p) := by
  have h1 : GradedRing.proj 𝒜 0 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) p -
      algebraMap k (A1Cone k) (MvPolynomial.constantCoeff p)) = 0 :=
    a1Vertex_le_irrelevant 𝒜 h𝒜 (mk_sub_constantCoeff_mem p)
  have h2 : GradedRing.proj 𝒜 0 (algebraMap k (A1Cone k) (MvPolynomial.constantCoeff p)) =
      algebraMap k (A1Cone k) (MvPolynomial.constantCoeff p) := by
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 _)
  rw [map_sub, h2, sub_eq_zero] at h1
  exact h1

theorem a1_irrelevant_eq : (HomogeneousIdeal.irrelevant 𝒜).toIdeal = a1Vertex k := by
  refine le_antisymm (fun r hr => ?_) (a1Vertex_le_irrelevant 𝒜 h𝒜)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h0 : GradedRing.proj 𝒜 0 (Ideal.Quotient.mk (Ideal.span {a1Eq k}) p) = 0 := hr
  have h := mk_sub_constantCoeff_mem p
  rwa [← proj_zero_eq 𝒜 h𝒜 p, h0, sub_zero] at h

theorem a1_degree_zero (r : A1Cone k) (hr : r ∈ 𝒜 0) : ∃ c : k, algebraMap k (A1Cone k) c = r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨MvPolynomial.constantCoeff p, ?_⟩
  rw [← proj_zero_eq 𝒜 h𝒜 p, GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_same 𝒜 hr

/-- The punctured cone is `D(x) ∪ D(y)`. -/
theorem a1_puncturedSpec_eq :
    puncturedSpec 𝒜 = ⨆ i : Fin 2,
      (PrimeSpectrum.basicOpen (a1Gen k (Fin.castSucc i)) :
        (Spec (CommRingCat.of (A1Cone k))).Opens) := by
  apply le_antisymm
  · intro p hp
    have hp' : ¬ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal : Set (A1Cone k)) ⊆ p.asIdeal := hp
    rw [a1_irrelevant_eq 𝒜 h𝒜] at hp'
    have hex : ∃ l, a1Gen k l ∉ p.asIdeal := by
      by_contra hall
      push Not at hall
      exact hp' (Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hall l))
    obtain ⟨l, hl⟩ := hex
    have h0 : a1Gen k 0 ∉ p.asIdeal ∨ a1Gen k 1 ∉ p.asIdeal := by
      by_contra hcon
      push Not at hcon
      have h2 : a1Gen k 2 ∈ p.asIdeal := by
        refine p.isPrime.mem_of_pow_mem 2 ?_
        rw [← a1Gen_mul k]
        exact Ideal.mul_mem_right _ _ hcon.1
      fin_cases l
      · exact hl hcon.1
      · exact hl hcon.2
      · exact hl h2
    rcases h0 with h0 | h0
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0, h0⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1, h0⟩
  · refine iSup_le fun i p hp => ?_
    have hp' : a1Gen k (Fin.castSucc i) ∉ p.asIdeal := hp
    intro hsub
    exact hp' (hsub (a1Gen_mem_irrelevant 𝒜 h𝒜 _))

/-- Target for `Spec.A1ConeQHSetting`. -/
theorem a1ConeQHSetting' : QHSetting k (A1Cone k) 𝒜 := by
  refine ⟨inferInstance, a1_degree_zero 𝒜 h𝒜, ?_⟩
  rw [a1_puncturedSpec_eq 𝒜 h𝒜]
  refine smooth_ι_iSup _ _ fun i => smooth_basicOpen_ι _ ?_
  fin_cases i
  · exact smooth_away_a1Gen k (i := 0) (j := 1) (Or.inl ⟨rfl, rfl⟩)
  · exact smooth_away_a1Gen k (i := 1) (j := 0) (Or.inr ⟨rfl, rfl⟩)

end A1

/-- Target for `Spec.A1ConeQHSetting`. -/
theorem a1ConeQHSetting : Spec.A1ConeQHSetting.{u} := by
  intro k _ 𝒜 _ a b c h𝒜
  exact a1ConeQHSetting' 𝒜 h𝒜

/-- Target for `Spec.A1ConeResolution`: `RouteC.statementMSchemeIsoOffVertex` applied to the
`A_1` cone. -/
theorem a1ConeResolution : Spec.A1ConeResolution.{u} := by
  intro k _ 𝒜 _ a b c h𝒜
  exact RouteC.statementMSchemeIsoOffVertex k (A1Cone k) 𝒜 (a1ConeQHSetting' 𝒜 h𝒜)

end QHKernels.Examples

end
