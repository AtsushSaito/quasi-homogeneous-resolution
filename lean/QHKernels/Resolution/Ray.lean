module

/-
Resolution/Ray.lean — proofs of the propositions in Spec/RouteCRay.lean (task T051 = C07 of
lean/PLAN-scheme-M.md, lemma L6).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `exists_finite_ray_generators`: for a graded algebra `A` of finite type over `k` and a degree
  `χ`, a finite set `G` of homogeneous elements on the ray `ℕ • χ` such that every subring of `A`
  containing `G` and the image of `k` contains all `A_{jχ}`.  The set comes from Gordan's lemma
  (`AddSubmonoid.fg_eqLocusM`) applied to `{(a, j) ∈ ℕ^m × ℕ | Σ a_i deg x_i = j χ}`.
* `rayGradeZeroFiniteType`, `raySubringFiniteTypeOver`, `raySubringFiniteType`.
* `rayAlgebra`, `rayGrading`: the model `Σ_j A_{jχ} ⊆ A`, and `raySubringExists`.
-/
public import QHKernels.Spec.RouteCRay
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace QHKernels.RouteC

open DirectSum

universe u v w

section Generators

variable {k : Type w} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

/-- A monomial in homogeneous elements `x i ∈ A_{deg i}` is homogeneous of degree
`Σ a_i deg i`. -/
theorem monomial_mem_graded {ι₀ : Type*} (x : ι₀ → A) (deg : ι₀ → ι)
    (hx : ∀ i, x i ∈ 𝒜 (deg i)) (a : ι₀ →₀ ℕ) :
    (a.prod fun i n => x i ^ n) ∈ 𝒜 (a.sum fun i n => n • deg i) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simpa using SetLike.GradedOne.one_mem (A := 𝒜)
  | add a b ha hb =>
    rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
    exact SetLike.GradedMul.mul_mem ha hb
  | single i n =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.sum_single_index (by simp)]
    exact SetLike.pow_mem_graded n (hx i)

/-- Homogeneous generators of a graded algebra of finite type, indexed by a finite type. -/
theorem exists_fintype_homogeneous_generators (hft : Algebra.FiniteType k A) :
    ∃ (ι₀ : Type (max u v)) (_ : Fintype ι₀) (x : ι₀ → A) (deg : ι₀ → ι),
      (∀ i, x i ∈ 𝒜 (deg i)) ∧ Algebra.adjoin k (Set.range x) = ⊤ := by
  classical
  obtain ⟨F, hF⟩ := hft.out
  refine ⟨Σ y : F, (decompose 𝒜 (y : A)).support, inferInstance,
    fun i => (decompose 𝒜 (i.1 : A) i.2 : A), fun i => i.2, fun i => SetLike.coe_mem _, ?_⟩
  rw [← top_le_iff, ← hF, Algebra.adjoin_le_iff]
  intro y hy
  rw [← sum_support_decompose 𝒜 y]
  exact sum_mem fun d hd => Algebra.subset_adjoin ⟨⟨⟨y, hy⟩, ⟨d, hd⟩⟩, rfl⟩

/-- Gordan's lemma for a ray: there is a finite set `G` of homogeneous elements with degrees on
the ray `ℕ • χ` such that every subring of `A` that contains `G` and the image of `k` contains
every `A_{jχ}`, `j : ℕ`. -/
theorem exists_finite_ray_generators (χ : ι) (hft : Algebra.FiniteType k A) :
    ∃ G : Set A, G.Finite ∧ (∀ g ∈ G, ∃ j : ℕ, g ∈ 𝒜 (j • χ)) ∧
      ∀ T : Subring A, (∀ c : k, algebraMap k A c ∈ T) → G ⊆ T →
        ∀ (j : ℕ), ∀ a ∈ 𝒜 (j • χ), a ∈ T := by
  classical
  obtain ⟨ι₀, _, x, deg, hx, hgen⟩ := exists_fintype_homogeneous_generators 𝒜 hft
  -- the two homomorphisms `ℕ^m × ℕ → ι`
  let f : (ι₀ →₀ ℕ) × ℕ →+ ι :=
    (Finsupp.liftAddHom fun i => (smulAddHom ℕ ι).flip (deg i)).comp (AddMonoidHom.fst _ _)
  let g : (ι₀ →₀ ℕ) × ℕ →+ ι := ((smulAddHom ℕ ι).flip χ).comp (AddMonoidHom.snd _ _)
  have hf : ∀ m, f m = m.1.sum fun i n => n • deg i := fun m => rfl
  have hg : ∀ m, g m = m.2 • χ := fun m => rfl
  obtain ⟨Gm, hGm, hfin⟩ := (AddSubmonoid.fg_iff _).mp (AddSubmonoid.fg_eqLocusM f g)
  let mon : (ι₀ →₀ ℕ) → A := fun a => a.prod fun i n => x i ^ n
  have hmon : ∀ a, mon a ∈ 𝒜 (a.sum fun i n => n • deg i) := monomial_mem_graded 𝒜 x deg hx
  have hGsub : ∀ m ∈ Gm, f m = g m := fun m hm => by
    have : m ∈ f.eqLocusM g := hGm ▸ AddSubmonoid.subset_closure hm
    exact this
  refine ⟨(fun m => mon m.1) '' Gm, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨m.2, ?_⟩
    rw [← hg, ← hGsub m hm, hf]
    exact hmon m.1
  · intro T hT hG j a ha
    -- monomials whose degree lies on the ray are in `T`
    have key : ∀ m ∈ f.eqLocusM g, mon m.1 ∈ T := by
      intro m hm
      rw [← hGm] at hm
      induction hm using AddSubmonoid.closure_induction with
      | mem m hm => exact hG ⟨m, hm, rfl⟩
      | zero => simp [mon]
      | add m m' _ _ h h' =>
        have : mon (m + m').1 = mon m.1 * mon m'.1 :=
          Finsupp.prod_add_index' (by simp) (by simp [pow_add])
        rw [this]
        exact mul_mem h h'
    -- write `a` as a polynomial in the generators and take the component of degree `j • χ`
    have ha' : a ∈ Algebra.adjoin k (Set.range x) := by rw [hgen]; exact Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at ha'
    obtain ⟨p, rfl⟩ := ha'
    rw [← decompose_of_mem_same 𝒜 ha, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
      decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine sum_mem fun e _ => ?_
    have hterm : algebraMap k A (p.coeff e) * ∏ i ∈ e.support, x i ^ e i ∈
        𝒜 (e.sum fun i n => n • deg i) := by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hmon e)
    by_cases h : (e.sum fun i n => n • deg i) = j • χ
    · rw [decompose_of_mem_same 𝒜 (h ▸ hterm)]
      exact mul_mem (hT _) (key (e, j) h)
    · rw [decompose_of_mem_ne 𝒜 hterm h]
      exact zero_mem T

end Generators

section FiniteType

variable {k : Type w} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

theorem rayGradeZeroFiniteType : Spec.RayGradeZeroFiniteType.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ hft
  obtain ⟨G, hG, hGdeg, hGgen⟩ := exists_finite_ray_generators 𝒜 (0 : ι) hft
  have h0 : ∀ g ∈ G, g ∈ 𝒜 0 := fun g hg => by
    obtain ⟨j, hj⟩ := hGdeg g hg
    rwa [smul_zero] at hj
  have heq : SetLike.GradeZero.subalgebra 𝒜 = Algebra.adjoin k G := by
    apply le_antisymm
    · intro a ha
      refine hGgen (Algebra.adjoin k G).toSubring (fun c => Subalgebra.algebraMap_mem _ c)
        Algebra.subset_adjoin 0 a ?_
      rw [smul_zero]; exact ha
    · exact Algebra.adjoin_le h0
  have hfg : (SetLike.GradeZero.subalgebra 𝒜).FG := by
    rw [heq]; exact Subalgebra.fg_def.mpr ⟨G, hG, rfl⟩
  exact (Subalgebra.fg_iff_finiteType _).mp hfg

theorem raySubringFiniteTypeOver : Spec.RaySubringFiniteTypeOver.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ χ S _ _ ℬ _ φ hft hφ
  classical
  obtain ⟨G, hG, hGdeg, hGgen⟩ := exists_finite_ray_generators 𝒜 χ hft
  let G' : Set S := φ ⁻¹' G
  have hG' : G'.Finite := hG.preimage hφ.1.injOn
  let T : Subring A := (Algebra.adjoin k G').toSubring.map (φ : S →+* A)
  have hT : ∀ (j : ℕ), ∀ a ∈ 𝒜 (j • χ), a ∈ T := by
    refine hGgen T (fun c => ⟨algebraMap k S c, Subalgebra.algebraMap_mem _ c, by simp⟩) ?_
    intro g hg
    obtain ⟨j, hj⟩ := hGdeg g hg
    obtain ⟨b, -, rfl⟩ := (hφ.2 j g).mpr hj
    exact ⟨b, Algebra.subset_adjoin hg, rfl⟩
  refine ⟨Subalgebra.fg_def.mpr ⟨G', hG', ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  rw [← sum_support_decompose ℬ b]
  refine sum_mem fun j _ => ?_
  obtain ⟨b', hb', hbb'⟩ := hT j _ ((hφ.2 j _).mp ⟨_, SetLike.coe_mem (decompose ℬ b j), rfl⟩)
  rwa [← hφ.1 hbb']

theorem raySubringFiniteType : Spec.RaySubringFiniteType.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ χ S _ τ _ _ ℬ _ φ hft hφ
  classical
  obtain ⟨G, hG, hGdeg, hGgen⟩ := exists_finite_ray_generators 𝒜 χ hft
  let G' : Set S := φ ⁻¹' G
  have hG' : G'.Finite := hG.preimage hφ.1.injOn
  let T : Subring A := (Algebra.adjoin (ℬ 0) G').toSubring.map φ
  have hT : ∀ (j : ℕ), ∀ a ∈ 𝒜 (j • χ), a ∈ T := by
    refine hGgen T (fun c => ?_) ?_
    · have hc : algebraMap k A c ∈ 𝒜 ((0 : ℕ) • χ) := by
        rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 c
      obtain ⟨b, hb0, hb⟩ := (hφ.2 0 _).mpr hc
      exact ⟨b, (Algebra.adjoin (ℬ 0) G').algebraMap_mem ⟨b, hb0⟩, hb⟩
    · intro g hg
      obtain ⟨j, hj⟩ := hGdeg g hg
      obtain ⟨b, -, rfl⟩ := (hφ.2 j g).mpr hj
      exact ⟨b, Algebra.subset_adjoin hg, rfl⟩
  refine ⟨Subalgebra.fg_def.mpr ⟨G', hG', ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  rw [← sum_support_decompose ℬ b]
  refine sum_mem fun j _ => ?_
  obtain ⟨b', hb', hbb'⟩ := hT j _ ((hφ.2 j _).mp ⟨_, SetLike.coe_mem (decompose ℬ b j), rfl⟩)
  rwa [← hφ.1 hbb']

end FiniteType

section Model

variable {k : Type w} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  (χ : ι)

/-- The pieces `A_{jχ}` of `A` along the ray `ℕ • χ`. -/
def rayPiece (j : ℕ) : Submodule k A := 𝒜 (j • χ)

instance rayPiece.gradedMonoid : SetLike.GradedMonoid (rayPiece 𝒜 χ) where
  one_mem := by
    change (1 : A) ∈ 𝒜 ((0 : ℕ) • χ)
    rw [zero_smul]
    exact SetLike.GradedOne.one_mem
  mul_mem i j a b ha hb := by
    change a * b ∈ 𝒜 ((i + j) • χ)
    rw [add_smul]
    exact SetLike.GradedMul.mul_mem ha hb

/-- The model of the ray subring: the subalgebra `Σ_j A_{jχ}` of `A`. -/
def rayAlgebra : Subalgebra k A := (DirectSum.coeAlgHom (rayPiece 𝒜 χ)).range

theorem mem_rayAlgebra_of_mem {j : ℕ} {a : A} (ha : a ∈ 𝒜 (j • χ)) : a ∈ rayAlgebra 𝒜 χ :=
  ⟨DirectSum.of (fun j => rayPiece 𝒜 χ j) j ⟨a, ha⟩, DirectSum.coeAlgHom_of _ _ _⟩

/-- The degree-`j` piece of the model: the elements of `Σ_j A_{jχ}` lying in `A_{jχ}`. -/
def rayGrading (j : ℕ) : Submodule k (rayAlgebra 𝒜 χ) :=
  (𝒜 (j • χ)).comap (rayAlgebra 𝒜 χ).val.toLinearMap

theorem mem_rayGrading {j : ℕ} {s : rayAlgebra 𝒜 χ} :
    s ∈ rayGrading 𝒜 χ j ↔ (s : A) ∈ 𝒜 (j • χ) := Iff.rfl

instance rayGrading.gradedMonoid : SetLike.GradedMonoid (rayGrading 𝒜 χ) where
  one_mem := by
    change (1 : A) ∈ 𝒜 ((0 : ℕ) • χ)
    rw [zero_smul]
    exact SetLike.GradedOne.one_mem
  mul_mem i j a b ha hb := by
    change (a : A) * (b : A) ∈ 𝒜 ((i + j) • χ)
    rw [add_smul]
    exact SetLike.GradedMul.mul_mem ha hb

theorem rayGrading_iSup_eq_top : ⨆ j, rayGrading 𝒜 χ j = ⊤ := by
  classical
  have key : ∀ (x : ⨁ j, rayPiece 𝒜 χ j) (s : rayAlgebra 𝒜 χ),
      DirectSum.coeAlgHom (rayPiece 𝒜 χ) x = (s : A) → s ∈ ⨆ j, rayGrading 𝒜 χ j := by
    intro x
    induction x using DirectSum.induction_on with
    | zero =>
      intro s hs
      rw [map_zero] at hs
      rw [show s = 0 from Subtype.ext hs.symm]
      exact zero_mem _
    | of j y =>
      intro s hs
      rw [DirectSum.coeAlgHom_of] at hs
      refine Submodule.mem_iSup_of_mem j ?_
      rw [mem_rayGrading, ← hs]
      exact y.2
    | add x y hx hy =>
      intro s hs
      rw [map_add] at hs
      have : s = ⟨_, ⟨x, rfl⟩⟩ + ⟨_, ⟨y, rfl⟩⟩ := Subtype.ext hs.symm
      rw [this]
      exact add_mem (hx _ rfl) (hy _ rfl)
  rw [eq_top_iff]
  intro s _
  obtain ⟨x, hx⟩ := s.2
  exact key x s hx

theorem rayGrading_iSupIndep (hχ : Function.Injective fun j : ℕ => j • χ) :
    iSupIndep (rayGrading 𝒜 χ) := by
  intro j
  rw [Submodule.disjoint_def]
  intro s hs hs'
  have ind := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep (j • χ)
  rw [Submodule.disjoint_def] at ind
  apply Subtype.ext
  refine ind (s : A) hs ?_
  have hle : (⨆ i, ⨆ (_ : i ≠ j), rayGrading 𝒜 χ i).map (rayAlgebra 𝒜 χ).val.toLinearMap ≤
      ⨆ d, ⨆ (_ : d ≠ j • χ), 𝒜 d := by
    simp_rw [Submodule.map_iSup]
    exact iSup₂_le fun i hi =>
      Submodule.map_comap_le _ _ |>.trans (le_iSup₂_of_le (i • χ) (hχ.ne hi) le_rfl)
  exact hle (Submodule.mem_map_of_mem hs')

/-- The grading of the model, for `χ` with `j ↦ j • χ` injective. -/
@[instance_reducible]
noncomputable def rayGrading.gradedAlgebra (hχ : Function.Injective fun j : ℕ => j • χ) :
    GradedAlgebra (rayGrading 𝒜 χ) where
  toDecomposition := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (rayGrading_iSupIndep 𝒜 χ hχ) (rayGrading_iSup_eq_top 𝒜 χ)).chooseDecomposition

end Model

theorem raySubringExists : Spec.RaySubringExists.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ χ hχ
  refine ⟨rayAlgebra 𝒜 χ, inferInstance, inferInstance, rayGrading 𝒜 χ,
    rayGrading.gradedAlgebra 𝒜 χ hχ, (rayAlgebra 𝒜 χ).val, Subtype.val_injective,
    fun j a => ⟨?_, fun ha => ⟨⟨a, mem_rayAlgebra_of_mem 𝒜 χ ha⟩, ha, rfl⟩⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact hb

end QHKernels.RouteC

end
