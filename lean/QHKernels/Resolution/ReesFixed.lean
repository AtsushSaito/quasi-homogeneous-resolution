module

/-
Resolution/ReesFixed.lean — proofs for Spec/RouteCRees.lean, parts (ii) and (iii) (task T054 = M3 of
lean/PLAN-scheme-M.md; note docs/notes-ja/route-c-proof-2026-12-10.md §7, stages 4 and 5 (i)).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `proj_of_mem`, `sub_proj_zero_mem`, `proj_zero_mul_sub_mem_sq`, `proj_zero_mem_sq`: the
  degree-0 projection is a ring map modulo `I²` and sends `I` into `I²`.
* `projDerivation`: for a derivation `d` into a module killed by `I`, `a ↦ d (a_c)` is a
  derivation.
* `fixedIdeal_fg`: `I` is finitely generated if `A` is of finite type.
* Targets `fixedLocusFormallySmooth`, `fixedLocusSmooth`, `fixedIdealDegreeZeroLeSq`,
  `fixedCotangentGraded`, `fixedConormalSplit`.
-/
public import QHKernels.Spec.RouteCRees
public import QHKernels.Resolution.Ray
public import Mathlib.RingTheory.FinitePresentation

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Algebra TensorProduct
open QHKernels.Spec (fixedIdeal)

universe u v

section Monoid

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddMonoid ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

theorem proj_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) (j : ι) :
    GradedAlgebra.proj 𝒜 j a = if i = j then a else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h; exact decompose_of_mem_same 𝒜 ha
  · exact decompose_of_mem_ne 𝒜 ha h

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem mem_fixedIdeal_of_mem {c : ι} (hc : c ≠ 0) {a : A} (ha : a ∈ 𝒜 c) : a ∈ fixedIdeal 𝒜 :=
  Ideal.subset_span ⟨c, hc, ha⟩

theorem sub_proj_zero_mem (a : A) : a - GradedAlgebra.proj 𝒜 0 a ∈ fixedIdeal 𝒜 := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rw [proj_of_mem 𝒜 m.2]
    split_ifs with h
    · simp
    · simpa using mem_fixedIdeal_of_mem 𝒜 h m.2
  | add a b ha hb =>
    have e : a + b - GradedAlgebra.proj 𝒜 0 (a + b) =
        (a - GradedAlgebra.proj 𝒜 0 a) + (b - GradedAlgebra.proj 𝒜 0 b) := by
      rw [map_add]; ring
    rw [e]; exact add_mem ha hb

theorem proj_zero_mul_sub_mem_sq (a b : A) :
    GradedAlgebra.proj 𝒜 0 (a * b) - GradedAlgebra.proj 𝒜 0 a * GradedAlgebra.proj 𝒜 0 b ∈
      fixedIdeal 𝒜 ^ 2 := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    induction b using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j n =>
      rw [proj_of_mem 𝒜 m.2, proj_of_mem 𝒜 n.2, proj_of_mem 𝒜 (SetLike.GradedMul.mul_mem m.2 n.2)]
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · simp [hi, hj]
        · simp [hi, hj]
      · by_cases hij : i + j = 0
        · have hj : j ≠ 0 := fun h => hi (by simpa [h] using hij)
          simp only [hij, hi, ↓reduceIte, zero_mul, sub_zero]
          rw [pow_two]
          exact Ideal.mul_mem_mul (mem_fixedIdeal_of_mem 𝒜 hi m.2) (mem_fixedIdeal_of_mem 𝒜 hj n.2)
        · simp [hij, hi]
    | add b b' hb hb' =>
      have e : GradedAlgebra.proj 𝒜 0 ((m : A) * (b + b')) -
          GradedAlgebra.proj 𝒜 0 (m : A) * GradedAlgebra.proj 𝒜 0 (b + b') =
          (GradedAlgebra.proj 𝒜 0 ((m : A) * b) -
            GradedAlgebra.proj 𝒜 0 (m : A) * GradedAlgebra.proj 𝒜 0 b) +
          (GradedAlgebra.proj 𝒜 0 ((m : A) * b') -
            GradedAlgebra.proj 𝒜 0 (m : A) * GradedAlgebra.proj 𝒜 0 b') := by
        rw [mul_add, map_add, map_add]; ring
      rw [e]; exact add_mem hb hb'
  | add a a' ha ha' =>
    have e : GradedAlgebra.proj 𝒜 0 ((a + a') * b) -
        GradedAlgebra.proj 𝒜 0 (a + a') * GradedAlgebra.proj 𝒜 0 b =
        (GradedAlgebra.proj 𝒜 0 (a * b) - GradedAlgebra.proj 𝒜 0 a * GradedAlgebra.proj 𝒜 0 b) +
        (GradedAlgebra.proj 𝒜 0 (a' * b) -
          GradedAlgebra.proj 𝒜 0 a' * GradedAlgebra.proj 𝒜 0 b) := by
      rw [add_mul, map_add, map_add]; ring
    rw [e]; exact add_mem ha ha'

theorem proj_zero_one : GradedAlgebra.proj 𝒜 0 (1 : A) = 1 := by
  rw [proj_of_mem 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))]; simp

theorem proj_zero_mem_sq {a : A} (ha : a ∈ fixedIdeal 𝒜) :
    GradedAlgebra.proj 𝒜 0 a ∈ fixedIdeal 𝒜 ^ 2 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, hx⟩ := hx
    rw [proj_of_mem 𝒜 hx]; simp [hc]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul b x hx' hx =>
    have h1 := proj_zero_mul_sub_mem_sq 𝒜 b x
    have h2 : GradedAlgebra.proj 𝒜 0 b * GradedAlgebra.proj 𝒜 0 x ∈ fixedIdeal 𝒜 ^ 2 :=
      Ideal.mul_mem_left _ _ hx
    simpa [smul_eq_mul] using add_mem h1 h2

/-- For a derivation `d` with values in a module killed by `I`, `a ↦ d (a_c)` is a derivation. -/
noncomputable def projDerivation {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] (d : Derivation k A M)
    (hM : ∀ x ∈ fixedIdeal 𝒜, ∀ m : M, x • m = 0) (c : ι) : Derivation k A M :=
  Derivation.mk' (d.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 c) (by
    intro a b
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
    induction a using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i m =>
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous j n =>
        rw [proj_of_mem 𝒜 m.2, proj_of_mem 𝒜 n.2,
          proj_of_mem 𝒜 (SetLike.GradedMul.mul_mem m.2 n.2)]
        simp only [apply_ite d, map_zero, Derivation.leibniz, smul_ite, smul_zero]
        by_cases hi : i = 0
        · by_cases hj : j = 0
          · subst hi hj
            simp only [add_zero]
            split_ifs <;> simp
          · have hn : ∀ x : M, (n : A) • x = 0 := hM _ (mem_fixedIdeal_of_mem 𝒜 hj n.2)
            subst hi
            simp only [zero_add, hn, add_zero]
            split_ifs <;> simp
        · have hm : ∀ x : M, (m : A) • x = 0 := hM _ (mem_fixedIdeal_of_mem 𝒜 hi m.2)
          by_cases hj : j = 0
          · subst hj
            simp only [add_zero, hm, zero_add]
            split_ifs <;> simp
          · have hn : ∀ x : M, (n : A) • x = 0 := hM _ (mem_fixedIdeal_of_mem 𝒜 hj n.2)
            simp [hm, hn]
      | add b b' hb hb' =>
        simp only [mul_add, map_add, smul_add, add_smul] at hb hb' ⊢
        rw [hb, hb']; abel
    | add a a' ha ha' =>
      simp only [add_mul, map_add, smul_add, add_smul] at ha ha' ⊢
      rw [ha, ha']; abel)

@[simp]
theorem projDerivation_apply {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] (d : Derivation k A M)
    (hM : ∀ x ∈ fixedIdeal 𝒜, ∀ m : M, x • m = 0) (c : ι) (a : A) :
    projDerivation 𝒜 d hM c a = d (GradedAlgebra.proj 𝒜 c a) := rfl

end Monoid

theorem fixedLocusFormallySmooth : Spec.FixedLocusFormallySmooth.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ _
  rw [FormallySmooth.iff_comp_surjective]
  intro C _ _ N hN g
  obtain ⟨ψ, hψ⟩ := FormallySmooth.comp_surjective k A N hN (g.comp (Ideal.Quotient.mkₐ k _))
  have hψ' : ∀ a, Ideal.Quotient.mk N (ψ a) = g (Ideal.Quotient.mk _ a) := fun a =>
    congrArg (fun f : A →ₐ[k] C ⧸ N => f a) hψ
  have hI : ∀ x ∈ fixedIdeal 𝒜, ψ x ∈ N := by
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, hψ', Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hI2 : ∀ x ∈ fixedIdeal 𝒜 ^ 2, ψ x = 0 := by
    intro x hx
    have : ψ x ∈ N ^ 2 := by
      have := Ideal.mem_map_of_mem (ψ : A →+* C) hx
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hI) 2 this
    rw [hN] at this
    exact this
  let χ : A →ₐ[k] C := AlgHom.ofLinearMap (ψ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 0)
    (by change ψ (GradedAlgebra.proj 𝒜 0 1) = 1; rw [proj_zero_one, map_one]) (by
      intro a b
      have := hI2 _ (proj_zero_mul_sub_mem_sq 𝒜 a b)
      simpa [sub_eq_zero] using this)
  have hχ : ∀ a, χ a = ψ (GradedAlgebra.proj 𝒜 0 a) := fun a => rfl
  refine ⟨Ideal.Quotient.liftₐ _ χ fun a ha => by rw [hχ]; exact hI2 _ (proj_zero_mem_sq 𝒜 ha), ?_⟩
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk N (ψ (a - GradedAlgebra.proj 𝒜 0 a)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI _ (sub_proj_zero_mem 𝒜 a))
  rw [map_sub, map_sub, sub_eq_zero] at h1
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  change Ideal.Quotient.mk N (χ a) = _
  rw [hχ, ← h1, hψ']

theorem fixedIdealDegreeZeroLeSq : Spec.FixedIdealDegreeZeroLeSq.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ a ha ha0
  have := proj_zero_mem_sq 𝒜 ha
  simpa [proj_of_mem 𝒜 ha0] using this

theorem fixedCotangentGraded : Spec.FixedCotangentGraded.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ c
  refine ⟨projDerivation 𝒜
    ((TensorProduct.mk A (A ⧸ fixedIdeal 𝒜) Ω[A⁄k] 1).compDer (KaehlerDifferential.D k A)) ?_ c,
    fun a => rfl⟩
  intro x hx m
  refine TensorProduct.inductionOn m (fun y ω => ?_) (fun y z hy hz => ?_)
  · rw [TensorProduct.smul_tmul', Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul, zero_tmul]
  · rw [smul_add, hy, hz, add_zero]

theorem fixedConormalSplit : Spec.FixedConormalSplit.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ _
  have := fixedLocusFormallySmooth k A ι 𝒜 inferInstance
  exact (Algebra.FormallySmooth.iff_split_injection (R := k) (P := A)
    (A := A ⧸ fixedIdeal 𝒜) Ideal.Quotient.mk_surjective).mp this

section Group

variable {k : Type*} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

/-- If `A` is generated by homogeneous `x i`, every homogeneous element of non-zero degree is in
the ideal generated by the `x i` of non-zero degree. -/
theorem mem_span_of_generators {ι₀ : Type*} (x : ι₀ → A) (deg : ι₀ → ι)
    (hx : ∀ i, x i ∈ 𝒜 (deg i)) (hgen : Algebra.adjoin k (Set.range x) = ⊤) (a : A) :
    ∀ c, c ≠ 0 → GradedAlgebra.proj 𝒜 c a ∈
      Ideal.span (Set.range fun i : {i // deg i ≠ 0} => x i) := by
  classical
  have ha : a ∈ Algebra.adjoin k (Set.range x) := hgen ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro c hc
    rw [proj_of_mem 𝒜 (hx i)]
    split_ifs with h
    · exact Ideal.subset_span ⟨⟨i, h ▸ hc⟩, rfl⟩
    · exact zero_mem _
  | algebraMap t =>
    intro c hc
    rw [proj_of_mem 𝒜 (SetLike.algebraMap_mem_graded 𝒜 t)]; simp [Ne.symm hc]
  | add y z _ _ hy hz => intro c hc; rw [map_add]; exact add_mem (hy c hc) (hz c hc)
  | mul y z _ _ hy hz =>
    intro c hc
    rw [← sum_support_decompose 𝒜 y, ← sum_support_decompose 𝒜 z, Finset.sum_mul_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_sum]
    refine sum_mem fun j _ => ?_
    rw [proj_of_mem 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _))]
    split_ifs with h
    · by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj => hc (by rw [← h, hi, hj, add_zero])
        exact Ideal.mul_mem_left _ _ (hz j hj)
      · exact Ideal.mul_mem_right _ _ (hy i hi)
    · exact zero_mem _

theorem fixedIdeal_eq_span_generators {ι₀ : Type*} (x : ι₀ → A) (deg : ι₀ → ι)
    (hx : ∀ i, x i ∈ 𝒜 (deg i)) (hgen : Algebra.adjoin k (Set.range x) = ⊤) :
    fixedIdeal 𝒜 = Ideal.span (Set.range fun i : {i // deg i ≠ 0} => x i) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro a ⟨c, hc, ha⟩
    have := mem_span_of_generators 𝒜 x deg hx hgen a c hc
    simpa [proj_of_mem 𝒜 ha] using this
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact mem_fixedIdeal_of_mem 𝒜 i.2 (hx i)

theorem fixedIdeal_fg (hft : Algebra.FiniteType k A) : (fixedIdeal 𝒜).FG := by
  obtain ⟨ι₀, _, x, deg, hx, hgen⟩ := exists_fintype_homogeneous_generators 𝒜 hft
  rw [fixedIdeal_eq_span_generators 𝒜 x deg hx hgen]
  exact Submodule.fg_span (Set.finite_range _)

end Group

theorem fixedLocusSmooth : Spec.FixedLocusSmooth.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ hA
  have := fixedLocusFormallySmooth k A ι 𝒜 inferInstance
  have : Algebra.FinitePresentation k (A ⧸ fixedIdeal 𝒜) :=
    Algebra.FinitePresentation.quotient (fixedIdeal_fg 𝒜 inferInstance)
  exact ⟨inferInstance, inferInstance⟩

end QHKernels.RouteC

end
