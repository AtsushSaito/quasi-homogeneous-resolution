module

/-
StructureSheaf/Step.lean — (S-Step) in degree `0` (Proposition 4.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md): `routeCStepCechIff`, and the consequences
`routeCReachCechIff`, `routeCTheoremO`, `hypersurfaceRationalO`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.StructureSheaf.StepCore
public import QHKernels.StructureSheaf.StepRadical
public import QHKernels.StructureSheaf.Reach
public import QHKernels.StructureSheaf.TheoremO
public import QHKernels.StructureSheaf.Hypersurface

@[expose] public section

namespace QHKernels.RationalO

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees

universe u v w

/-- Two families, on two index types, of non-zero homogeneous elements generating ideals with the
same radical: the multidegree-`0` complexes are exact at the same positions. -/
theorem degZero_exact_radical_iff' {B : Type*} [CommRing B] {𝔐 : Type*} [AddCommGroup 𝔐]
    [DecidableEq 𝔐] {S : Type*} [SetLike S B] [AddSubgroupClass S B] {ℬ : 𝔐 → S} [GradedRing ℬ]
    {L : Type*} [Field L] {ι : B →+* L} (hι : Function.Injective ι)
    {J J' : Type} [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J']
    {b : J → B} {δ : J → 𝔐} (hb : ∀ j, b j ∈ ℬ (δ j))
    {b' : J' → B} {δ' : J' → 𝔐} (hb' : ∀ j, b' j ∈ ℬ (δ' j))
    {U : Finset J} {U' : Finset J'} (h0 : ∀ j ∈ U, b j ≠ 0) (h0' : ∀ j ∈ U', b' j ≠ 0)
    (hrad : (Ideal.span (b '' (U : Set J))).radical =
      (Ideal.span (b' '' (U' : Set J'))).radical) (p : ℕ) :
    AmbCechExactOn U (degZero ℬ ι b δ) p ↔ AmbCechExactOn U' (degZero ℬ ι b' δ') p := by
  classical
  let inl' : J → J ⊕ₗ J' := fun j => toLex (Sum.inl j)
  let inr' : J' → J ⊕ₗ J' := fun j => toLex (Sum.inr j)
  have hinl : StrictMono inl' := Sum.Lex.inl_strictMono
  have hinr : StrictMono inr' := Sum.Lex.inr_strictMono
  let G : J ⊕ₗ J' → B := fun x => Sum.elim b b' (ofLex x)
  let Δ : J ⊕ₗ J' → 𝔐 := fun x => Sum.elim δ δ' (ofLex x)
  have hG : ∀ x, G x ∈ ℬ (Δ x) := by
    intro x
    rcases x with j | j
    · exact hb j
    · exact hb' j
  have h1 := degZero_exact_image ℬ ι G Δ inl' hinl U p
  have h2 := degZero_exact_image ℬ ι G Δ inr' hinr U' p
  refine h1.symm.trans (Iff.trans ?_ h2)
  refine degZero_exact_radical_iff hι hG ?_ ?_ ?_ p
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact h0 j hj
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact h0' j hj
  · have e1 : G '' ((Finset.image inl' U : Finset (J ⊕ₗ J')) : Set (J ⊕ₗ J')) =
        b '' (U : Set J) := by
      rw [Finset.coe_image, Set.image_image]
      rfl
    have e2 : G '' ((Finset.image inr' U' : Finset (J ⊕ₗ J')) : Set (J ⊕ₗ J')) =
        b' '' (U' : Set J') := by
      rw [Finset.coe_image, Set.image_image]
      rfl
    rw [e1, e2]
    exact hrad

theorem eq_zero_of_C_mul_T_eq_zero {A : Type*} [CommRing A] {z : A} {n : ℤ}
    (h : (C z * T n : A[T;T⁻¹]) = 0) : z = 0 := by
  have h1 : (C z : A[T;T⁻¹]) = C z * T n * T (-n) := by
    rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [h, zero_mul] at h1
  have := congrArg (fun f : A[T;T⁻¹] => f.coeff 0) h1
  simpa using this

/-- A homogeneous element with `ω ≠ 0` lies in every ideal containing the generators with
`ω ≠ 0`. -/
theorem mem_of_gen_weight_ne_zero {k : Type u} [CommRing k] {A : Type u} [CommRing A]
    [Algebra k A] {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A)
    [GradedAlgebra 𝒜] {r : ℕ} (ω : ι →+ ZMod r) {J : Type} (x : J → A) (d : J → ι)
    (hx : ∀ i, x i ∈ 𝒜 (d i)) (hgen : Algebra.adjoin k (Set.range x) = ⊤) (I : Ideal A)
    (hI : ∀ i, ω (d i) ≠ 0 → x i ∈ I) (m : ι) (z : A) (hz : z ∈ 𝒜 m) (hm : ω m ≠ 0) :
    z ∈ I := by
  have hlist : ∀ l : List (ι × A), GenList x d l → ω (ldeg l) ≠ 0 → lprod l ∈ I := by
    intro l
    induction l with
    | nil =>
      intro _ h
      exact absurd (by simp) h
    | cons q l ih =>
      intro hl h
      obtain ⟨i, rfl⟩ := hl _ List.mem_cons_self
      rw [lprod_cons]
      by_cases hi : ω (d i) = 0
      · refine Ideal.mul_mem_left _ _ (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_)
        rw [ldeg_cons, map_add, hi, zero_add] at h
        exact h
      · exact Ideal.mul_mem_right _ _ (hI i hi)
  have key : Submodule.span k {a | ∃ l, GenList x d l ∧ lprod l = a} ≤
      (I.restrictScalars k).comap (GradedAlgebra.proj 𝒜 m) := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨l, hl, rfl⟩
    change GradedAlgebra.proj 𝒜 m (lprod l) ∈ I
    rw [GradedAlgebra.proj_apply]
    by_cases hlm : ldeg l = m
    · subst hlm
      rw [DirectSum.decompose_of_mem_same 𝒜 (lprod_mem 𝒜 (hl.lHom 𝒜 hx))]
      exact hlist l hl hm
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (lprod_mem 𝒜 (hl.lHom 𝒜 hx)) hlm]
      exact zero_mem _
  have h1 := key (top_le_span_genList x d hgen (Submodule.mem_top (x := z)))
  change GradedAlgebra.proj 𝒜 m z ∈ I at h1
  rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz] at h1

/-- (S-Step) in degree `0`. -/
theorem routeCStepCechIff : Spec.RouteCStepCechIff.{u} := by
  classical
  intro k _ R _ _ Ρ s hv hΡ D J _ _ F m J' _ _ F' m' hF hF' p
  have := Fintype.ofFinite J
  have := Fintype.ofFinite J'
  have hNZ := RouteCStep_neZero D
  have hvn : D.next.Valid Ρ := (routeCStepValid k R Ρ s hv D).1
  have hdomA : IsDomain s.A := hv.1.isDomain
  have hdomB : IsDomain D.B := hvn.1.isDomain
  have hfinJ : Finite s.J := hv.1.finite_gen
  have := Fintype.ofFinite s.J
  obtain ⟨G', rfl⟩ : ∃ G' : J' → D.B, G' = F' := ⟨F', rfl⟩
  have hF'' : IsRayGenerators D.ℬ D.χ' G' m' := hF'
  change RayCechExactAt s.𝒜 s.χ F m p ↔ RayCechExactAt D.ℬ D.χ' G' m' p
  have hιL : Function.Injective (algebraMap s.A[T;T⁻¹] (FractionRing s.A[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  have hC : Function.Injective (C : s.A →+* s.A[T;T⁻¹]) := by
    intro z z' e
    have := congrArg (fun f : s.A[T;T⁻¹] => f.coeff 0) e
    simpa using this
  have hιA : Function.Injective
      ((algebraMap s.A[T;T⁻¹] (FractionRing s.A[T;T⁻¹])).comp (C : s.A →+* s.A[T;T⁻¹])) :=
    hιL.comp hC
  have hιB : Function.Injective
      ((algebraMap s.A[T;T⁻¹] (FractionRing s.A[T;T⁻¹])).comp (D.φ : D.B →+* s.A[T;T⁻¹])) :=
    hιL.comp D.isStep.1
  -- the family `h`
  obtain ⟨a, h, mh0, hh, h0, hsm, hradh⟩ :=
    exists_smooth_ray_family Ρ s hv D.r (lt_trans Nat.zero_lt_one D.one_lt)
  have hω : ∀ α, D.ω (D.r • mh0 α) = 0 := fun α => by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  choose hB hBφ using fun α => D.isStep.exists_C (hω α) (hh α)
  have hB0 : ∀ α, hB α ≠ 0 := fun α e => by
    have h1 := hBφ α
    rw [e, map_zero] at h1
    exact h0 α (hC (h1.symm.trans (map_zero C).symm))
  -- the family `y`
  let e := Fintype.equivFin {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}
  have hgen : ∀ (m : s.ι) (z : s.A), z ∈ s.𝒜 m → D.ω m ≠ 0 →
      z ∈ Ideal.span (Set.range fun β => s.x (e.symm β).1) := by
    refine mem_of_gen_weight_ne_zero s.𝒜 D.ω s.x s.d hv.1.gen_mem hv.1.gen_top _ fun i hi => ?_
    by_cases hx : s.x i = 0
    · rw [hx]
      exact zero_mem _
    · exact Ideal.subset_span ⟨e ⟨i, hi, hx⟩, by simp⟩
  have hc : 0 < Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0} := by
    by_contra hc0
    obtain ⟨ρ, hρ, hρ0⟩ := hΡ
    obtain ⟨m1, hm1⟩ := D.surjective 1
    have : Fact (1 < D.r) := ⟨D.one_lt⟩
    obtain ⟨u, hu, v, -, N, huv⟩ := hv.1.units ρ hρ m1
    have hu0 : u ≠ 0 := fun h => by
      rw [h, zero_mul] at huv
      have h2 : s.θ ρ = 0 := eq_zero_of_pow_eq_zero huv.symm
      exact hρ0 (hv.1.base_injective (h2.trans (map_zero s.θ).symm))
    have hmem := hgen m1 u hu (by rw [hm1]; exact one_ne_zero)
    have hemp : IsEmpty (Fin (Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0})) := by
      rw [Nat.pos_iff_ne_zero, not_not] at hc0
      rw [hc0]
      infer_instance
    rw [Set.range_eq_empty, Ideal.span_empty] at hmem
    exact hu0 hmem
  have hy0 : ∀ β, D.y (e.symm β).1 ≠ 0 := fun β h1 => by
    have h2 := D.map_y (e.symm β).1
    rw [h1, map_zero] at h2
    exact (e.symm β).2.2 (eq_zero_of_C_mul_T_eq_zero h2.symm)
  have core := step_core s.𝒜 D.ω D.ℬ D.φ (algebraMap s.A[T;T⁻¹] (FractionRing s.A[T;T⁻¹]))
    D.isStep D.one_lt hιL h (fun α => D.r • mh0 α) hh hω h0 hsm
    (fun β => s.x (e.symm β).1) (fun β => s.d (e.symm β).1) (fun β => hv.1.gen_mem _)
    (fun β => (e.symm β).2.1) (fun β => (e.symm β).2.2) hgen hc
    hB (fun α => ⟨(D.r • mh0 α, 0), zero_mem_stepLattice D (hω α)⟩)
    (fun α => mem_piece_of_map_eq_C D (hω α) (hh α) (hBφ α)) (fun α => rfl) hBφ
    (fun β => D.y (e.symm β).1) (fun β => D.dy (e.symm β).1)
    (fun β => y_mem_piece Ρ hv D _) (fun β => D.dy_eq _) (fun β => D.map_y _) p
  rw [rayCech_iff_degZero s.𝒜 s.χ F m hF.1 _ hιA p,
    rayCech_iff_degZero D.ℬ D.χ' G' m' hF''.1 _ hιB p]
  have sideA := degZero_exact_radical_iff' hιA hF.1 hh
    (U := Finset.univ.filter fun j => F j ≠ 0) (U' := Finset.univ)
    (fun j hj => (Finset.mem_filter.mp hj).2) (fun α _ => h0 α)
    (by
      rw [span_image_filter_ne_zero, Finset.coe_univ, Set.image_univ, hF.2, hradh]) p
  have hspan : Ideal.span {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i} =
      Ideal.span (Set.range fun q : Fin (a * Fintype.card
        {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}) =>
        hB (finProdFinEquiv.symm q).1 * D.y (e.symm (finProdFinEquiv.symm q).2).1) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro g ⟨α, i, hi, rfl⟩
      by_cases hx : s.x i = 0
      · have h2 := D.map_y i
        rw [hx, map_zero, zero_mul] at h2
        have h3 : D.y i = 0 := D.isStep.1 (h2.trans (map_zero D.φ).symm)
        rw [h3, mul_zero]
        exact zero_mem _
      · refine Ideal.subset_span ⟨finProdFinEquiv (α, e ⟨i, hi, hx⟩), ?_⟩
        simp
    · rintro g ⟨q, rfl⟩
      exact Ideal.subset_span ⟨_, _, (e.symm (finProdFinEquiv.symm q).2).2.1, rfl⟩
  have sideB := degZero_exact_radical_iff' hιB hF''.1
    (b' := fun q : Fin (a * Fintype.card {i : s.J // D.ω (s.d i) ≠ 0 ∧ s.x i ≠ 0}) =>
      hB (finProdFinEquiv.symm q).1 * D.y (e.symm (finProdFinEquiv.symm q).2).1)
    (δ' := fun q => (⟨(D.r • mh0 (finProdFinEquiv.symm q).1, 0),
      zero_mem_stepLattice D (hω _)⟩ : stepLattice D.ω) +
      D.dy (e.symm (finProdFinEquiv.symm q).2).1)
    (fun q => SetLike.mul_mem_graded (mem_piece_of_map_eq_C D (hω _) (hh _) (hBφ _))
      (y_mem_piece Ρ hv D _))
    (U := Finset.univ.filter fun j => G' j ≠ 0) (U' := Finset.univ)
    (fun j hj => (Finset.mem_filter.mp hj).2) (fun q _ => mul_ne_zero (hB0 _) (hy0 _))
    (by
      rw [span_image_filter_ne_zero, Finset.coe_univ, Set.image_univ, hF''.2, ← hspan]
      exact (step_radical Ρ s hv D h (fun α => D.r • mh0 α) hh hω hradh hB hBφ).symm) p
  exact sideA.trans (core.symm.trans sideB.symm)

/-- (S-Step) along `RouteCReach`. -/
theorem routeCReachCechIff : Spec.RouteCReachCechIff.{u} :=
  routeCReachCechIff_assuming_step_radical routeCStepCechIff.{u} locCechRadicalIff.{u, 0, u}

/-- Theorem O for the named `X′`. -/
theorem routeCTheoremO : Spec.RouteCTheoremO.{u} :=
  routeCTheoremO_assuming_reach routeCReachCechIff.{u}

/-- The hypersurface theorem, O side. -/
theorem hypersurfaceRationalO : Spec.HypersurfaceRationalO.{u} :=
  hypersurfaceRationalO_of_theoremO routeCTheoremO.{u}

end QHKernels.RationalO

end
