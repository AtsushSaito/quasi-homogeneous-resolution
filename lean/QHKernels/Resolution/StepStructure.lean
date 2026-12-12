module

/-
Resolution/StepStructure.lean — proofs of `Spec.StepGenerators`, `Spec.StepAdjoin`,
`Spec.StepFiniteType`, `Spec.StepGradeZero`, `Spec.StepOffCentreLaurent` (task T055, milestone M4
of lean/PLAN-scheme-M.md; Lemma S1 of docs/notes-ja/route-c-proof-2026-12-10.md), and the
toolkit for an arbitrary model `(B, ℬ, φ)` of the step.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Resolution.StepBasic
public import QHKernels.Resolution.Ray

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w w₁

section Toolkit

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] {𝒜 : ι → Submodule k A} [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] {ω : ι →+ ZMod r}
  {B : Type w} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  {φ : B →ₐ[k] A[T;T⁻¹]}

theorem _root_.QHKernels.Spec.IsStep.exists_mem (h : IsStep 𝒜 ω ℬ φ) {m : ι} {n : ℤ} (hmn : (m, n) ∈ stepLattice ω)
    {a : A} (ha : a ∈ 𝒜 m) (ha' : a ∈ stepFiltration 𝒜 ω n) :
    ∃ b ∈ ℬ ⟨(m, n), hmn⟩, φ b = C a * T n :=
  (h.2 ⟨(m, n), hmn⟩ _).2 ⟨a, ha, ha', rfl⟩

theorem _root_.QHKernels.Spec.IsStep.of_mem (h : IsStep 𝒜 ω ℬ φ) {p : stepLattice ω} {b : B} (hb : b ∈ ℬ p) :
    ∃ a ∈ 𝒜 p.1.1, a ∈ stepFiltration 𝒜 ω p.1.2 ∧ C a * T p.1.2 = φ b :=
  (h.2 p _).1 ⟨b, hb, rfl⟩

theorem neg_r_mem : ((0 : ι), -(r : ℤ)) ∈ stepLattice ω := by
  rw [mem_stepLattice]; simp

theorem stepWeight_add_mem (m : ι) (j : ℤ) : (m, stepWeight ω m + r * j) ∈ stepLattice ω := by
  rw [mem_stepLattice]; simp [stepWeight_cast]

/-- The element `y_a`. -/
theorem _root_.QHKernels.Spec.IsStep.exists_y (h : IsStep 𝒜 ω ℬ φ) {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    ∃ y ∈ ℬ ⟨(m, stepWeight ω m), stepWeight_mem ω m⟩, φ y = C a * T (stepWeight ω m) :=
  h.exists_mem _ ha (mem_stepFiltration_of_mem 𝒜 ω ha)

/-- The element `τ″`. -/
theorem _root_.QHKernels.Spec.IsStep.exists_tau (h : IsStep 𝒜 ω ℬ φ) :
    ∃ τ ∈ ℬ ⟨(0, -(r : ℤ)), neg_r_mem⟩, φ τ = T (-(r : ℤ)) := by
  obtain ⟨b, hb, hφ⟩ := h.exists_mem (neg_r_mem (ω := ω)) (a := 1) SetLike.GradedOne.one_mem
    (one_mem_stepFiltration 𝒜 ω (by simp))
  exact ⟨b, hb, by rw [hφ, map_one, one_mul]⟩

/-- An element `a t^n` with `a` homogeneous and `n ≤ ω(a)`, `n ≡ ω(a)`. -/
theorem _root_.QHKernels.Spec.IsStep.exists_of_le (h : IsStep 𝒜 ω ℬ φ) {m : ι} {n : ℤ} (hmn : (m, n) ∈ stepLattice ω)
    {a : A} (ha : a ∈ 𝒜 m) (hn : n ≤ stepWeight ω m) :
    ∃ b ∈ ℬ ⟨(m, n), hmn⟩, φ b = C a * T n :=
  h.exists_mem hmn ha (mem_stepFiltration_of_mem_of_le 𝒜 ω ha hn)

end Toolkit

section Generators

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

/-- Projection to a degree of a combination of products of lists. -/
theorem mem_span_lprod_of_mem {Q : List (ι × A) → Prop} (hQ : ∀ l, Q l → LHom 𝒜 l) {m : ι}
    {a : A} (ha : a ∈ 𝒜 m) (ha' : a ∈ Submodule.span k {x | ∃ l, Q l ∧ lprod l = x}) :
    a ∈ Submodule.span k {x | ∃ l, Q l ∧ ldeg l = m ∧ lprod l = x} := by
  have key : Submodule.span k {x | ∃ l, Q l ∧ lprod l = x} ≤
      (Submodule.span k {x | ∃ l, Q l ∧ ldeg l = m ∧ lprod l = x}).comap
        (GradedAlgebra.proj 𝒜 m) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GradedAlgebra.proj_apply]
    by_cases hm : ldeg l = m
    · subst hm
      rw [DirectSum.decompose_of_mem_same 𝒜 (lprod_mem 𝒜 (hQ l hl))]
      exact Submodule.subset_span ⟨l, hl, rfl, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (lprod_mem 𝒜 (hQ l hl)) hm]
      exact zero_mem _
  have := key ha'
  rwa [Submodule.mem_comap, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
    at this

variable {J : Type w₁} (x : J → A) (d : J → ι)

/-- Lists whose entries are among the given generators. -/
def GenList (l : List (ι × A)) : Prop := ∀ p ∈ l, ∃ i, p = (d i, x i)

theorem GenList.lHom {x : J → A} {d : J → ι} (hx : ∀ i, x i ∈ 𝒜 (d i)) {l : List (ι × A)}
    (hl : GenList x d l) : LHom 𝒜 l := by
  intro p hp
  obtain ⟨i, rfl⟩ := hl p hp
  exact hx i

theorem top_le_span_genList (hgen : Algebra.adjoin k (Set.range x) = ⊤) :
    (⊤ : Submodule k A) ≤ Submodule.span k {a | ∃ l, GenList x d l ∧ lprod l = a} := by
  rw [← Algebra.top_toSubmodule, ← hgen, Algebra.adjoin_eq_span]
  refine Submodule.span_mono ?_
  intro a ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    refine ⟨[(d i, x i)], ?_, by simp⟩
    intro p hp
    exact ⟨i, List.mem_singleton.1 hp⟩
  | one => exact ⟨[], by intro p hp; simp at hp, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨l, hl, rfl⟩ := ha
    obtain ⟨l', hl', rfl⟩ := hb
    refine ⟨l ++ l', ?_, by simp⟩
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    exacts [hl p hp, hl' p hp]

/-- If `w ≡ ω m` and `0 ≤ w` then `stepWeight ω m ≤ w`. -/
theorem stepWeight_le_of_cast_eq {m : ι} {w : ℤ} (hw : (w : ZMod r) = ω m) (h0 : 0 ≤ w) :
    stepWeight ω m ≤ w := by
  by_contra hlt
  obtain ⟨j, hj⟩ := exists_nat_of_cast_eq (r := r) (n := w) (w := stepWeight ω m)
    (by rw [hw, stepWeight_cast]) (le_of_not_ge hlt)
  have hlt' := stepWeight_lt ω m
  have hr : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp at hj; omega
  · have : (r : ℤ) * 1 ≤ r * j := mul_le_mul_of_nonneg_left (by exact_mod_cast h) hr.le
    omega

variable (k) in
/-- The subalgebra generated by `τ″` and the `y_i`. -/
noncomputable abbrev genAdjoin : Subalgebra k A[T;T⁻¹] :=
  Algebra.adjoin k ({T (-(r : ℤ))} ∪ Set.range fun i => C (x i) * T (stepWeight ω (d i)))

theorem mono_genList_mem {l : List (ι × A)} (hl : GenList x d l) {n : ℤ}
    (hcast : (n : ZMod r) = ω (ldeg l)) (hn : n ≤ lwt ω l) :
    (C (lprod l) * T n : A[T;T⁻¹]) ∈ genAdjoin k ω x d := by
  obtain ⟨j, hj⟩ := exists_nat_of_cast_eq (r := r) (n := n) (w := lwt ω l)
    (by rw [hcast, lwt_cast]) hn
  rw [mono_lprod_eq ω l hj]
  refine mul_mem (pow_mem (Algebra.subset_adjoin (Or.inl rfl)) _) (Subalgebra.list_prod_mem _ ?_)
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  obtain ⟨i, rfl⟩ := hl p hp
  exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

variable {x d}

/-- `y_a` lies in the subalgebra generated by `τ″` and the `y_i`. -/
theorem y_mem_genAdjoin (hx : ∀ i, x i ∈ 𝒜 (d i)) (hgen : Algebra.adjoin k (Set.range x) = ⊤)
    {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    (C a * T (stepWeight ω m) : A[T;T⁻¹]) ∈ genAdjoin k ω x d := by
  have h1 := mem_span_lprod_of_mem 𝒜 (Q := GenList x d) (fun l hl => hl.lHom 𝒜 hx) ha
    (top_le_span_genList x d hgen Submodule.mem_top)
  have key : Submodule.span k {y | ∃ l, GenList x d l ∧ ldeg l = m ∧ lprod l = y} ≤
      (Subalgebra.toSubmodule (genAdjoin k ω x d)).comap (monoL (k := k) (stepWeight ω m)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, hm, rfl⟩
    subst hm
    change (C (lprod l) * T (stepWeight ω (ldeg l)) : A[T;T⁻¹]) ∈ genAdjoin k ω x d
    exact mono_genList_mem ω x d hl (stepWeight_cast ω _)
      (stepWeight_le_of_cast_eq ω (lwt_cast ω l) (lwt_nonneg ω l))
  exact key h1

/-- `a t^n ∈ k[τ″, y_i]` for `(m, n) ∈ M″`, `a ∈ (I_n)_m`. -/
theorem mono_mem_genAdjoin (hx : ∀ i, x i ∈ 𝒜 (d i)) (hgen : Algebra.adjoin k (Set.range x) = ⊤)
    {m : ι} {n : ℤ} (hmn : (m, n) ∈ stepLattice ω) {a : A} (ha : a ∈ 𝒜 m)
    (ha' : a ∈ stepFiltration 𝒜 ω n) : (C a * T n : A[T;T⁻¹]) ∈ genAdjoin k ω x d := by
  have h1 := mem_span_of_mem_stepFiltration 𝒜 ω ha ha'
  have key : Submodule.span k {y | ∃ l : List (ι × A), LHom 𝒜 l ∧ n ≤ lwt ω l ∧ ldeg l = m ∧
      lprod l = y} ≤ (Subalgebra.toSubmodule (genAdjoin k ω x d)).comap (monoL (k := k) n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, hn, hm, rfl⟩
    subst hm
    obtain ⟨j, hj⟩ := exists_nat_of_cast_eq (r := r) (n := n) (w := lwt ω l)
      (by rw [(mem_stepLattice ω).1 hmn, lwt_cast]) hn
    change (C (lprod l) * T n : A[T;T⁻¹]) ∈ genAdjoin k ω x d
    rw [mono_lprod_eq ω l hj]
    refine mul_mem (pow_mem (Algebra.subset_adjoin (Or.inl rfl)) _)
      (Subalgebra.list_prod_mem _ ?_)
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact y_mem_genAdjoin 𝒜 ω hx hgen (hl p hp)
  exact key h1

end Generators

/-- S1(3): generators of the step. -/
theorem stepGenerators : Spec.StepGenerators.{u, v, w, w₁} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h J x d hx hgen
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    classical
    rw [← DirectSum.sum_support_decompose ℬ b, map_sum]
    refine sum_mem fun p _ => ?_
    obtain ⟨a, ha, ha', hφ⟩ := h.of_mem (SetLike.coe_mem (decompose ℬ b p))
    change φ _ ∈ _
    rw [← hφ]
    exact mono_mem_genAdjoin 𝒜 ω hx hgen p.2 ha ha'
  · refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · obtain ⟨τ, -, hτ⟩ := h.exists_tau
      exact ⟨τ, hτ⟩
    · obtain ⟨y, -, hy⟩ := h.exists_y (hx i)
      exact ⟨y, hy⟩

/-- S1(2): `A″ = k[τ″, y_a]`. -/
theorem stepAdjoin : Spec.StepAdjoin.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h
  have hgen : Algebra.adjoin k (Set.range fun i : (Σ m, 𝒜 m) => (i.2 : A)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact sum_mem fun m _ => Algebra.subset_adjoin ⟨⟨m, decompose 𝒜 a m⟩, rfl⟩
  rw [stepGenerators k A ι 𝒜 r ω B ℬ φ h (Σ m, 𝒜 m) (fun i => (i.2 : A)) (fun i => i.1)
    (fun i => i.2.2) hgen]
  congr 2
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2, i.2.2, rfl⟩
  · rintro ⟨m, a, ha, rfl⟩
    exact ⟨⟨m, ⟨a, ha⟩⟩, rfl⟩

/-- S1(3): the step preserves finite type. -/
theorem stepFiniteType : Spec.StepFiniteType.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h hft
  obtain ⟨J, _, x, d, hx, hgen⟩ := exists_fintype_homogeneous_generators 𝒜 hft
  have hrange := stepGenerators k A ι 𝒜 r ω B ℬ φ h J x d hx hgen
  have hfg : (φ.range).FG := by
    have hfin : ({T (-(r : ℤ))} ∪ Set.range fun i => C (x i) * T (stepWeight ω (d i)) :
        Set A[T;T⁻¹]).Finite := (Set.finite_singleton _).union (Set.finite_range _)
    rw [hrange, ← hfin.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have : Algebra.FiniteType k φ.range := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FiniteType.equiv this (AlgEquiv.ofInjective φ h.1).symm

/-- S1(6): the pieces of degree `(m, 0)`. -/
theorem stepGradeZero : Spec.StepGradeZero.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ φ h p hp y
  rw [h.2 p y]
  constructor
  · rintro ⟨a, ha, -, rfl⟩
    exact ⟨a, ha, by rw [hp, T_zero, mul_one]⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_, by rw [hp, T_zero, mul_one]⟩
    rw [hp, stepFiltration_eq_top 𝒜 ω le_rfl]
    exact Submodule.mem_top

/-- (e), ring form. -/
theorem stepOffCentreLaurent : Spec.StepOffCentreLaurent.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ φ h p a ha
  have hr : (1 : ℤ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hmem : (p.1.1, p.1.2 + r * (-(p.1.2.toNat : ℤ))) ∈ stepLattice ω := by
    rw [mem_stepLattice]
    simpa using (mem_stepLattice' ω).1 p.2
  have hle : p.1.2 + r * (-(p.1.2.toNat : ℤ)) ≤ 0 := by
    have h1 : p.1.2 ≤ (p.1.2.toNat : ℤ) := Int.self_le_toNat _
    have h2 : (1 : ℤ) * (p.1.2.toNat : ℤ) ≤ r * (p.1.2.toNat : ℤ) :=
      mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg _)
    linarith
  obtain ⟨b, -, hb⟩ := h.exists_mem hmem ha
    (by rw [stepFiltration_eq_top 𝒜 ω hle]; exact Submodule.mem_top)
  refine ⟨p.1.2.toNat, b, ?_⟩
  rw [hb, T_pow, mul_assoc, ← T_add]
  congr 2
  ring

end QHKernels.RouteC

end
