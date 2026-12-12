module

/-
Resolution/StepBasic.lean — toolkit for the proofs of Spec/RouteCStep.lean (task T055, milestone M4
of lean/PLAN-scheme-M.md): lists of homogeneous elements, the filtration `I_n`, and the identity
`(a_1 ⋯ a_l) t^n = (t^{-r})^j ∏ a_i t^{ω(a_i)}` in the Laurent polynomial ring.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RouteCStep
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

universe u v

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

section Weight

variable {ι : Type*} [AddCommGroup ι] {r : ℕ} (ω : ι →+ ZMod r)

theorem stepWeight_nonneg (m : ι) : 0 ≤ stepWeight ω m := Int.natCast_nonneg _

theorem stepWeight_lt [NeZero r] (m : ι) : stepWeight ω m < r :=
  Int.ofNat_lt.2 (ZMod.val_lt _)

theorem stepWeight_cast [NeZero r] (m : ι) : ((stepWeight ω m : ℤ) : ZMod r) = ω m := by
  simp [stepWeight]

theorem stepWeight_eq_zero [NeZero r] {m : ι} : stepWeight ω m = 0 ↔ ω m = 0 := by
  rw [stepWeight, Int.natCast_eq_zero, ZMod.val_eq_zero]

theorem mem_stepLattice {m : ι} {n : ℤ} : (m, n) ∈ stepLattice ω ↔ (n : ZMod r) = ω m := by
  simp [stepLattice, AddMonoidHom.mem_ker, sub_eq_zero]

theorem mem_stepLattice' {p : ι × ℤ} : p ∈ stepLattice ω ↔ (p.2 : ZMod r) = ω p.1 :=
  mem_stepLattice ω

theorem stepWeight_mem [NeZero r] (m : ι) : (m, stepWeight ω m) ∈ stepLattice ω :=
  (mem_stepLattice ω).2 (stepWeight_cast ω m)

/-- If `n ≡ w` modulo `r` and `n ≤ w`, then `w = n + r j` with `j : ℕ`. -/
theorem exists_nat_of_cast_eq {n w : ℤ} (h : (n : ZMod r) = (w : ZMod r)) (hle : n ≤ w)
    [NeZero r] : ∃ j : ℕ, w = n + r * j := by
  have h0 : ((w - n : ℤ) : ZMod r) = 0 := by rw [Int.cast_sub, h, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have hr : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have : (r : ℤ) * q < 0 := mul_neg_of_pos_of_neg hr (not_le.1 hneg)
    omega
  refine ⟨q.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hq0]
  omega

end Weight

section Lists

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] (𝒜 : ι → Submodule k A) {r : ℕ} (ω : ι →+ ZMod r)

/-- Sum of the degrees of a list of pairs (degree, element). -/
def ldeg (l : List (ι × A)) : ι := (l.map Prod.fst).sum

/-- Sum of the weights of a list of pairs (degree, element). -/
def lwt (l : List (ι × A)) : ℤ := (l.map fun p => stepWeight ω p.1).sum

/-- Product of the elements of a list of pairs (degree, element). -/
def lprod (l : List (ι × A)) : A := (l.map Prod.snd).prod

/-- Every entry `(m, a)` of the list has `a ∈ 𝒜 m`. -/
def LHom (l : List (ι × A)) : Prop := ∀ p ∈ l, p.2 ∈ 𝒜 p.1

@[simp] theorem ldeg_nil : ldeg ([] : List (ι × A)) = 0 := rfl
@[simp] theorem lwt_nil : lwt ω ([] : List (ι × A)) = 0 := rfl
@[simp] theorem lprod_nil : lprod ([] : List (ι × A)) = 1 := rfl
@[simp] theorem ldeg_cons (p : ι × A) (l : List (ι × A)) : ldeg (p :: l) = p.1 + ldeg l := by
  simp [ldeg]
@[simp] theorem lwt_cons (p : ι × A) (l : List (ι × A)) :
    lwt ω (p :: l) = stepWeight ω p.1 + lwt ω l := by
  simp [lwt]
@[simp] theorem lprod_cons (p : ι × A) (l : List (ι × A)) : lprod (p :: l) = p.2 * lprod l := by
  simp [lprod]
@[simp] theorem ldeg_append (l l' : List (ι × A)) : ldeg (l ++ l') = ldeg l + ldeg l' := by
  simp [ldeg]
@[simp] theorem lwt_append (l l' : List (ι × A)) : lwt ω (l ++ l') = lwt ω l + lwt ω l' := by
  simp [lwt]
@[simp] theorem lprod_append (l l' : List (ι × A)) : lprod (l ++ l') = lprod l * lprod l' := by
  simp [lprod]

theorem LHom.append {l l' : List (ι × A)} (h : LHom 𝒜 l) (h' : LHom 𝒜 l') : LHom 𝒜 (l ++ l') := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  exacts [h p hp, h' p hp]

theorem LHom.singleton {m : ι} {a : A} (ha : a ∈ 𝒜 m) : LHom 𝒜 [(m, a)] := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ha

theorem lwt_nonneg (l : List (ι × A)) : 0 ≤ lwt ω l := by
  induction l with
  | nil => simp
  | cons p l ih => rw [lwt_cons]; exact add_nonneg (stepWeight_nonneg ω _) ih

theorem lwt_cast [NeZero r] (l : List (ι × A)) : ((lwt ω l : ℤ) : ZMod r) = ω (ldeg l) := by
  induction l with
  | nil => simp
  | cons p l ih => rw [lwt_cons, ldeg_cons, Int.cast_add, ih, stepWeight_cast, map_add]

variable [DecidableEq ι] [GradedAlgebra 𝒜]

theorem lprod_mem {l : List (ι × A)} (h : LHom 𝒜 l) : lprod l ∈ 𝒜 (ldeg l) := by
  induction l with
  | nil => exact SetLike.GradedOne.one_mem
  | cons p l ih =>
    rw [lprod_cons, ldeg_cons]
    exact SetLike.mul_mem_graded (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- `∏ C a_i * T (ω(a_i)) = C (∏ a_i) * T (Σ ω(a_i))`. -/
theorem prod_map_mono (l : List (ι × A)) :
    (l.map fun p => (C p.2 * T (stepWeight ω p.1) : A[T;T⁻¹])).prod
      = C (lprod l) * T (lwt ω l) := by
  induction l with
  | nil => simp [T_zero]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, lprod_cons, lwt_cons, map_mul, T_add]
    ring

/-- The key identity: `C (∏ a_i) * T n = T (-r) ^ j * ∏ (C a_i * T (ω(a_i)))` when
`Σ ω(a_i) = n + r j`. -/
theorem mono_lprod_eq (l : List (ι × A)) {n : ℤ} {j : ℕ} (h : lwt ω l = n + r * j) :
    (C (lprod l) * T n : A[T;T⁻¹])
      = T (-(r : ℤ)) ^ j * (l.map fun p => (C p.2 * T (stepWeight ω p.1) : A[T;T⁻¹])).prod := by
  rw [prod_map_mono, T_pow, h, mul_comm (T _), mul_assoc, ← T_add]
  congr 2
  ring

end Lists

section Filtration

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] (𝒜 : ι → Submodule k A) {r : ℕ} (ω : ι →+ ZMod r)

theorem stepFiltration_eq (n : ℤ) : stepFiltration 𝒜 ω n =
    Submodule.span k {x | ∃ l : List (ι × A), LHom 𝒜 l ∧ n ≤ lwt ω l ∧ lprod l = x} := rfl

theorem lprod_mem_stepFiltration {l : List (ι × A)} (h : LHom 𝒜 l) {n : ℤ} (hn : n ≤ lwt ω l) :
    lprod l ∈ stepFiltration 𝒜 ω n :=
  Submodule.subset_span ⟨l, h, hn, rfl⟩

theorem stepFiltration_antitone {n n' : ℤ} (h : n ≤ n') :
    stepFiltration 𝒜 ω n' ≤ stepFiltration 𝒜 ω n := by
  refine Submodule.span_mono ?_
  rintro x ⟨l, hl, hn, rfl⟩
  exact ⟨l, hl, h.trans hn, rfl⟩

theorem mem_stepFiltration_of_mem {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ stepFiltration 𝒜 ω (stepWeight ω m) := by
  have := lprod_mem_stepFiltration 𝒜 ω (LHom.singleton 𝒜 ha) (n := stepWeight ω m) (by simp)
  simpa using this

theorem mul_mem_stepFiltration {a b : ℤ} {x y : A} (hx : x ∈ stepFiltration 𝒜 ω a)
    (hy : y ∈ stepFiltration 𝒜 ω b) : x * y ∈ stepFiltration 𝒜 ω (a + b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hn, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l', hl', hn', rfl⟩ := hy
      have := lprod_mem_stepFiltration 𝒜 ω (LHom.append 𝒜 hl hl') (n := a + b)
        (by rw [lwt_append]; exact add_le_add hn hn')
      rwa [lprod_append] at this
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem one_mem_stepFiltration {n : ℤ} (hn : n ≤ 0) : (1 : A) ∈ stepFiltration 𝒜 ω n :=
  Submodule.subset_span ⟨[], by simp, by simpa using hn, by simp⟩

theorem pow_mem_stepFiltration {a : ℤ} {x : A} (hx : x ∈ stepFiltration 𝒜 ω a) (j : ℕ) :
    x ^ j ∈ stepFiltration 𝒜 ω (j * a) := by
  induction j with
  | zero => simpa using one_mem_stepFiltration 𝒜 ω le_rfl
  | succ j ih =>
    rw [pow_succ]
    have := mul_mem_stepFiltration 𝒜 ω ih hx
    convert this using 2
    push_cast
    ring

variable [DecidableEq ι] [GradedAlgebra 𝒜]

theorem mem_stepFiltration_of_mem_of_le {m : ι} {a : A} (ha : a ∈ 𝒜 m) {n : ℤ}
    (hn : n ≤ stepWeight ω m) : a ∈ stepFiltration 𝒜 ω n :=
  stepFiltration_antitone 𝒜 ω hn (mem_stepFiltration_of_mem 𝒜 ω ha)

theorem stepFiltration_eq_top {n : ℤ} (hn : n ≤ 0) : stepFiltration 𝒜 ω n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact mem_stepFiltration_of_mem_of_le 𝒜 ω (SetLike.coe_mem _) (hn.trans (stepWeight_nonneg ω i))

/-- A homogeneous element of degree `m` in `I_n` is a combination of products of homogeneous
elements with weight sum `≥ n` and degree sum exactly `m`. -/
theorem mem_span_of_mem_stepFiltration {m : ι} {a : A} (ha : a ∈ 𝒜 m) {n : ℤ}
    (han : a ∈ stepFiltration 𝒜 ω n) :
    a ∈ Submodule.span k {x | ∃ l : List (ι × A), LHom 𝒜 l ∧ n ≤ lwt ω l ∧ ldeg l = m ∧
      lprod l = x} := by
  have key : stepFiltration 𝒜 ω n ≤ (Submodule.span k {x | ∃ l : List (ι × A), LHom 𝒜 l ∧
      n ≤ lwt ω l ∧ ldeg l = m ∧ lprod l = x}).comap (GradedAlgebra.proj 𝒜 m) := by
    rw [stepFiltration_eq]
    refine Submodule.span_le.2 ?_
    rintro x ⟨l, hl, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GradedAlgebra.proj_apply]
    by_cases hm : ldeg l = m
    · subst hm
      rw [DirectSum.decompose_of_mem_same 𝒜 (lprod_mem 𝒜 hl)]
      exact Submodule.subset_span ⟨l, hl, hn, rfl, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (lprod_mem 𝒜 hl) hm]
      exact zero_mem _
  have := key han
  rwa [Submodule.mem_comap, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha] at this

end Filtration

section Mono

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]

/-- `a ↦ C a * T n` as a `k`-linear map. -/
noncomputable def monoL (n : ℤ) : A →ₗ[k] A[T;T⁻¹] where
  toFun a := C a * T n
  map_add' a b := by rw [map_add, add_mul]
  map_smul' c a := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
      LaurentPolynomial.algebraMap_apply, mul_assoc]

@[simp] theorem monoL_apply (n : ℤ) (a : A) : (monoL n : A →ₗ[k] A[T;T⁻¹]) a = C a * T n := rfl

theorem coeff_C_mul_T (a : A) (n n' : ℤ) :
    (C a * T n : A[T;T⁻¹]).coeff n' = if n = n' then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem C_mul_T_injective (n : ℤ) {a b : A} (h : (C a * T n : A[T;T⁻¹]) = C b * T n) : a = b := by
  have := congrArg (fun y : A[T;T⁻¹] => y.coeff n) h
  simpa [coeff_C_mul_T] using this

end Mono

end QHKernels.RouteC

end
