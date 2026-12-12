module

/-
Resolution/StepBelow.lean — proofs of `Spec.StepBelowHomogeneous`, `Spec.StepBelowPrime`,
`Spec.StepBelowCentre` (task T055, milestone M4 of lean/PLAN-scheme-M.md; Lemma S2 of
docs/notes-ja/route-c-proof-2026-12-10.md): the ideal `P` of `A` attached to a prime `P″` of `A″`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Resolution.StepStructure
public import QHKernels.Resolution.Free

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w w₁

section Pull

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] {𝒜 : ι → Submodule k A} [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] {ω : ι →+ ZMod r}
  {B : Type w} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  {φ : B →ₐ[k] A[T;T⁻¹]}

/-- The elements `z` of `A` such that `C z` is the image of an element of `P″`. -/
def stepPull (φ : B →ₐ[k] A[T;T⁻¹]) (P'' : Ideal B) : AddSubgroup A where
  carrier := {z | ∃ b ∈ P'', φ b = C z}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb, hφ⟩ ⟨c, hc, hφ'⟩
    exact ⟨b + c, add_mem hb hc, by rw [map_add, hφ, hφ', map_add]⟩
  neg_mem' := by
    rintro x ⟨b, hb, hφ⟩
    exact ⟨-b, neg_mem hb, by rw [map_neg, hφ, map_neg]⟩

theorem mem_stepPull {P'' : Ideal B} {z : A} : z ∈ stepPull φ P'' ↔ ∃ b ∈ P'', φ b = C z :=
  Iff.rfl

theorem stepPull_mul {P'' : Ideal B} {z z' : A} (hz : z ∈ stepPull φ P'') {b' : B}
    (hb' : φ b' = C z') : z * z' ∈ stepPull φ P'' := by
  obtain ⟨b, hb, hφ⟩ := hz
  exact ⟨b * b', P''.mul_mem_right _ hb, by rw [map_mul, hφ, hb', map_mul]⟩

theorem mem_of_stepPull (h : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} {z : A} (hz : z ∈ stepPull φ P'')
    {b : B} (hb : φ b = C z) : b ∈ P'' := by
  obtain ⟨b', hb', hφ⟩ := hz
  rwa [← h.1 (hφ.trans hb.symm)]

theorem mem_stepBelow_of_pow {P'' : Ideal B} {m : ι} {a : A} (ha : a ∈ 𝒜 m)
    (h : a ^ r ∈ stepPull φ P'') : a ∈ stepBelow 𝒜 r φ P'' :=
  Ideal.subset_span ⟨⟨m, ha⟩, h⟩

/-- A homogeneous element of a degree with `ω = 0` is an element of `A″`. -/
theorem _root_.QHKernels.Spec.IsStep.exists_C (h : IsStep 𝒜 ω ℬ φ) {m : ι} (hm : ω m = 0)
    {a : A} (ha : a ∈ 𝒜 m) : ∃ b : B, φ b = C a := by
  have hmem : (m, (0 : ℤ)) ∈ stepLattice ω := by rw [mem_stepLattice, hm]; simp
  obtain ⟨b, -, hb⟩ := h.exists_mem hmem ha
    (by rw [stepFiltration_eq_top 𝒜 ω le_rfl]; exact Submodule.mem_top)
  exact ⟨b, by rw [hb, T_zero, mul_one]⟩

theorem _root_.QHKernels.Spec.IsStep.exists_C_pow (h : IsStep 𝒜 ω ℬ φ) {m : ι}
    {a : A} (ha : a ∈ 𝒜 m) : ∃ b : B, φ b = C (a ^ r) :=
  h.exists_C (m := r • m) (by rw [map_nsmul]; simp) (SetLike.pow_mem_graded r ha)

/-- `a^r = y_a^r · τ″^{ω(a)}`. -/
theorem map_y_pow_mul_tau_pow {m : ι} {a : A} {y τ : B} (hy : φ y = C a * T (stepWeight ω m))
    (hτ : φ τ = T (-(r : ℤ))) : φ (y ^ r * τ ^ (ω m).val) = C (a ^ r) := by
  rw [map_mul, map_pow, map_pow, hy, hτ, mul_pow, T_pow, T_pow, mul_assoc, ← T_add, map_pow]
  have : (r : ℤ) * stepWeight ω m + ((ω m).val : ℤ) * -(r : ℤ) = 0 := by
    rw [stepWeight]; ring
  rw [this, T_zero, mul_one]

/-- The key closure property: if `a, a'` are homogeneous of the same degree and `a^r, a'^r` lie
in `P″`, then so does `(a + a')^r` (`P″` prime). -/
theorem add_pow_mem_stepPull (h : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime) {m : ι}
    {a a' : A} (ha : a ∈ 𝒜 m) (ha' : a' ∈ 𝒜 m) (h1 : a ^ r ∈ stepPull φ P'')
    (h2 : a' ^ r ∈ stepPull φ P'') : (a + a') ^ r ∈ stepPull φ P'' := by
  obtain ⟨β, hβ⟩ := h.exists_C_pow (add_mem ha ha')
  have hsq : (a + a') ^ (2 * r) ∈ stepPull φ P'' := by
    rw [add_pow]
    refine sum_mem fun i hi => ?_
    have hi2 : i ≤ 2 * r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hchoose : φ (((2 * r).choose i : ℕ) : B) = C (((2 * r).choose i : ℕ) : A) := by
      rw [map_natCast, map_natCast]
    refine stepPull_mul ?_ hchoose
    rcases le_total r i with hi | hi
    · have hdeg : a ^ (i - r) * a' ^ (2 * r - i) ∈ 𝒜 ((i - r) • m + (2 * r - i) • m) :=
        SetLike.mul_mem_graded (SetLike.pow_mem_graded _ ha) (SetLike.pow_mem_graded _ ha')
      have hω : ω ((i - r) • m + (2 * r - i) • m) = 0 := by
        rw [← add_nsmul, show i - r + (2 * r - i) = r by omega, map_nsmul]; simp
      obtain ⟨c, hc⟩ := h.exists_C hω hdeg
      have := stepPull_mul h1 hc
      rwa [← mul_assoc, ← pow_add, show r + (i - r) = i by omega] at this
    · have hdeg : a ^ i * a' ^ (r - i) ∈ 𝒜 (i • m + (r - i) • m) :=
        SetLike.mul_mem_graded (SetLike.pow_mem_graded _ ha) (SetLike.pow_mem_graded _ ha')
      have hω : ω (i • m + (r - i) • m) = 0 := by
        rw [← add_nsmul, show i + (r - i) = r by omega, map_nsmul]; simp
      obtain ⟨c, hc⟩ := h.exists_C hω hdeg
      have := stepPull_mul h2 hc
      rwa [mul_comm, mul_assoc, ← pow_add, show r - i + r = 2 * r - i by omega] at this
  have hβ2 : φ (β ^ 2) = C ((a + a') ^ (2 * r)) := by
    rw [map_pow, hβ, ← map_pow, ← pow_mul, mul_comm]
  exact ⟨β, hP.mem_of_pow_mem 2 (mem_of_stepPull h hsq hβ2), hβ⟩

/-- The homogeneous elements of degree `m` whose `r`-th power lies in `P″`. -/
def stepBelowPiece (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime) (m : ι) :
    AddSubmonoid A where
  carrier := {a | a ∈ 𝒜 m ∧ a ^ r ∈ stepPull φ P''}
  zero_mem' := ⟨zero_mem _, by rw [zero_pow (NeZero.ne r)]; exact zero_mem _⟩
  add_mem' := fun ⟨ha, h1⟩ ⟨ha', h2⟩ =>
    ⟨add_mem ha ha', add_pow_mem_stepPull hstep hP ha ha' h1 h2⟩

theorem decompose_mem_stepBelowPiece (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime)
    {x : A} (hx : x ∈ stepBelow 𝒜 r φ P'') :
    ∀ m, (decompose 𝒜 x m : A) ∈ stepBelowPiece hstep hP m := by
  have hx' : x ∈ Submodule.span A {a | (∃ m, a ∈ 𝒜 m) ∧ ∃ b ∈ P'', φ b = C (a ^ r)} := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m0, hm0⟩, hpow⟩ := hx
    intro m
    by_cases hm : m0 = m
    · subst hm
      rw [decompose_of_mem_same 𝒜 hm0]
      exact ⟨hm0, hpow⟩
    · rw [decompose_of_mem_ne 𝒜 hm0 hm]
      exact zero_mem _
  | zero =>
    intro m
    rw [decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
    exact zero_mem _
  | add x y _ _ ihx ihy =>
    intro m
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem (ihx m) (ihy m)
  | smul c x _ ih =>
    intro m
    rw [smul_eq_mul]
    classical
    rw [← sum_support_decompose 𝒜 c, Finset.sum_mul, decompose_sum, DirectSum.sum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine sum_mem fun i _ => ?_
    have hci : (decompose 𝒜 c i : A) ∈ 𝒜 i := SetLike.coe_mem _
    have key : (decompose 𝒜 ((decompose 𝒜 c i : A) * x) m : A)
        = (decompose 𝒜 c i : A) * (decompose 𝒜 x (m - i) : A) := by
      have := coe_decompose_mul_add_of_left_mem 𝒜 (i := i) (j := m - i) (b := x) hci
      rwa [add_sub_cancel] at this
    rw [key]
    obtain ⟨hmem, hpow⟩ := ih (m - i)
    refine ⟨?_, ?_⟩
    · have := SetLike.mul_mem_graded hci hmem
      rwa [add_sub_cancel] at this
    · obtain ⟨b, hb⟩ := hstep.exists_C_pow hci
      have := stepPull_mul hpow hb
      rwa [mul_comm, ← mul_pow] at this

theorem pow_mem_stepPull_of_mem_stepBelow (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B}
    (hP : P''.IsPrime) {m : ι} {a : A} (ha : a ∈ 𝒜 m) (h : a ∈ stepBelow 𝒜 r φ P'') :
    a ^ r ∈ stepPull φ P'' := by
  have := (decompose_mem_stepBelowPiece hstep hP h m).2
  rwa [decompose_of_mem_same 𝒜 ha] at this

theorem mem_stepBelow_iff (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B}
    (hP : P''.IsPrime) {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ stepBelow 𝒜 r φ P'' ↔ a ^ r ∈ stepPull φ P'' :=
  ⟨pow_mem_stepPull_of_mem_stepBelow hstep hP ha, mem_stepBelow_of_pow ha⟩

theorem stepBelow_isHomogeneous (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime) :
    (stepBelow 𝒜 r φ P'').IsHomogeneous 𝒜 := by
  intro i x hx
  have := decompose_mem_stepBelowPiece hstep hP hx i
  exact mem_stepBelow_of_pow this.1 this.2

theorem stepBelow_ne_top (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime) :
    stepBelow 𝒜 r φ P'' ≠ ⊤ := by
  intro htop
  have h1 : (1 : A) ∈ stepBelow 𝒜 r φ P'' := by rw [htop]; exact Submodule.mem_top
  have h2 := pow_mem_stepPull_of_mem_stepBelow hstep hP SetLike.GradedOne.one_mem h1
  have h3 : (1 : B) ∈ P'' := mem_of_stepPull hstep h2 (by simp)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem stepBelow_mem_or_mem (hstep : IsStep 𝒜 ω ℬ φ) {P'' : Ideal B} (hP : P''.IsPrime)
    {x y : A} (hx : SetLike.IsHomogeneousElem 𝒜 x) (hy : SetLike.IsHomogeneousElem 𝒜 y)
    (hxy : x * y ∈ stepBelow 𝒜 r φ P'') :
    x ∈ stepBelow 𝒜 r φ P'' ∨ y ∈ stepBelow 𝒜 r φ P'' := by
  obtain ⟨m, hx⟩ := hx
  obtain ⟨m', hy⟩ := hy
  have h1 := pow_mem_stepPull_of_mem_stepBelow hstep hP (SetLike.mul_mem_graded hx hy) hxy
  obtain ⟨α, hα⟩ := hstep.exists_C_pow hx
  obtain ⟨α', hα'⟩ := hstep.exists_C_pow hy
  have h2 : α * α' ∈ P'' :=
    mem_of_stepPull hstep h1 (by rw [map_mul, hα, hα', ← map_mul, mul_pow])
  rcases hP.mem_or_mem h2 with h | h
  · exact Or.inl (mem_stepBelow_of_pow hx ⟨α, h, hα⟩)
  · exact Or.inr (mem_stepBelow_of_pow hy ⟨α', h, hα'⟩)

end Pull

/-- A homogeneous ideal that is prime on homogeneous elements is prime, when the grading group
has a ℤ-basis (the order needed by Mathlib is put on the group inside the proof). -/
theorem isPrime_of_homogeneous_of_basis {A ι σ κ : Type*} [CommRing A] [AddCommGroup ι]
    [inst : DecidableEq ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    (b : Module.Basis κ ℤ ι) {I : Ideal A} (hI : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤)
    (hmul : ∀ {x y : A}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime := by
  classical
  let _ : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  let f : ι → Lex (κ →₀ ℤ) := fun m => toLex (b.repr m)
  have hf : Function.Injective f := fun x y h => b.repr.injective (toLex.injective h)
  let lo : LinearOrder ι := LinearOrder.lift' f hf
  have : IsOrderedCancelAddMonoid ι :=
    Function.Injective.isOrderedCancelAddMonoid f (fun x y => by simp [f]) Iff.rfl
  obtain rfl : inst = lo.toDecidableEq := Subsingleton.elim _ _
  exact hI.isPrime_of_homogeneous_mem_or_mem hne hmul

/-- S2(1) without primality. -/
theorem stepBelowHomogeneous : Spec.StepBelowHomogeneous.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h P'' hP
  exact ⟨stepBelow_isHomogeneous h hP, stepBelow_ne_top h hP,
    fun m a ha => mem_stepBelow_iff h hP ha⟩

/-- S2(1), primality. -/
theorem stepBelowPrime : Spec.StepBelowPrime.{u, v, w, w₁} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h κ b P'' hP
  exact isPrime_of_homogeneous_of_basis 𝒜 b (stepBelow_isHomogeneous h hP)
    (stepBelow_ne_top h hP) (fun hx hy hxy => stepBelow_mem_or_mem h hP hx hy hxy)

/-- S2(2), S2(3). -/
theorem stepBelowCentre : Spec.StepBelowCentre.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ h P'' hP τ hτ m a ha y hy
  have hpow := map_y_pow_mul_tau_pow hy hτ
  constructor
  · intro hτP haP
    have hω : ω m = 0 := by
      by_contra hne
      have hpos : (ω m).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).1 h0)
      exact haP (mem_stepBelow_of_pow ha
        ⟨_, P''.mul_mem_left _ (Ideal.pow_mem_of_mem _ hτP _ (Nat.pos_of_ne_zero hpos)), hpow⟩)
    refine ⟨hω, fun hyP => haP (mem_stepBelow_of_pow ha ⟨_, ?_, hpow⟩)⟩
    exact P''.mul_mem_right _ (Ideal.pow_mem_of_mem _ hyP _ (Nat.pos_of_ne_zero (NeZero.ne r)))
  · intro hτP
    constructor
    · intro hyP
      exact mem_stepBelow_of_pow ha ⟨_, P''.mul_mem_right _
        (Ideal.pow_mem_of_mem _ hyP _ (Nat.pos_of_ne_zero (NeZero.ne r))), hpow⟩
    · intro haP
      have h1 := mem_of_stepPull h (pow_mem_stepPull_of_mem_stepBelow h hP ha haP) hpow
      rcases hP.mem_or_mem h1 with h2 | h2
      · exact hP.mem_of_pow_mem _ h2
      · exact absurd (hP.mem_of_pow_mem _ h2) hτP

end QHKernels.RouteC

end
