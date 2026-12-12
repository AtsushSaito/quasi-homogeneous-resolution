module

/-
Resolution/M5Bridge.lean — proofs for task T057 (milestone M5 of lean/PLAN-scheme-M.md), part 2:
the bridge between M3 (`weightedReesAdjoin`, `ZMod r`-gradings) and M4 (`IsStep`), and S1(7):
`Spec.StepAwaySmooth`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `coarsePiece 𝒜 ω`: the grading of `A` by the target of a homomorphism `ω` of grading groups
  (`c ↦ ⨁_{ω m = c} A_m`), with its `GradedAlgebra` instance.
* `stepAwaySmooth`: for a model `(B, ℬ, φ)` of the step and `h ∈ A_m`, the composite
  `B → A[T;T⁻¹] → A_h[T;T⁻¹]` lands in `W = weightedReesAdjoin 𝒢 r` (`𝒢` the `ZMod r`-grading of
  `A_h`), and makes `W` a localisation of `B` away from `h″ = h^r`; `W` is smooth by
  `weightedReesSmooth`.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.ReesDescent
public import QHKernels.Resolution.StepStructure

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RouteC

open DirectSum Algebra LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u v w

section Coarse

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {H : Type*} [AddCommGroup H] [DecidableEq H] (ω : ι →+ H)

/-- The piece of degree `c` of the grading induced by `ω : ι →+ H`: the sum of the `A_m` with
`ω m = c`. -/
def coarsePiece (c : H) : Submodule k A := ⨆ m : {m : ι // ω m = c}, 𝒜 m

theorem le_coarsePiece (m : ι) : 𝒜 m ≤ coarsePiece 𝒜 ω (ω m) :=
  le_iSup (fun m' : {m' : ι // ω m' = ω m} => 𝒜 m') ⟨m, rfl⟩

theorem mem_coarsePiece_of_mem {m : ι} {c : H} (hc : ω m = c) {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ coarsePiece 𝒜 ω c :=
  hc ▸ le_coarsePiece 𝒜 ω m ha

instance coarsePiece.gradedMonoid : SetLike.GradedMonoid (coarsePiece 𝒜 ω) where
  one_mem := mem_coarsePiece_of_mem 𝒜 ω (map_zero ω) SetLike.GradedOne.one_mem
  mul_mem := by
    intro c c' a b ha hb
    refine Submodule.iSup_induction (motive := fun a => a * b ∈ coarsePiece 𝒜 ω (c + c')) _ ha
      (fun m a ha => ?_) ?_ (fun a a' h h' => ?_)
    · refine Submodule.iSup_induction (motive := fun b => a * b ∈ coarsePiece 𝒜 ω (c + c')) _ hb
        (fun m' b hb => ?_) ?_ (fun b b' h h' => ?_)
      · refine mem_coarsePiece_of_mem 𝒜 ω ?_ (SetLike.mul_mem_graded ha hb)
        rw [map_add, m.2, m'.2]
      · rw [mul_zero]; exact zero_mem _
      · rw [mul_add]; exact add_mem h h'
    · rw [zero_mul]; exact zero_mem _
    · rw [add_mul]; exact add_mem h h'

/-- The decomposition map of the coarse grading. -/
noncomputable def coarseDecompose : A →+ ⨁ c, coarsePiece 𝒜 ω c :=
  (DirectSum.toAddMonoid fun m =>
    (DirectSum.of (fun c => coarsePiece 𝒜 ω c) (ω m)).comp
      (Submodule.inclusion (le_coarsePiece 𝒜 ω m)).toAddMonoidHom).comp
    (decomposeAddEquiv 𝒜).toAddMonoidHom

theorem coarseDecompose_of_mem {m : ι} {c : H} (hc : ω m = c) {a : A} (ha : a ∈ 𝒜 m) :
    coarseDecompose 𝒜 ω a =
      DirectSum.of (fun c => coarsePiece 𝒜 ω c) c ⟨a, mem_coarsePiece_of_mem 𝒜 ω hc ha⟩ := by
  subst hc
  change DirectSum.toAddMonoid _ (decompose 𝒜 a) = _
  rw [decompose_of_mem 𝒜 ha, DirectSum.toAddMonoid_of]
  rfl

noncomputable instance coarsePiece.gradedAlgebra : GradedAlgebra (coarsePiece 𝒜 ω) where
  toGradedMonoid := coarsePiece.gradedMonoid 𝒜 ω
  toDecomposition := Decomposition.ofAddHom _ (coarseDecompose 𝒜 ω)
    (by
      ext a
      induction a using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous m a =>
        change DirectSum.coeAddMonoidHom _ (coarseDecompose 𝒜 ω (a : A)) = (a : A)
        rw [coarseDecompose_of_mem 𝒜 ω rfl a.2, DirectSum.coeAddMonoidHom_of]
      | add a b ha hb =>
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply] at ha hb ⊢
        rw [map_add, map_add, ha, hb])
    (by
      refine DirectSum.addHom_ext fun c y => ?_
      change coarseDecompose 𝒜 ω (DirectSum.coeAddMonoidHom _ (DirectSum.of _ c y)) = _
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨y, hy⟩ := y
      change coarseDecompose 𝒜 ω y = DirectSum.of (fun c => coarsePiece 𝒜 ω c) c ⟨y, hy⟩
      induction hy using Submodule.iSup_induction' with
      | mem m y hy => exact coarseDecompose_of_mem 𝒜 ω m.2 hy
      | zero => rw [map_zero]; exact (map_zero _).symm
      | add y y' hy hy' h h' =>
        rw [map_add, h, h', ← map_add]
        rfl)

end Coarse

section Bridge

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] {𝒜 : ι → Submodule k A} [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] {ω : ι →+ ZMod r}
  {B : Type w} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  {φ : B →ₐ[k] A[T;T⁻¹]}

/-- Every `a t^{ω(c)}` with `a` of coarse degree `c` lies in the image of `φ`. -/
theorem exists_map_eq_of_mem_coarsePiece (hstep : IsStep 𝒜 ω ℬ φ) {c : ZMod r} {a : A}
    (ha : a ∈ coarsePiece 𝒜 ω c) : ∃ x : B, φ x = C a * T (c.val : ℤ) := by
  refine Submodule.iSup_induction (motive := fun a => ∃ x : B, φ x = C a * T (c.val : ℤ)) _ ha
    (fun m a ha => ?_) ?_ (fun a b h h' => ?_)
  · obtain ⟨y, -, hy⟩ := hstep.exists_y ha
    refine ⟨y, ?_⟩
    rw [hy, stepWeight, m.2]
  · exact ⟨0, by simp⟩
  · obtain ⟨x, hx⟩ := h
    obtain ⟨x', hx'⟩ := h'
    exact ⟨x + x', by rw [map_add, hx, hx', map_add, add_mul]⟩

end Bridge

/-- Target for `Spec.StepAwaySmooth`. -/
theorem stepAwaySmooth : Spec.StepAwaySmooth.{u, v, w} := by
  intro k _ _ A _ _ ι _ _ 𝒜 _ r _ ω B _ _ ℬ _ φ hstep m h h'' hm hφh hsm
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have hh : h ∈ coarsePiece 𝒜 ω (ω m) := le_coarsePiece 𝒜 ω m hm
  have hWsm : Algebra.Smooth k (weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r) :=
    weightedReesSmooth k (Localization.Away h) r (awayPiece (coarsePiece 𝒜 ω) hh) hsm
  have hr0 : ∀ (n : ℕ) (z : ZMod r), (r * n) • z = 0 := by
    intro n z
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  have hLh : laurentAway k h (φ h'') = C (algebraMap A (Localization.Away h) h ^ r) := by
    rw [hφh, laurentAway_C, map_pow]
  -- the composite lands in `W`
  have hrange := stepAdjoin k A ι 𝒜 r ω B ℬ φ hstep
  have hle : Algebra.adjoin k
      ({T (-(r : ℤ))} ∪ {y | ∃ m, ∃ a ∈ 𝒜 m, y = C a * T (stepWeight ω m)}) ≤
      (weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r).comap (laurentAway k h) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨m', a, ha, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_T]
      exact T_mem_rees _ r
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_C_mul_T]
      exact C_mul_T_mem_rees _ r
        (algebraMap_mem_awayPiece (coarsePiece 𝒜 ω) hh (le_coarsePiece 𝒜 ω m' ha))
  have hmem : ∀ b : B, laurentAway k h (φ b) ∈
      weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r := by
    intro b
    have hb : φ b ∈ φ.range := ⟨b, rfl⟩
    rw [hrange] at hb
    exact hle hb
  let θ : B →ₐ[k] weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r :=
    ((laurentAway k h).comp φ).codRestrict _ hmem
  have hθ : ∀ x, ((θ x : weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r) :
      (Localization.Away h)[T;T⁻¹]) = laurentAway k h (φ x) := fun _ => rfl
  -- the elements that come from `B` after multiplication by a power of `h″`
  let Z : Subalgebra k (Localization.Away h)[T;T⁻¹] :=
    { carrier := {z | ∃ n : ℕ, ∃ x : B,
        z * laurentAway k h (φ h'') ^ n = laurentAway k h (φ x)}
      mul_mem' := by
        rintro z₁ z₂ ⟨n₁, x₁, e₁⟩ ⟨n₂, x₂, e₂⟩
        exact ⟨n₁ + n₂, x₁ * x₂, by rw [map_mul, map_mul, ← e₁, ← e₂, pow_add]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨n₁, x₁, e₁⟩ ⟨n₂, x₂, e₂⟩
        refine ⟨n₁ + n₂, x₁ * h'' ^ n₂ + x₂ * h'' ^ n₁, ?_⟩
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
          map_pow, ← e₁, ← e₂, pow_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c => ⟨0, algebraMap k _ c, by
        rw [pow_zero, mul_one, AlgHom.commutes, AlgHom.commutes]⟩ }
  have hZ : weightedReesAdjoin (awayPiece (coarsePiece 𝒜 ω) hh) r ≤ Z := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨c, b, hb, rfl⟩)
    · obtain ⟨τ, -, hτ⟩ := hstep.exists_tau
      exact ⟨0, τ, by rw [pow_zero, mul_one, hτ, laurentAway_T]⟩
    · obtain ⟨n, a, ha, e⟩ := (mem_awayPiece (coarsePiece 𝒜 ω) hh).mp hb
      have ha' : a * h ^ (q * n) ∈ coarsePiece 𝒜 ω c := by
        have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded (q * n) hh)
        have h2 : c + n • ω m + (q * n) • ω m = c := by
          rw [add_assoc, ← add_smul, show n + q * n = r * n by rw [hq]; ring, hr0, add_zero]
        rwa [h2] at h1
      obtain ⟨x, hx⟩ := exists_map_eq_of_mem_coarsePiece hstep ha'
      refine ⟨n, x, ?_⟩
      have key : algebraMap A (Localization.Away h) (a * h ^ (q * n)) =
          b * algebraMap A (Localization.Away h) h ^ (r * n) := by
        rw [map_mul, ← e, map_pow, hq]
        ring
      rw [hx, hLh, laurentAway_C_mul_T, key, ← map_pow, ← pow_mul, map_mul]
      ring
  refine smooth_away_of_localization θ h'' ?_ ?_ ?_
  · have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈
        awayPiece (coarsePiece 𝒜 ω) hh (-(ω m)) :=
      (mem_awayPiece (coarsePiece 𝒜 ω) hh).mpr ⟨1, 1, by
        rw [one_smul, neg_add_cancel]; exact SetLike.GradedOne.one_mem, by
        rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
    have hinv' : IsLocalization.Away.invSelf (S := Localization.Away h) h ^ r ∈
        awayPiece (coarsePiece 𝒜 ω) hh 0 := by
      have h1 := SetLike.pow_mem_graded r hinv
      have h2 : r • (-(ω m)) = 0 := by simp
      rwa [h2] at h1
    refine IsUnit.of_mul_eq_one
      ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h ^ r),
        C_zero_mem_rees _ r hinv'⟩ (Subtype.ext ?_)
    change laurentAway k h (φ h'') *
      C (IsLocalization.Away.invSelf (S := Localization.Away h) h ^ r) = 1
    rw [hLh, ← map_mul, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, map_one]
  · rintro ⟨z, hz⟩
    obtain ⟨n, x, e⟩ := hZ hz
    exact ⟨n, x, Subtype.ext e⟩
  · intro x hx
    have hx' : laurentAway k h (φ x) = 0 := by
      rw [← hθ, hx]; rfl
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero hx'
    refine ⟨N, hstep.1 ?_⟩
    rw [map_mul, map_pow, hφh, map_zero, map_pow, ← pow_mul, mul_comm r N, hq, Nat.mul_succ,
      pow_add, mul_assoc, hN, mul_zero]

end QHKernels.RouteC

end
