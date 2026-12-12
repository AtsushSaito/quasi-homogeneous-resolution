module

/-
TopForms/StepFine/Away.lean — "`A″[1/h]` is the algebra `A″` of `A[1/h]`" for an abstract model
`(B, ℬ, φ)` of a step (`IsStep`), `h ∈ 𝒜 mh` with `ω mh = 0`
(docs/notes-ja/rationality-route-c-2026-12-10.md §5, used in Proposition 5.5).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Content.  `A₁ = Localization.Away h` with the grading `awayPiece 𝒜 hh`,
`A₁″ = weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r ⊆ A₁[T;T⁻¹]`.
* `stepAwayHom` — the map `g : B → A₁″`, `b ↦ laurentAway k h (φ b)` (`stepAwayHom_coe`).
* `stepAway_isLocalization` — `A₁″` is the localisation of `B` away from `hB` (`φ hB = C h`).
* `stepAwayHom_mem_piece`, `exists_stepAwayHom_eq`, `exists_stepAwayHom_eq'` — the pieces
  `ℬ p` and `reesFinePiece (awayPiece 𝒜 hh) ω r p` correspond.
The model is `RouteC.stepAwaySmooth` (Resolution/M5Bridge.lean) and `reesAway_isLocalization`
(TopForms/StepRoot/StepKRees.lean).  `k` is any commutative ring; `A` need not be a domain.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.StructureSheaf.StepKFilt
public import QHKernels.Resolution.M5Bridge
public import QHKernels.Resolution.ReesSmooth

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.CechRees QHKernels.RationalO

universe u v w

section Filtration

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)

omit [DecidableEq ι] [GradedAlgebra 𝒜] [NeZero r] in
theorem mem_stepCoarse_of_mem_away {m : ι} {c : ZMod r} (hc : ω m = c) {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ stepCoarse 𝒜 ω c :=
  le_iSup (fun m' : {m' : ι // ω m' = c} => 𝒜 m') ⟨m, hc⟩ ha

omit [NeZero r] in
theorem mul_mem_stepFiltration_of_mem {n : ℤ} {a : A} (ha : a ∈ stepFiltration 𝒜 ω n) (b : A) :
    a * b ∈ stepFiltration 𝒜 ω n := by
  have hb : b ∈ stepFiltration 𝒜 ω 0 := by
    rw [stepFiltration_eq_top 𝒜 ω le_rfl]
    exact Submodule.mem_top
  have := mul_mem_stepFiltration 𝒜 ω ha hb
  rwa [add_zero] at this

omit [NeZero r] in
/-- A product of homogeneous elements of `A_h` becomes, after multiplication by a power of `h`,
a product of homogeneous elements of `A` with the same weights. -/
theorem exists_list_of_away (hω : ω mh = 0) (l : List (ι × Localization.Away h))
    (hl : LHom (awayPiece 𝒜 hh) l) :
    ∃ (N : ℕ) (l' : List (ι × A)), LHom 𝒜 l' ∧ lwt ω l' = lwt ω l ∧
      lprod l * algebraMap A (Localization.Away h) h ^ N =
        algebraMap A (Localization.Away h) (lprod l') := by
  induction l with
  | nil => exact ⟨0, [], by intro p hp; simp at hp, rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨N, l', hl', hw, e⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨n, a, ha, ea⟩ := (mem_awayPiece 𝒜 hh).mp (hl p List.mem_cons_self)
    refine ⟨n + N, (p.1 + n • mh, a) :: l', ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha
      · exact hl' q hq
    · rw [lwt_cons, lwt_cons, hw]
      congr 1
      change (((ω (p.1 + n • mh)).val : ℕ) : ℤ) = (((ω p.1).val : ℕ) : ℤ)
      rw [map_add, map_nsmul, hω, smul_zero, add_zero]
    · rw [lprod_cons, lprod_cons, map_mul, ← e, ← ea, pow_add]
      ring

omit [NeZero r] in
/-- An element of `I_n(A_h)` becomes an element of `I_n(A)` after multiplication by a power of
`h` (`ω(h) = 0`). -/
theorem exists_pow_mul_of_mem_stepFiltration_away (hω : ω mh = 0) {n : ℤ}
    {x : Localization.Away h} (hx : x ∈ stepFiltration (awayPiece 𝒜 hh) ω n) :
    ∃ (N : ℕ) (a : A), a ∈ stepFiltration 𝒜 ω n ∧
      x * algebraMap A (Localization.Away h) h ^ N = algebraMap A (Localization.Away h) a := by
  rw [stepFiltration_eq] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hn, rfl⟩ := hx
    obtain ⟨N, l', hl', hw, e⟩ := exists_list_of_away 𝒜 ω hh hω l hl
    exact ⟨N, lprod l', lprod_mem_stepFiltration 𝒜 ω hl' (hw ▸ hn), e⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, ha, e⟩ := hx
    obtain ⟨N', a', ha', e'⟩ := hy
    refine ⟨N + N', a * h ^ N' + a' * h ^ N,
      add_mem (mul_mem_stepFiltration_of_mem 𝒜 ω ha _)
        (mul_mem_stepFiltration_of_mem 𝒜 ω ha' _), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e, ← e', pow_add]
    ring
  | smul c x _ hx =>
    obtain ⟨N, a, ha, e⟩ := hx
    refine ⟨N, c • a, Submodule.smul_mem _ c ha, ?_⟩
    rw [Algebra.smul_mul_assoc, e]
    exact (map_smul (IsScalarTower.toAlgHom k A (Localization.Away h)) c a).symm

omit [NeZero r] in
/-- The homogeneous form of `exists_pow_mul_of_mem_stepFiltration_away`. -/
theorem exists_pow_mul_of_mem_awayPiece_stepFiltration (hω : ω mh = 0) {m : ι} {n : ℤ}
    {x : Localization.Away h} (hxm : x ∈ awayPiece 𝒜 hh m)
    (hx : x ∈ stepFiltration (awayPiece 𝒜 hh) ω n) :
    ∃ (N : ℕ) (a : A), a ∈ 𝒜 (m + N • mh) ∧ a ∈ stepFiltration 𝒜 ω n ∧
      x * algebraMap A (Localization.Away h) h ^ N = algebraMap A (Localization.Away h) a := by
  obtain ⟨N₁, a₁, ha₁, e₁⟩ := exists_pow_mul_of_mem_stepFiltration_away 𝒜 ω hh hω hx
  obtain ⟨M, a₂, ha₂, e₂⟩ := (mem_awayPiece 𝒜 hh).mp hxm
  have e : algebraMap A (Localization.Away h) (a₁ * h ^ M) =
      algebraMap A (Localization.Away h) (a₂ * h ^ N₁) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← e₁, ← e₂]
    ring
  obtain ⟨⟨_, K, rfl⟩, hK⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) _).mp e
  refine ⟨K + M + N₁, h ^ K * (a₂ * h ^ N₁), ?_, ?_, ?_⟩
  · have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded K hh)
      (SetLike.mul_mem_graded ha₂ (SetLike.pow_mem_graded N₁ hh))
    have h2 : K • mh + (m + M • mh + N₁ • mh) = m + (K + M + N₁) • mh := by
      rw [add_smul, add_smul]
      abel
    rwa [h2] at h1
  · rw [← hK, mul_comm, mul_assoc]
    exact mul_mem_stepFiltration_of_mem 𝒜 ω ha₁ _
  · rw [map_mul, map_mul, map_pow, map_pow, ← e₂, pow_add, pow_add]
    ring

end Filtration

section Away

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r) {mh : ι} {h : A} (hh : h ∈ 𝒜 mh)
  {B : Type w} [CommRing B] [Algebra k B] {ℬ : stepLattice ω → Submodule k B}
  [GradedAlgebra ℬ] {φ : B →ₐ[k] A[T;T⁻¹]} (hstep : IsStep 𝒜 ω ℬ φ)

include hstep in
theorem laurentAway_map_mem (b : B) : laurentAway k h (φ b) ∈
    weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r := by
  have hrange := stepAdjoin k A ι 𝒜 r ω B ℬ φ hstep
  have hle : Algebra.adjoin k
      ({T (-(r : ℤ))} ∪ {y | ∃ m, ∃ a ∈ 𝒜 m, y = C a * T (stepWeight ω m)}) ≤
      (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r).comap (laurentAway k h) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨m', a, ha, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_T]
      exact T_mem_rees _ r
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentAway_C_mul_T]
      exact C_mul_T_mem_rees _ r
        (mem_stepCoarse_of_mem_away (awayPiece 𝒜 hh) ω rfl (algebraMap_mem_awayPiece 𝒜 hh ha))
  have hb : φ b ∈ φ.range := ⟨b, rfl⟩
  rw [hrange] at hb
  exact hle hb

/-- `g : A″ → (A_h)″`: the coefficientwise map `laurentAway k h : A[T;T⁻¹] → A_h[T;T⁻¹]` on the
image of `φ`. -/
noncomputable def stepAwayHom :
    B →ₐ[k] weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r :=
  ((laurentAway k h).comp φ).codRestrict _ (laurentAway_map_mem 𝒜 ω hh hstep)

theorem stepAwayHom_coe (b : B) :
    ((stepAwayHom 𝒜 ω hh hstep b : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :
      (Localization.Away h)[T;T⁻¹]) = laurentAway k h (φ b) := rfl

/-- `(A_h)″` is the localisation of `A″` away from `h` (`ω(h) = 0`). -/
theorem stepAway_isLocalization (hω : ω mh = 0) {hB : B} (hhB : φ hB = C h) :
    letI : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
      (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
    IsLocalization.Away hB (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) := by
  let : Algebra B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) :=
    (stepAwayHom 𝒜 ω hh hstep).toRingHom.toAlgebra
  have hθ : ∀ x : B, algebraMap B (weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r) x =
      stepAwayHom 𝒜 ω hh hstep x := fun _ => rfl
  have hLh : laurentAway k h (φ hB) = C (algebraMap A (Localization.Away h) h) := by
    rw [hhB, laurentAway_C]
  let Z : Subalgebra k (Localization.Away h)[T;T⁻¹] :=
    { carrier := {z | ∃ n : ℕ, ∃ x : B,
        z * laurentAway k h (φ hB) ^ n = laurentAway k h (φ x)}
      mul_mem' := by
        rintro z₁ z₂ ⟨n₁, x₁, e₁⟩ ⟨n₂, x₂, e₂⟩
        exact ⟨n₁ + n₂, x₁ * x₂, by rw [map_mul, map_mul, ← e₁, ← e₂, pow_add]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨n₁, x₁, e₁⟩ ⟨n₂, x₂, e₂⟩
        refine ⟨n₁ + n₂, x₁ * hB ^ n₂ + x₂ * hB ^ n₁, ?_⟩
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
          map_pow, ← e₁, ← e₂, pow_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c => ⟨0, algebraMap k _ c, by
        rw [pow_zero, mul_one, AlgHom.commutes, AlgHom.commutes]⟩ }
  have hZ : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r ≤ Z := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨c, b, hb, rfl⟩)
    · obtain ⟨τ, -, hτ⟩ := hstep.exists_tau
      exact ⟨0, τ, by rw [pow_zero, mul_one, hτ, laurentAway_T]⟩
    · refine Submodule.iSup_induction
        (motive := fun b => (C b * T (c.val : ℤ) : (Localization.Away h)[T;T⁻¹]) ∈ Z) _ hb
        (fun m b hb => ?_) ?_ (fun b b' hb hb' => ?_)
      · obtain ⟨n, a, ha, e⟩ := (mem_awayPiece 𝒜 hh).mp hb
        obtain ⟨y, -, hy⟩ := hstep.exists_y ha
        have hw : stepWeight ω (m.1 + n • mh) = (c.val : ℤ) := by
          change (((ω (m.1 + n • mh)).val : ℕ) : ℤ) = (c.val : ℤ)
          rw [map_add, map_nsmul, hω, smul_zero, add_zero, m.2]
        refine ⟨n, y, ?_⟩
        rw [hy, hLh, laurentAway_C_mul_T, ← e, hw, map_mul, map_pow]
        ring
      · rw [map_zero, zero_mul]
        exact zero_mem Z
      · rw [map_add, add_mul]
        exact add_mem hb hb'
  have hinv : IsLocalization.Away.invSelf (S := Localization.Away h) h ∈
      stepCoarse (awayPiece 𝒜 hh) ω 0 :=
    mem_stepCoarse_of_mem_away (awayPiece 𝒜 hh) ω (m := -mh) (by rw [map_neg, hω, neg_zero])
      ((mem_awayPiece 𝒜 hh).mpr ⟨1, 1, by
        rw [one_smul, neg_add_cancel]; exact SetLike.GradedOne.one_mem, by
        rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩)
  have h1 : IsUnit (stepAwayHom 𝒜 ω hh hstep hB) := by
    refine IsUnit.of_mul_eq_one ⟨C (IsLocalization.Away.invSelf (S := Localization.Away h) h),
      C_zero_mem_rees _ r hinv⟩ (Subtype.ext ?_)
    change laurentAway k h (φ hB) *
      C (IsLocalization.Away.invSelf (S := Localization.Away h) h) = 1
    rw [hLh, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [hθ, map_pow]
    exact h1.pow n
  · rintro ⟨z, hz⟩
    obtain ⟨n, x, e⟩ := hZ hz
    refine ⟨(x, ⟨hB ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z * laurentAway k h (φ (hB ^ n)) = laurentAway k h (φ x)
    rw [map_pow, map_pow]
    exact e
  · intro x y hxy
    have hx' : laurentAway k h (φ (x - y)) = 0 := by
      have := congrArg (fun z : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r =>
        (z : (Localization.Away h)[T;T⁻¹])) hxy
      simp only [hθ, stepAwayHom_coe] at this
      rw [map_sub, map_sub, this, sub_self]
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero hx'
    refine ⟨⟨hB ^ N, N, rfl⟩, ?_⟩
    have h0 : hB ^ N * (x - y) = 0 := hstep.1 (by
      rw [map_mul, map_pow, hhB, map_zero]
      exact hN)
    rw [mul_sub, sub_eq_zero] at h0
    exact h0

/-- `g` maps the piece of degree `p` into the piece of degree `p`. -/
theorem stepAwayHom_mem_piece {p : stepLattice ω} {b : B} (hb : b ∈ ℬ p) :
    stepAwayHom 𝒜 ω hh hstep b ∈ reesFinePiece (awayPiece 𝒜 hh) ω r p.1 := by
  obtain ⟨a, ha, -, e⟩ := hstep.of_mem hb
  refine AddSubgroup.subset_closure ⟨algebraMap A (Localization.Away h) a,
    algebraMap_mem_awayPiece 𝒜 hh ha, ?_⟩
  rw [stepAwayHom_coe, ← e, laurentAway_C_mul_T]

omit [GradedAlgebra ℬ] in
include hh hstep in
theorem mem_piece_of_map_eq_C' {hB : B} (hhB : φ hB = C h)
    (hmem : (mh, (0 : ℤ)) ∈ stepLattice ω) : hB ∈ ℬ ⟨(mh, 0), hmem⟩ := by
  obtain ⟨b', hb', e⟩ := hstep.exists_mem hmem hh
    (by rw [stepFiltration_eq_top 𝒜 ω le_rfl]; exact Submodule.mem_top)
  rw [T_zero, mul_one] at e
  rwa [hstep.1 (e.trans hhB.symm)] at hb'

/-- Every element of the piece of degree `q ∈ stepLattice ω` of `(A_h)″` is, after multiplication
by a power of `h`, the image of an element of the piece of degree `q + N (mh, 0)` of `A″`. -/
theorem exists_stepAwayHom_eq (hω : ω mh = 0) {hB : B} (hhB : φ hB = C h) {q : ι × ℤ}
    (hq : q ∈ stepLattice ω) {z : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r}
    (hz : z ∈ reesFinePiece (awayPiece 𝒜 hh) ω r q) :
    ∃ (N : ℕ) (p : stepLattice ω) (b : B), p.1 = q + N • (mh, (0 : ℤ)) ∧ b ∈ ℬ p ∧
      stepAwayHom 𝒜 ω hh hstep b = stepAwayHom 𝒜 ω hh hstep hB ^ N * z := by
  have hmem : (mh, (0 : ℤ)) ∈ stepLattice ω := by rw [mem_stepLattice, hω]; simp
  have hhBm := mem_piece_of_map_eq_C' 𝒜 ω hh hstep hhB hmem
  have hLh : laurentAway k h (φ hB) = C (algebraMap A (Localization.Away h) h) := by
    rw [hhB, laurentAway_C]
  -- raising the exponent
  have bump : ∀ (N N' : ℕ) (p : stepLattice ω) (b : B)
      (z : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r), N ≤ N' →
      p.1 = q + N • (mh, (0 : ℤ)) → b ∈ ℬ p →
      stepAwayHom 𝒜 ω hh hstep b = stepAwayHom 𝒜 ω hh hstep hB ^ N * z →
      ∃ (p' : stepLattice ω) (b' : B), p'.1 = q + N' • (mh, (0 : ℤ)) ∧ b' ∈ ℬ p' ∧
        stepAwayHom 𝒜 ω hh hstep b' = stepAwayHom 𝒜 ω hh hstep hB ^ N' * z := by
    intro N N' p b z hNN hp hb e
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNN
    refine ⟨K • ⟨(mh, 0), hmem⟩ + p, hB ^ K * b,
      ?_, SetLike.mul_mem_graded (SetLike.pow_mem_graded K hhBm) hb, ?_⟩
    · rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, hp, add_smul]
      abel
    · rw [map_mul, map_pow, e, pow_add]
      ring
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a', ha', e⟩ := hz
    have hI : a' ∈ reesI (coarsePiece (awayPiece 𝒜 hh) ω) q.2 := by
      rw [mem_reesI, ← e]
      exact rees_r_le_one _ z.2
    have hF := mem_stepFiltration_of_mem_reesI (awayPiece 𝒜 hh) ω hI
    obtain ⟨N, a, ha, haF, ea⟩ :=
      exists_pow_mul_of_mem_awayPiece_stepFiltration 𝒜 ω hh hω ha' hF
    have hmn : (q.1 + N • mh, q.2) ∈ stepLattice ω := by
      rw [mem_stepLattice, map_add, map_nsmul, hω, smul_zero, add_zero]
      exact (mem_stepLattice' ω).mp hq
    obtain ⟨b, hb, hφb⟩ := hstep.exists_mem hmn ha haF
    refine ⟨N, ⟨(q.1 + N • mh, q.2), hmn⟩, b, ?_, hb, Subtype.ext ?_⟩
    · ext <;> simp
    · rw [stepAwayHom_coe, hφb, laurentAway_C_mul_T, Subalgebra.coe_mul, Subalgebra.coe_pow,
        stepAwayHom_coe, hLh, e, ← ea, map_mul, map_pow]
      ring
  | zero => exact ⟨0, ⟨q, hq⟩, 0, by simp, zero_mem _, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨N, p, b, hp, hb, e⟩ := hz
    obtain ⟨N', p', b', hp', hb', e'⟩ := hz'
    obtain ⟨p₁, b₁, hp₁, hb₁, e₁⟩ := bump N (N + N') p b z (Nat.le_add_right _ _) hp hb e
    obtain ⟨p₂, b₂, hp₂, hb₂, e₂⟩ := bump N' (N + N') p' b' z' (Nat.le_add_left _ _) hp' hb' e'
    obtain rfl : p₂ = p₁ := Subtype.ext (hp₂.trans hp₁.symm)
    exact ⟨N + N', p₂, b₁ + b₂, hp₁, add_mem hb₁ hb₂, by rw [map_add, e₁, e₂, mul_add]⟩
  | neg z _ hz =>
    obtain ⟨N, p, b, hp, hb, e⟩ := hz
    exact ⟨N, p, -b, hp, neg_mem hb, by rw [map_neg, e]; ring⟩

/-- `exists_stepAwayHom_eq` with the degree written as an element of `stepLattice ω`. -/
theorem exists_stepAwayHom_eq' (hω : ω mh = 0) {hB : B} (hhB : φ hB = C h) {q : ι × ℤ}
    (hq : q ∈ stepLattice ω) {z : weightedReesAdjoin (stepCoarse (awayPiece 𝒜 hh) ω) r}
    (hz : z ∈ reesFinePiece (awayPiece 𝒜 hh) ω r q) :
    ∃ (N : ℕ) (hN : q + N • (mh, (0 : ℤ)) ∈ stepLattice ω),
      ∃ b ∈ ℬ ⟨q + N • (mh, (0 : ℤ)), hN⟩,
        stepAwayHom 𝒜 ω hh hstep b = stepAwayHom 𝒜 ω hh hstep hB ^ N * z := by
  obtain ⟨N, ⟨p, hp'⟩, b, hp, hb, e⟩ := exists_stepAwayHom_eq 𝒜 ω hh hstep hω hhB hq hz
  change p = _ at hp
  subst hp
  exact ⟨N, hp', b, hb, e⟩

end Away

end QHKernels.RationalOmega5

end
