module

/-
StructureSheaf/StepRadical.lean — one step of "route C" and the radical of the ideal of the ray: if
homogeneous `h_α` of `A` (in degrees killed by `ω`) generate the ideal of the ray of a valid stage
up to radical, then the products `h_α y_i` (`ω (d i) ≠ 0`) generate the ideal of the ray of the
next stage up to radical (`step_radical`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Proof: both ideals are homogeneous, so it is enough to compare the homogeneous primes containing
them (`le_radical_of_homogeneous_primes`).  For a homogeneous prime `P″` of the new ring and
`P = stepBelow P″`: `P″` contains the new ideal of the ray iff `P″` is not in the new good set
(`routeCStageGoodEq`), iff `P` is not in the old good set or all `y_i` (`ω (d i) ≠ 0`) lie in
`P″`; `P` is not in the old good set iff all `h_α` lie in `P`, iff all `h_α` (as elements of the
new ring) lie in `P″`.
-/
public import QHKernels.Resolution.ModelMain
public import QHKernels.StructureSheaf.HomRadical

@[expose] public section

namespace QHKernels.RationalO

open LaurentPolynomial QHKernels.Spec QHKernels.RouteC
open scoped LaurentPolynomial

universe u

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {s : RouteCStage k R}

theorem RouteCStep_neZero (D : RouteCStep s) : NeZero D.r :=
  ⟨by have := D.one_lt; omega⟩

theorem zero_mem_stepLattice (D : RouteCStep s) {m : s.ι} (hm : D.ω m = 0) :
    (m, (0 : ℤ)) ∈ stepLattice D.ω := by
  rw [mem_stepLattice, hm]; simp

/-- An element of the new ring with image `C a`, `a` homogeneous of a degree `m` with `ω m = 0`,
is homogeneous of degree `(m, 0)`. -/
theorem mem_piece_of_map_eq_C (D : RouteCStep s) {m : s.ι} (hm : D.ω m = 0) {a : s.A}
    (ha : a ∈ s.𝒜 m) {b : D.B} (hb : D.φ b = C a) :
    b ∈ D.ℬ ⟨(m, 0), zero_mem_stepLattice D hm⟩ := by
  have := RouteCStep_neZero D
  obtain ⟨b', hb', e⟩ := D.isStep.exists_mem (zero_mem_stepLattice D hm) ha
    (by rw [stepFiltration_eq_top s.𝒜 D.ω le_rfl]; exact Submodule.mem_top)
  rw [T_zero, mul_one] at e
  rwa [D.isStep.1 (e.trans hb.symm)] at hb'

/-- The `y_i` are homogeneous of degree `dy i` (for a valid stage). -/
theorem y_mem_piece (Ρ : Set R) (hv : s.Valid Ρ) (D : RouteCStep s) (i : s.J) :
    D.y i ∈ D.ℬ (D.dy i) :=
  (routeCStepValid k R Ρ s hv D).1.1.gen_mem (some i)

/-- `h ∈ stepBelow P″` iff `P″` contains the element of the new ring with image `C h`. -/
theorem mem_stepBelow_iff_mem (D : RouteCStep s) {P'' : Ideal D.B} (hP : P''.IsPrime) {m : s.ι}
    {a : s.A} (ha : a ∈ s.𝒜 m) {b : D.B} (hb : D.φ b = C a) :
    a ∈ stepBelow s.𝒜 D.r D.φ P'' ↔ b ∈ P'' := by
  have := RouteCStep_neZero D
  rw [mem_stepBelow_iff D.isStep hP ha]
  constructor
  · intro h
    exact hP.mem_of_pow_mem D.r
      (mem_of_stepPull D.isStep h (b := b ^ D.r) (by rw [map_pow, hb, map_pow]))
  · intro h
    exact ⟨b ^ D.r, Ideal.pow_mem_of_mem _ h _ (by have := D.one_lt; omega),
      by rw [map_pow, hb, map_pow]⟩

/-- The comparison on homogeneous primes. -/
theorem step_rayIrrelevant_le_iff (Ρ : Set R) (hv : s.Valid Ρ) (D : RouteCStep s) {a : ℕ}
    (h : Fin a → s.A) (mh : Fin a → s.ι) (hh : ∀ α, h α ∈ s.𝒜 (mh α))
    (hrad : (Ideal.span (Set.range h)).radical = (rayIrrelevant s.𝒜 s.χ).radical)
    (hB : Fin a → D.B) (hφ : ∀ α, D.φ (hB α) = C (h α))
    {P'' : Ideal D.B} (hP : P''.IsPrime) (hPh : P''.IsHomogeneous D.ℬ) :
    rayIrrelevant D.ℬ D.χ' ≤ P'' ↔
      Ideal.span {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i} ≤ P'' := by
  have := RouteCStep_neZero D
  have hv' : D.next.Valid Ρ := (routeCStepValid k R Ρ s hv D).1
  have hG' : D.next.G =
      {P : Ideal D.B | P.IsPrime ∧ P.IsHomogeneous D.ℬ ∧ ¬ rayIrrelevant D.ℬ D.χ' ≤ P} :=
    routeCStageGoodEq k R Ρ D.next hv'
  have hG := routeCStageGoodEq k R Ρ s hv
  have hfree : Module.Free ℤ s.ι := hv.1.free
  have hPb : (stepBelow s.𝒜 D.r D.φ P'').IsPrime :=
    stepBelowPrime k s.A s.ι s.𝒜 D.r D.ω D.B D.ℬ D.φ D.isStep _
      (Module.Free.chooseBasis ℤ s.ι) P'' hP
  have hPbh : (stepBelow s.𝒜 D.r D.φ P'').IsHomogeneous s.𝒜 := stepBelow_isHomogeneous D.isStep hP
  -- the old good set
  have h1 : stepBelow s.𝒜 D.r D.φ P'' ∈ s.G ↔ ∃ α, hB α ∉ P'' := by
    rw [hG]
    constructor
    · rintro ⟨-, -, hnot⟩
      by_contra hall
      push Not at hall
      apply hnot
      rw [← hPb.radical_le_iff, ← hrad, hPb.radical_le_iff, Ideal.span_le]
      rintro _ ⟨α, rfl⟩
      exact (mem_stepBelow_iff_mem D hP (hh α) (hφ α)).mpr (hall α)
    · rintro ⟨α, hα⟩
      refine ⟨hPb, hPbh, fun hle => hα ?_⟩
      rw [← hPb.radical_le_iff, ← hrad, hPb.radical_le_iff] at hle
      exact (mem_stepBelow_iff_mem D hP (hh α) (hφ α)).mp
        (hle (Ideal.subset_span ⟨α, rfl⟩))
  -- the new good set
  have h2 : rayIrrelevant D.ℬ D.χ' ≤ P'' ↔ P'' ∉ D.next.G := by
    rw [hG']
    exact ⟨fun hle hmem => hmem.2.2 hle, fun hnot => by_contra fun hle => hnot ⟨hP, hPh, hle⟩⟩
  have h3 : P'' ∈ D.next.G ↔ (∃ α, hB α ∉ P'') ∧ ∃ i, D.ω (s.d i) ≠ 0 ∧ D.y i ∉ P'' := by
    rw [← h1]
    exact ⟨fun hmem => ⟨hmem.2.2.1, hmem.2.2.2⟩, fun hmem => ⟨hP, hPh, hmem.1, hmem.2⟩⟩
  rw [h2, h3, Ideal.span_le]
  constructor
  · rintro hnot _ ⟨α, i, hi, rfl⟩
    by_contra hmem
    exact hnot ⟨⟨α, fun hα => hmem (P''.mul_mem_right _ hα)⟩,
      i, hi, fun hy => hmem (P''.mul_mem_left _ hy)⟩
  · rintro hsub ⟨⟨α, hα⟩, i, hi, hy⟩
    exact (hP.mem_or_mem (hsub ⟨α, i, hi, rfl⟩)).elim hα hy

/-- One step and the ideal of the ray, up to radical. -/
theorem step_radical (Ρ : Set R) (s : RouteCStage k R) (hv : s.Valid Ρ) (D : RouteCStep s)
    {a : ℕ} (h : Fin a → s.A) (mh : Fin a → s.ι) (hh : ∀ α, h α ∈ s.𝒜 (mh α))
    (hω : ∀ α, D.ω (mh α) = 0)
    (hrad : (Ideal.span (Set.range h)).radical = (rayIrrelevant s.𝒜 s.χ).radical)
    (hB : Fin a → D.B) (hφ : ∀ α, D.φ (hB α) = LaurentPolynomial.C (h α)) :
    (Ideal.span {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i}).radical =
      (rayIrrelevant D.next.𝒜 D.next.χ).radical := by
  have hv' : D.next.Valid Ρ := (routeCStepValid k R Ρ s hv D).1
  have hfree : Module.Free ℤ (stepLattice D.ω) := hv'.1.free
  change _ = (rayIrrelevant D.ℬ D.χ').radical
  have hI : (Ideal.span {g : D.B | ∃ α i, D.ω (s.d i) ≠ 0 ∧ g = hB α * D.y i}).IsHomogeneous
      D.ℬ := by
    apply Ideal.homogeneous_span
    rintro _ ⟨α, i, -, rfl⟩
    exact ⟨_, SetLike.mul_mem_graded (mem_piece_of_map_eq_C D (hω α) (hh α) (hφ α))
      (y_mem_piece Ρ hv D i)⟩
  have hI' : (rayIrrelevant D.ℬ D.χ').IsHomogeneous D.ℬ := by
    apply Ideal.homogeneous_span
    rintro f ⟨j, -, hf⟩
    exact ⟨_, hf⟩
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff]
    exact le_radical_of_homogeneous_primes D.ℬ hI' fun P hP hPh hle =>
      (step_rayIrrelevant_le_iff Ρ hv D h mh hh hrad hB hφ hP hPh).mp hle
  · rw [Ideal.radical_le_radical_iff]
    exact le_radical_of_homogeneous_primes D.ℬ hI fun P hP hPh hle =>
      (step_rayIrrelevant_le_iff Ρ hv D h mh hh hrad hB hφ hP hPh).mpr hle

end QHKernels.RationalO

end
