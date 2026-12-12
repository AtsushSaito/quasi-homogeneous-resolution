module

/-
Resolution/ModelStep.lean — proofs for package S of lean/PLAN-rationality.md, part 3: one step on
stages, `Spec.RouteCStepValid` (a step datum maps valid stages to valid stages and decreases the
measure) and `Spec.RouteCStepExists` (a valid stage that is not free has a step datum).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

`routeCStepInv` (Resolution/M5Step.lean) is an existence statement for one particular choice of the
constants (`c λ = Σ_i |λ(d i)|`, `L = r (1 + Σ_λ c λ)`) and does not give its datum.  Here the
invariants are assembled for an arbitrary step datum from the same statements of M3/M4:
(I1) `stepAwaySmooth`, (I2) `stepMeasure`, (I3) `stepCertificates`, (I4) `stepGradeZero`,
`stepUnits`, (I6) `stepCone`; the measure is `stepTermination`.  `routeCStepExists` builds a step
datum with the choices of `routeCStepInv`.
-/
public import QHKernels.Spec.RouteCModel
public import QHKernels.Resolution.ModelCone
public import QHKernels.Resolution.M5Step
public import QHKernels.Resolution.M5Main

@[expose] public section

namespace QHKernels.RouteC

open DirectSum LaurentPolynomial QHKernels.Spec
open scoped LaurentPolynomial

universe u

section Core

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {Ρ : Set R}
  {A : Type u} [CommRing A] [Algebra k A] {ι : Type} [AddCommGroup ι] [DecidableEq ι]
  {𝒜 : ι → Submodule k A} [GradedAlgebra 𝒜] {J : Type} {x : J → A} {d : J → ι}
  {G : Set (Ideal A)} {Λ : Set (ι →+ ℤ)} {χ : ι} {θ : R →ₐ[k] A}

/-- The step on unbundled data: the invariants (I1)–(I4), (I6) and the measure for the new
datum. -/
theorem stepValid_core (hinv : RouteCInv Ρ 𝒜 x d G Λ χ θ) (hcone : RouteCCone 𝒜 G Λ)
    {r : ℕ} (ω : ι →+ ZMod r) {B : Type u} [CommRing B] [Algebra k B]
    (ℬ : stepLattice ω → Submodule k B) [GradedAlgebra ℬ] (φ : B →ₐ[k] A[T;T⁻¹])
    (τ : B) (y : J → B) (c : (ι →+ ℤ) → ℤ) (L : ℤ) (θ' : R →ₐ[k] B)
    (dτ : stepLattice ω) (dy : J → stepLattice ω) (χ' : stepLattice ω) (n : ℕ) (P₀ : Ideal A)
    (hr : 1 < r) (hsurj : Function.Surjective ω) (hstep : IsStep 𝒜 ω ℬ φ)
    (hτ : φ τ = T (-(r : ℤ))) (hy : ∀ i, φ (y i) = C (x i) * T (stepWeight ω (d i)))
    (hθ' : ∀ ρ, φ (θ' ρ) = C (θ ρ)) (hdτ : dτ.1 = (0, -(r : ℤ)))
    (hdy : ∀ i, (dy i).1 = (d i, stepWeight ω (d i))) (hχ' : χ'.1 = (L • χ, (r : ℤ)))
    (hc0 : ∀ lam ∈ Λ, 0 ≤ c lam) (hc : ∀ lam ∈ Λ, ∀ i, lam (d i) ≤ c lam)
    (hL : (r : ℤ) ∣ L) (hLl : ∀ lam ∈ Λ, r * c lam < L * lam χ)
    (hP₀ : P₀ ∈ G) (hle : ∀ P ∈ G, (stabLattice 𝒜 P).index ≤ n)
    (hn : (stabLattice 𝒜 P₀).index = n) (hker : stabLattice 𝒜 P₀ ≤ ω.ker) :
    RouteCInv Ρ ℬ (fun j : Option J => j.elim τ y) (fun j : Option J => j.elim dτ dy)
      {P' | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧ stepBelow 𝒜 r φ P' ∈ G ∧
        ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'}
      ((fun ξ : ι × ℤ →+ ℤ => ξ.comp (stepLattice ω).subtype) '' stepCertificateSet Λ c)
      χ' θ' ∧
    RouteCCone ℬ {P' | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧ stepBelow 𝒜 r φ P' ∈ G ∧
        ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'}
      ((fun ξ : ι × ℤ →+ ℤ => ξ.comp (stepLattice ω).subtype) '' stepCertificateSet Λ c) ∧
    (∀ P' ∈ {P' : Ideal B | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧ stepBelow 𝒜 r φ P' ∈ G ∧
        ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'}, (stabLattice ℬ P').index ≤ n) ∧
    ∀ n' : ℕ, (∃ P' ∈ {P' : Ideal B | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧
        stepBelow 𝒜 r φ P' ∈ G ∧ ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'},
        (stabLattice ℬ P').index = n') →
      Prod.Lex (· < ·) (· < ·)
        (n', (stepExtremal ℬ {P' | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧
          stepBelow 𝒜 r φ P' ∈ G ∧ ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'} n').ncard)
        (n, (stepExtremal 𝒜 G n).ncard) := by
  have hdom : IsDomain A := hinv.isDomain
  have hfinJ : Finite J := hinv.finite_gen
  have hfree : Module.Free ℤ ι := hinv.free
  have hfin : Module.Finite ℤ ι := hinv.finite
  let b := Module.Free.chooseBasis ℤ ι
  have hr0 : NeZero r := ⟨by omega⟩
  have hinj : Function.Injective φ := hstep.1
  -- the degrees
  obtain rfl : dτ = ⟨(0, -(r : ℤ)), neg_r_mem⟩ := Subtype.ext hdτ
  obtain rfl : dy = fun i => ⟨(d i, stepWeight ω (d i)), stepWeight_mem ω (d i)⟩ :=
    funext fun i => Subtype.ext (hdy i)
  have hτmem : τ ∈ ℬ ⟨(0, -(r : ℤ)), neg_r_mem⟩ := by
    obtain ⟨τ₀, hτ₀mem, hτ₀⟩ := hstep.exists_tau
    rwa [hinj (hτ₀.trans hτ.symm)] at hτ₀mem
  have hymem : ∀ i, y i ∈ ℬ ⟨(d i, stepWeight ω (d i)), stepWeight_mem ω (d i)⟩ := by
    intro i
    obtain ⟨y₀, hy₀mem, hy₀⟩ := hstep.exists_y (hinv.gen_mem i)
    rwa [hinj (hy₀.trans (hy i).symm)] at hy₀mem
  have hΛ : ∀ lam ∈ Λ, 0 < lam χ ∧ 0 ≤ c lam ∧ (∀ i, lam (d i) ≤ c lam) ∧
      r * c lam < L * lam χ := fun lam hlam =>
    ⟨hinv.cert_pos lam hlam, hc0 lam hlam, hc lam hlam, hLl lam hlam⟩
  have hcert := stepCertificates k A ι 𝒜 r ω B ℬ φ hstep _ b J x d y τ hinv.gen_mem hy hτ
    G Λ c χ L hinv.cert hΛ hL
  have hzero := stepGradeZero k A ι 𝒜 r ω B ℬ φ hstep (0 : stepLattice ω) rfl
  -- the measure
  have hG' : ∀ P'' ∈ {P' : Ideal B | P'.IsPrime ∧ P'.IsHomogeneous ℬ ∧
      stepBelow 𝒜 r φ P' ∈ G ∧ ∃ i, ω (d i) ≠ 0 ∧ y i ∉ P'},
      P''.IsPrime ∧ stepBelow 𝒜 r φ P'' ∈ G ∧
      ∃ m, ∃ a ∈ 𝒜 m, ∃ y : B, φ y = C a * T (stepWeight ω m) ∧ ω m ≠ 0 ∧ y ∉ P'' := by
    rintro P'' ⟨hP, -, hbelow, i, hi, hyi⟩
    exact ⟨hP, hbelow, d i, x i, hinv.gen_mem i, y i, hy i, hi, hyi⟩
  have hG : ∀ P ∈ G, (stabLattice 𝒜 P).index ≠ 0 ∧ (stabLattice 𝒜 P).index ≤ n :=
    fun P hP => ⟨hinv.index_ne_zero P hP, hle P hP⟩
  have hmeas := stepMeasure k A ι 𝒜 r ω B ℬ φ hstep hsurj τ hτ G _ n P₀ hG' hG hP₀ hn hker
  have hterm := stepTermination k A ι 𝒜 r ω B ℬ φ hstep hsurj τ hτ G _ n P₀ hG' hG hP₀ hn
    hker (stepExtremal_finite 𝒜 hinv.gen_mem hinv.gen_top (fun P hP => (hinv.good_prime P hP).1)
      n)
  have hlat := stepLatticeFree ι r ω hfree hfin
  refine ⟨?_, ?_, fun P' hP' => (hmeas.1 P' hP').2, hterm⟩
  · exact
    { isDomain := Function.Injective.isDomain φ.toRingHom hinj
      finiteType := stepFiniteType k A ι 𝒜 r ω B ℬ φ hstep hinv.finiteType
      free := hlat.1
      finite := hlat.2
      finite_gen := inferInstance
      gen_mem := by
        rintro (_ | i)
        · exact hτmem
        · exact hymem i
      gen_top := by
        have hgen := stepGenerators k A ι 𝒜 r ω B ℬ φ hstep J x d hinv.gen_mem hinv.gen_top
        have himage : φ '' Set.range (fun j : Option J => j.elim τ y) =
            {T (-(r : ℤ))} ∪ Set.range fun i => C (x i) * T (stepWeight ω (d i)) := by
          ext z
          constructor
          · rintro ⟨_, ⟨j | i, rfl⟩, rfl⟩
            · exact Or.inl hτ
            · exact Or.inr ⟨i, (hy i).symm⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨τ, ⟨none, rfl⟩, hτ⟩
            · exact ⟨y i, ⟨some i, rfl⟩, hy i⟩
        apply Subalgebra.map_injective hinj
        rw [AlgHom.map_adjoin, himage, ← hgen, Algebra.map_top]
      good_prime := fun P hP => ⟨hP.1, hP.2.1⟩
      smooth := by
        rintro P' ⟨hP', -, hbelow, -⟩
        obtain ⟨m, h, hm, hhP, hsm⟩ := hinv.smooth _ hbelow
        have hmem : (r • m, (0 : ℤ)) ∈ stepLattice ω := by
          rw [mem_stepLattice, map_nsmul]; simp
        obtain ⟨h'', hh''mem, hh''⟩ := hstep.exists_mem hmem (SetLike.pow_mem_graded r hm)
          (by rw [stepFiltration_eq_top 𝒜 ω le_rfl]; exact Submodule.mem_top)
        rw [T_zero, mul_one] at hh''
        refine ⟨_, h'', hh''mem, fun hh''P => hhP ?_,
          stepAwaySmooth k A ι 𝒜 r ω B ℬ φ hstep m h h'' hm hh'' hsm⟩
        exact ((stepBelowHomogeneous k A ι 𝒜 r ω B ℬ φ hstep P' hP').2.2 m h hm).mpr
          ⟨h'', hh''P, hh''⟩
      index_ne_zero := fun P' hP' => (hmeas.1 P' hP').1
      cert_finite := (stepCertificateSet_finite hinv.cert_finite c).image _
      cert_pos := by
        rintro _ ⟨ξ, hξ, rfl⟩
        have := hcert.2.1 ξ hξ
        change 0 < ξ χ'.1
        rwa [hχ']
      char_ne_zero := by
        intro h
        have h' : χ'.1.2 = 0 := congrArg (fun p : stepLattice ω => p.1.2) h
        rw [hχ'] at h'
        have h'' : (r : ℤ) = 0 := h'
        omega
      cert := by
        intro P' hP' hP'h hnotG
        obtain ⟨ξ, hξ, h1, h2⟩ := hcert.2.2 P' hP'
          (fun hh => hnotG ⟨hP', hP'h, hh.1, hh.2⟩)
        refine ⟨ξ.comp (stepLattice ω).subtype, ⟨ξ, hξ, rfl⟩, ?_⟩
        rintro (_ | i) hi
        · exact h2 hi
        · exact h1 i hi
      base_injective := fun ρ ρ' h => by
        have h' : (C (θ ρ) : A[T;T⁻¹]) = C (θ ρ') := by rw [← hθ', ← hθ', h]
        exact hinv.base_injective
          (C_mul_T_injective (0 : ℤ) (by rw [T_zero, mul_one, mul_one]; exact h'))
      base_range := by
        intro a
        constructor
        · intro ha
          obtain ⟨a₀, ha₀, e⟩ := (hzero (φ a)).mp ⟨a, ha, rfl⟩
          obtain ⟨ρ, rfl⟩ := (hinv.base_range a₀).mp ha₀
          exact ⟨ρ, hinj (by rw [hθ', e])⟩
        · rintro ⟨ρ, rfl⟩
          obtain ⟨g', hg', e⟩ := (hzero (C (θ ρ))).mpr
            ⟨θ ρ, (hinv.base_range _).mpr ⟨ρ, rfl⟩, rfl⟩
          have : g' = θ' ρ := hinj (by rw [e, hθ'])
          rwa [← this]
      units := fun ρ hρ => stepUnits k A ι 𝒜 r ω B ℬ φ hstep hr hsurj (θ ρ) (θ' ρ) (hθ' ρ)
        (hinv.units ρ hρ) }
  · rintro P' ⟨hP', -, hbelow, hex⟩ p hp
    exact stepCone k A ι 𝒜 r ω B ℬ φ hstep J x d y hinv.gen_mem hy G Λ c hc hcone P' hP'
      hbelow hex p fun ξ hξ => hp (ξ.comp (stepLattice ω).subtype) ⟨ξ, hξ, rfl⟩

end Core

/-- Target for `Spec.RouteCStepValid`. -/
theorem routeCStepValid : Spec.RouteCStepValid.{u} := by
  intro k _ R _ _ Ρ s hs D
  obtain ⟨h1, h2, h3, h4⟩ := stepValid_core hs.1 hs.2 D.ω D.ℬ D.φ D.τ D.y D.c D.L D.θ' D.dτ
    D.dy D.χ' D.n D.P₀ D.one_lt D.surjective D.isStep D.map_τ D.map_y D.map_θ' D.dτ_eq D.dy_eq
    D.χ'_eq D.c_nonneg D.c_bound D.dvd_L D.L_large D.P₀_mem D.index_le D.index_P₀ D.P₀_le
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- Target for `Spec.RouteCStepExists`. -/
theorem routeCStepExists : Spec.RouteCStepExists.{u} := by
  intro k _ R _ _ Ρ s hs hnfree
  have hinv := hs.1
  have hdom : IsDomain s.A := hinv.isDomain
  have hfinJ : Finite s.J := hinv.finite_gen
  have hfree : Module.Free ℤ s.ι := hinv.free
  have hfin : Module.Finite ℤ s.ι := hinv.finite
  let b := Module.Free.chooseBasis ℤ s.ι
  obtain ⟨n, hn1, hle, P₀, hP₀, hn⟩ := exists_max_index hinv hnfree
  -- the choice of `ω`
  obtain ⟨r, ω, hr, hsurj, hker⟩ := cyclicQuotientExists s.ι (stabLattice s.𝒜 P₀)
    (by rw [hn]; omega) (by rw [hn]; omega)
  have hr0 : NeZero r := ⟨by omega⟩
  -- a model of the step
  obtain ⟨B, _, _, ℬ, _, φ, hstep⟩ := stepExists.{u, 0} k s.A s.ι s.𝒜 r ω
  have hinj : Function.Injective φ := hstep.1
  obtain ⟨τ, -, hτ⟩ := hstep.exists_tau
  have hy : ∀ i, ∃ y : B, φ y = C (s.x i) * T (stepWeight ω (s.d i)) := fun i => by
    obtain ⟨y, -, hy⟩ := hstep.exists_y (hinv.gen_mem i)
    exact ⟨y, hy⟩
  choose y hy using hy
  -- the constants
  have hfintype : Fintype s.J := Fintype.ofFinite s.J
  let c : (s.ι →+ ℤ) → ℤ := fun lam => ∑ i, |lam (s.d i)|
  have hc0 : ∀ lam, 0 ≤ c lam := fun lam => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let S : ℤ := ∑ lam ∈ hinv.cert_finite.toFinset, c lam
  have hS : ∀ lam ∈ s.Λ, c lam ≤ S := fun lam hlam =>
    Finset.single_le_sum (f := c) (fun l _ => hc0 l) (hinv.cert_finite.mem_toFinset.mpr hlam)
  let L : ℤ := r * (1 + S)
  have hcb : ∀ lam ∈ s.Λ, ∀ i, lam (s.d i) ≤ c lam := fun lam _ i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |lam (s.d i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hLl : ∀ lam ∈ s.Λ, r * c lam < L * lam s.χ := by
    intro lam hlam
    have h1 : (1 : ℤ) ≤ lam s.χ := hinv.cert_pos lam hlam
    have h2 := hS lam hlam
    have h3 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
    have h4 : (r : ℤ) * c lam < L := by
      change (r : ℤ) * c lam < r * (1 + S)
      nlinarith
    have h5 : (0 : ℤ) ≤ L := by
      change (0 : ℤ) ≤ r * (1 + S)
      have := hc0 lam
      nlinarith
    nlinarith
  have hΛ : ∀ lam ∈ s.Λ, 0 < lam s.χ ∧ 0 ≤ c lam ∧ (∀ i, lam (s.d i) ≤ c lam) ∧
      r * c lam < L * lam s.χ := fun lam hlam =>
    ⟨hinv.cert_pos lam hlam, hc0 lam, hcb lam hlam, hLl lam hlam⟩
  have hcert := stepCertificates k s.A s.ι s.𝒜 r ω B ℬ φ hstep _ b s.J s.x s.d y τ hinv.gen_mem
    hy hτ s.G s.Λ c s.χ L hinv.cert hΛ (Dvd.intro _ rfl)
  -- the base
  have hzero := stepGradeZero k s.A s.ι s.𝒜 r ω B ℬ φ hstep (0 : stepLattice ω) rfl
  have hg : ∀ ρ : R, ∃ g : B, φ g = C (s.θ ρ) := by
    intro ρ
    obtain ⟨g, -, hg⟩ := (hzero (C (s.θ ρ))).mpr ⟨s.θ ρ, (hinv.base_range _).mpr ⟨ρ, rfl⟩, rfl⟩
    exact ⟨g, hg⟩
  choose g hg using hg
  let θ' : R →ₐ[k] B :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one, map_one, map_one])
      map_mul' := fun a a' => hinj (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := hinj (by rw [hg, map_zero, map_zero, map_zero])
      map_add' := fun a a' => hinj (by rw [hg, map_add, map_add, map_add, hg, hg])
      commutes' := fun a => hinj (by
        rw [hg, AlgHom.commutes, AlgHom.commutes, LaurentPolynomial.algebraMap_apply]) }
  exact ⟨
    { r := r, ω := ω, B := B, ℬ := ℬ, φ := φ, τ := τ, y := y, c := c, L := L, θ' := θ'
      dτ := ⟨(0, -(r : ℤ)), neg_r_mem⟩
      dy := fun i => ⟨(s.d i, stepWeight ω (s.d i)), stepWeight_mem ω (s.d i)⟩
      χ' := ⟨(L • s.χ, (r : ℤ)), hcert.1⟩
      n := n, P₀ := P₀
      one_lt := hr, surjective := hsurj, isStep := hstep, map_τ := hτ, map_y := hy
      map_θ' := hg, dτ_eq := rfl, dy_eq := fun _ => rfl, χ'_eq := rfl
      c_nonneg := fun lam _ => hc0 lam, c_bound := hcb, dvd_L := Dvd.intro _ rfl
      L_large := hLl, P₀_mem := hP₀, index_le := hle, index_P₀ := hn, P₀_le := hker }⟩

end QHKernels.RouteC

end
