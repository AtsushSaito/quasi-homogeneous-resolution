module

/-
Resolution/FreeSmooth.lean — proofs of the last three propositions of Spec/RouteCFree.lean (task
T052 = C06 of lean/PLAN-scheme-M.md): lemma L4 ("free quotient").

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `untwistHom 𝒜 f u : A →ₐ[k] B`, `a ↦ Σ_m f(a_m) · u(m)⁻¹`, for an algebra map `f : A → B` and a
  multiplicative family `u` of units of `B` (the map `untwist` of Resolution/Units.lean is the case
  `f = id`).
* `freeLocalHomogeneousUnits`: a homogeneous prime over `𝔮` (Resolution/Free.lean), L3, and the
  product over the basis of `a_j c_j`, `a_j ∈ A_{b j} ∖ P`, `c_j ∈ A_{-b j} ∖ P`.
* `freeQuotientSmoothAway`: with `B = A_h`, the image of `(A_0)_h → A_h` is a retract of `A_h`
  (the retraction is induced by `untwistHom`), and `(A_0)_h → A_h` is injective.  No grading on
  the localisation is constructed.
* `freeQuotientSmooth`: smoothness is local on the source
  (`RingHom.Smooth.ofLocalizationSpanTarget`).
-/
public import QHKernels.Spec.RouteCFree
public import QHKernels.Resolution.Units
public import QHKernels.Resolution.Free
public import Mathlib.RingTheory.RingHom.Smooth

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Algebra

universe u v w

section Untwist

variable {k A ι B : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup ι]
  [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] [CommRing B] [Algebra k B]

/-- `a ↦ Σ_m f(a_m) · u(m)⁻¹`, for an algebra map `f` and a multiplicative family `u` of units
of the target. -/
noncomputable def untwistHom (f : A →ₐ[k] B) (u : Multiplicative ι →* Bˣ) : A →ₐ[k] B :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i)
    (fun i => (LinearMap.mulRight k (((u (.ofAdd i))⁻¹ : Bˣ) : B)).comp
      (f.toLinearMap.comp (𝒜 i).subtype))
    (by simp [GradedMonoid.GOne.one])
    (by
      intro i j ai aj
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
        LinearMap.mulRight_apply, ofAdd_add, map_mul, mul_inv, Units.val_mul,
        AlgHom.toLinearMap_apply]
      change f ((ai : A) * (aj : A)) * _ = _
      rw [map_mul]
      ring)).comp (decomposeAlgEquiv 𝒜).toAlgHom

theorem untwistHom_of_mem (f : A →ₐ[k] B) (u : Multiplicative ι →* Bˣ) {m : ι} {a : A}
    (ha : a ∈ 𝒜 m) : untwistHom 𝒜 f u a = f a * ((u (.ofAdd m))⁻¹ : Bˣ) := by
  lift a to 𝒜 m using ha
  rw [untwistHom, AlgHom.comp_apply]
  change DirectSum.toAlgebra k _ _ _ _ (decompose 𝒜 (a : A)) = _
  rw [decompose_coe]
  exact toAddMonoid_of (fun i => ((LinearMap.mulRight k (((u (.ofAdd i))⁻¹ : Bˣ) : B)).comp
    (f.toLinearMap.comp (𝒜 i).subtype)).toAddMonoidHom) m a

omit [DecidableEq ι] in
theorem unitsHomOfBasis_basis {κ : Type*} (b : Module.Basis κ ℤ ι) (v : κ → Bˣ) (j : κ) :
    unitsHomOfBasis b v (.ofAdd (b j)) = v j := by
  change ((b.constr ℤ fun j => Additive.ofMul (v j)) (b j)).toMul = v j
  rw [Module.Basis.constr_basis]
  rfl

end Untwist

/-- Target for `Spec.FreeLocalHomogeneousUnits`. -/
theorem freeLocalHomogeneousUnits : Spec.FreeLocalHomogeneousUnits.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ _ b hfree 𝔮 h𝔮
  classical
  obtain ⟨P, hP, hPh, hIP⟩ := homogeneousPrimeOverGradeZero k A ι 𝒜 κ b 𝔮 h𝔮.ne_top
  -- every degree carries a homogeneous element outside `P`
  have hall : ∀ m : ι, ∃ a ∈ 𝒜 m, a ∉ P := by
    intro m
    have hm : m ∈ AddSubgroup.closure {m | ∃ a ∈ 𝒜 m, a ∉ P} := by
      have h := hfree P hP hPh
      rw [Spec.stabLattice] at h
      rw [h]
      exact AddSubgroup.mem_top m
    induction hm using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => exact ⟨1, SetLike.GradedOne.one_mem, fun h => hP.ne_top ((P.eq_top_iff_one).2 h)⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, haP⟩ := hx
      obtain ⟨a', ha', haP'⟩ := hy
      exact ⟨a * a', SetLike.mul_mem_graded ha ha', fun h => (hP.mem_or_mem h).elim haP haP'⟩
    | neg x _ hx =>
      refine stabMonoidNegMem k A ι 𝒜 P hP hPh x (fun Q hQ hQh _ => ⟨1, one_pos, ?_⟩) hx
      rw [one_smul, hfree Q hQ hQh]
      exact AddSubgroup.mem_top x
  cases nonempty_fintype κ
  choose a ha haP using fun j => hall (b j)
  choose c hc hcP using fun j => hall (-(b j))
  have hac : ∀ j, a j * c j ∈ 𝒜 0 := fun j => by
    have h := SetLike.mul_mem_graded (ha j) (hc j)
    rwa [add_neg_cancel] at h
  have hprod : ∀ s : Finset κ, ∏ j ∈ s, a j * c j ∈ 𝒜 0 := fun s =>
    Subalgebra.prod_mem (SetLike.GradeZero.subalgebra 𝒜) fun j _ => hac j
  have hhP : ∏ j, a j * c j ∉ P := by
    intro h
    obtain ⟨j, -, hj⟩ := (hP.prod_mem_iff).1 h
    exact (hP.mem_or_mem hj).elim (haP j) (hcP j)
  refine ⟨⟨∏ j, a j * c j, hprod _⟩, fun hq => hhP (hIP _ hq), ?_⟩
  change ∀ m : ι, ∃ x ∈ 𝒜 m, ∃ y ∈ 𝒜 (-m), ∃ N : ℕ, x * y = (∏ j, a j * c j) ^ N
  let H : AddSubgroup ι :=
    { carrier := {m | ∃ x ∈ 𝒜 m, ∃ y ∈ 𝒜 (-m), ∃ N : ℕ, x * y = (∏ j, a j * c j) ^ N}
      zero_mem' := by
        refine ⟨1, SetLike.GradedOne.one_mem, 1, ?_, 0, by simp⟩
        rw [neg_zero]
        exact SetLike.GradedOne.one_mem
      add_mem' := by
        rintro m m' ⟨x, hx, y, hy, N, e⟩ ⟨x', hx', y', hy', N', e'⟩
        refine ⟨x * x', SetLike.mul_mem_graded hx hx', y * y', ?_, N + N', ?_⟩
        · rw [neg_add]
          exact SetLike.mul_mem_graded hy hy'
        · rw [pow_add, ← e, ← e']
          ring
      neg_mem' := by
        rintro m ⟨x, hx, y, hy, N, e⟩
        refine ⟨y, hy, x, ?_, N, by rw [mul_comm, e]⟩
        rwa [neg_neg] }
  have hH : Submodule.span ℤ (Set.range b) ≤ AddSubgroup.toIntSubmodule H := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨a j, ha j, c j * ∏ i ∈ Finset.univ.erase j, a i * c i, ?_, 1, ?_⟩
    · have h := SetLike.mul_mem_graded (hc j) (hprod (Finset.univ.erase j))
      rwa [add_zero] at h
    · rw [pow_one, ← mul_assoc, Finset.mul_prod_erase Finset.univ (fun i => a i * c i)
        (Finset.mem_univ j)]
  exact fun m => hH (b.mem_span m)

/-- Target for `Spec.FreeQuotientSmoothAway`. -/
theorem freeQuotientSmoothAway : Spec.FreeQuotientSmoothAway.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ b h hb hA
  classical
  let B := Localization.Away (h : A)
  let B₀ := Localization.Away h
  let α : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  have hαh : IsUnit (α h) := IsLocalization.Away.algebraMap_isUnit (h : A)
  choose a ha c hc N hac using hb
  have hunit : ∀ j, IsUnit (α (a j)) := fun j => by
    refine isUnit_of_mul_isUnit_left (y := α (c j)) ?_
    rw [← map_mul, hac, map_pow]
    exact hαh.pow _
  let v : κ → Bˣ := fun j => (hunit j).unit
  let u : Multiplicative ι →* Bˣ := unitsHomOfBasis b v
  -- `u m` is "homogeneous of degree `m`" in `B`, and so is its inverse
  let H : AddSubgroup ι :=
    { carrier := {m | (∃ x ∈ 𝒜 m, ∃ n : ℕ, ((u (.ofAdd m) : Bˣ) : B) * α h ^ n = α x) ∧
        ∃ x ∈ 𝒜 (-m), ∃ n : ℕ, ((u (.ofAdd (-m)) : Bˣ) : B) * α h ^ n = α x}
      zero_mem' := by
        have h1 : ∃ x ∈ 𝒜 (0 : ι), ∃ n : ℕ, ((u (.ofAdd 0) : Bˣ) : B) * α h ^ n = α x :=
          ⟨1, SetLike.GradedOne.one_mem, 0, by simp⟩
        refine ⟨h1, ?_⟩
        rw [neg_zero]
        exact h1
      add_mem' := by
        have hadd : ∀ m m' : ι,
            (∃ x ∈ 𝒜 m, ∃ n : ℕ, ((u (.ofAdd m) : Bˣ) : B) * α h ^ n = α x) →
            (∃ x ∈ 𝒜 m', ∃ n : ℕ, ((u (.ofAdd m') : Bˣ) : B) * α h ^ n = α x) →
            ∃ x ∈ 𝒜 (m + m'), ∃ n : ℕ, ((u (.ofAdd (m + m')) : Bˣ) : B) * α h ^ n = α x := by
          rintro m m' ⟨x, hx, n, e⟩ ⟨x', hx', n', e'⟩
          refine ⟨x * x', SetLike.mul_mem_graded hx hx', n + n', ?_⟩
          rw [ofAdd_add, map_mul, Units.val_mul, pow_add, map_mul, ← e, ← e']
          ring
        rintro m m' ⟨h1, h2⟩ ⟨h1', h2'⟩
        refine ⟨hadd m m' h1 h1', ?_⟩
        rw [neg_add]
        exact hadd _ _ h2 h2'
      neg_mem' := by
        rintro m ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [neg_neg]
        exact h1 }
  have hH : Submodule.span ℤ (Set.range b) ≤ AddSubgroup.toIntSubmodule H := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have huj : u (.ofAdd (b j)) = v j := unitsHomOfBasis_basis b v j
    have hvj : ((v j : Bˣ) : B) = α (a j) := (hunit j).unit_spec
    refine ⟨⟨a j, ha j, 0, ?_⟩, c j, hc j, N j, ?_⟩
    · rw [huj, hvj, pow_zero, mul_one]
    · rw [ofAdd_neg, map_inv, huj, ← map_pow, ← hac j, map_mul, ← hvj, ← mul_assoc,
        Units.inv_mul, one_mul]
  have key : ∀ m : ι, ∃ x ∈ 𝒜 (-m), ∃ n : ℕ,
      (((u (.ofAdd m))⁻¹ : Bˣ) : B) * α h ^ n = α x := by
    intro m
    obtain ⟨-, x, hx, n, e⟩ := hH (b.mem_span m)
    refine ⟨x, hx, n, ?_⟩
    rw [← e, ofAdd_neg, map_inv]
  -- the endomorphism `ρ` of `B`
  let σ : A →ₐ[k] B := untwistHom 𝒜 α u
  have hσ0 : ∀ x : A, x ∈ 𝒜 0 → σ x = α x := by
    intro x hx
    rw [untwistHom_of_mem 𝒜 α u hx]
    simp
  have hh0 : (h : A) ∈ 𝒜 0 := h.2
  have hσunit : ∀ y : Submonoid.powers (h : A), IsUnit (σ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hσ0 _ hh0]
    exact hαh.pow n
  let ρ : B →ₐ[k] B := IsLocalization.liftAlgHom (M := Submonoid.powers (h : A)) (f := σ) hσunit
  have hρα : ∀ x : A, ρ (α x) = σ x := fun x => IsLocalization.lift_eq hσunit x
  -- the map `(A_0)_h → A_h`
  let α₀ : SetLike.GradeZero.subalgebra 𝒜 →ₐ[k] B := α.comp (SetLike.GradeZero.subalgebra 𝒜).val
  have hα₀unit : ∀ y : Submonoid.powers h, IsUnit (α₀ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hαh.pow n
  let j : B₀ →ₐ[k] B := IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := α₀) hα₀unit
  have hj : ∀ x : SetLike.GradeZero.subalgebra 𝒜,
      j (algebraMap (SetLike.GradeZero.subalgebra 𝒜) B₀ x) = α x :=
    fun x => IsLocalization.lift_eq hα₀unit x
  have hjh : j (algebraMap (SetLike.GradeZero.subalgebra 𝒜) B₀ h) = α h := hj h
  obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B₀) h).exists_right_inv
  have hjw : α h * j w = 1 := by rw [← hjh, ← map_mul, hw, map_one]
  -- `ρ` is the identity on the image of `j`
  have hρj : ∀ x : B₀, ρ (j x) = j x := by
    intro x
    obtain ⟨n, a₀, hx⟩ := IsLocalization.Away.surj h x
    have e2 : j x * α h ^ n = α a₀ := by rw [← hjh, ← map_pow, ← map_mul, hx, hj]
    have e1 : ρ (j x) * α h ^ n = α a₀ := by
      have : ρ (j x * α h ^ n) = ρ (j x) * α h ^ n := by
        rw [map_mul, map_pow, hρα, hσ0 _ hh0]
      rw [← this, e2, hρα, hσ0 _ a₀.2]
    exact (hαh.pow n).mul_left_inj.1 (e1.trans e2.symm)
  -- the image of `ρ` lies in the image of `j`
  have hmem : ∀ (y : B) (n : ℕ) (a₀ : A), a₀ ∈ 𝒜 0 → y * α h ^ n = α a₀ → y ∈ j.range := by
    intro y n a₀ ha₀ e
    refine ⟨algebraMap (SetLike.GradeZero.subalgebra 𝒜) B₀ ⟨a₀, ha₀⟩ * w ^ n, ?_⟩
    change j (algebraMap (SetLike.GradeZero.subalgebra 𝒜) B₀ ⟨a₀, ha₀⟩ * w ^ n) = y
    rw [map_mul, map_pow, hj]
    change α a₀ * j w ^ n = y
    rw [← e, mul_assoc, ← mul_pow, hjw, one_pow, mul_one]
  have hσrange : ∀ x : A, σ x ∈ j.range := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | homogeneous x =>
      rename_i m
      obtain ⟨y, hy, n, e⟩ := key m
      have hxy : (x : A) * y ∈ 𝒜 0 := by
        have h := SetLike.mul_mem_graded x.2 hy
        rwa [add_neg_cancel] at h
      refine hmem _ n _ hxy ?_
      rw [untwistHom_of_mem 𝒜 α u x.2, mul_assoc, e, map_mul]
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  have hρrange : ∀ x : B, ρ x ∈ j.range := by
    intro x
    obtain ⟨n, a', hx⟩ := IsLocalization.Away.surj (h : A) x
    have e : ρ x * α h ^ n = σ a' := by
      have : ρ (x * α h ^ n) = ρ x * α h ^ n := by
        rw [map_mul, map_pow, hρα, hσ0 _ hh0]
      rw [← this]
      change ρ (x * algebraMap A B (h : A) ^ n) = σ a'
      rw [hx]
      exact hρα a'
    have e' : ρ x = σ a' * j w ^ n := by
      rw [← e, mul_assoc, ← mul_pow, hjw, one_pow, mul_one]
    rw [e']
    exact mul_mem (hσrange a') (pow_mem (AlgHom.mem_range_self j w) n)
  -- `j` is injective
  have hinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a₀, hxa⟩ := IsLocalization.Away.surj h x
    have h0 : algebraMap A B (a₀ : A) = 0 := by
      change α (a₀ : A) = 0
      rw [← hj, ← hxa, map_mul, hx, zero_mul]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (h : A)) B _).1 h0
    have h0' : algebraMap (SetLike.GradeZero.subalgebra 𝒜) B₀ a₀ = 0 := by
      refine (IsLocalization.map_eq_zero_iff (Submonoid.powers h) B₀ _).2 ⟨⟨h ^ l, l, rfl⟩, ?_⟩
      exact Subtype.ext hl
    rw [h0'] at hxa
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := B₀) h n).mul_left_eq_zero).1 hxa
  -- smoothness
  have : Algebra.Smooth k A := hA
  have : Algebra.Smooth A B := Algebra.Smooth.of_isLocalization_Away (h : A)
  have : Algebra.Smooth k B := Algebra.Smooth.comp k A B
  have hR : Algebra.Smooth k j.range := by
    refine smooth_of_retract j.range.val (ρ.codRestrict j.range hρrange) ?_
    ext ⟨y, x, rfl⟩
    exact hρj x
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective j hinj).symm

/-- Target for `Spec.FreeQuotientSmooth`. -/
theorem freeQuotientSmooth : Spec.FreeQuotientSmooth.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ _ b hA hfree
  rw [← RingHom.smooth_algebraMap]
  let s : Set (SetLike.GradeZero.subalgebra 𝒜) :=
    {h | ∀ j : κ, ∃ a ∈ 𝒜 (b j), ∃ c ∈ 𝒜 (-(b j)), ∃ N : ℕ, a * c = (h : A) ^ N}
  refine RingHom.Smooth.ofLocalizationSpanTarget
    (algebraMap k (SetLike.GradeZero.subalgebra 𝒜)) s ?_ ?_
  · by_contra hs
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨h, hh𝔪, hh⟩ := freeLocalHomogeneousUnits k A ι 𝒜 κ b hfree 𝔪 h𝔪.isPrime
    exact hh𝔪 (hle (Ideal.subset_span fun j => hh (b j)))
  · rintro ⟨h, hh⟩
    rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
    exact freeQuotientSmoothAway k A ι 𝒜 κ b h hh hA

end QHKernels.RouteC

end
