module

/-
Resolution/M2Graded.lean — proofs for task T053 (= C08, C09 of lean/PLAN-scheme-M.md, milestone M2):
the grading of a localisation at a homogeneous element, and the `A_f` form of L4.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `awayPiece 𝒜 hf m`, `awayPiece.gradedAlgebra`: the `ι`-grading of `A_f` for `f` homogeneous
  (`ι` a commutative group); the decomposition map is the lift to `A_f` of
  `A → ⨁_m (A_f)_m`, `a ↦ Σ a_i/1`.  `awayGradingExists : Spec.AwayGradingExists`.
* `smooth_of_range_eq`: two rings with the same image in a third ring are isomorphic, and
  smoothness of a map into one passes to the other.
* `comap_isHomogeneous`: preimages of homogeneous ideals under graded maps.
* `freeQuotientSmoothAwayHomogeneous`: `freeQuotientSmooth` (Resolution/FreeSmooth.lean) applied to
  `A_f` with its grading; `(A_f)_0` and `HomogeneousLocalization.Away 𝒜 f` have the same image in
  `A_f`.
* `rayChartSmoothOfFree`: the same for a chart of the `Proj` of a ray subring.
-/
public import QHKernels.Spec.RouteCM2
public import QHKernels.Resolution.FreeSmooth
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

@[expose] public section

namespace QHKernels.RouteC

open DirectSum

universe u v w

section OfHelpers

variable {k L ι : Type*} [CommRing k] [CommRing L] [Algebra k L] [AddCommMonoid ι] [DecidableEq ι]
  (𝒢 : ι → Submodule k L) [SetLike.GradedMonoid 𝒢]

omit [AddCommMonoid ι] [SetLike.GradedMonoid 𝒢] in
theorem of_congr_index {i j : ι} (h : i = j) (x : 𝒢 i) (y : 𝒢 j) (hxy : (x : L) = y) :
    DirectSum.of (fun i => 𝒢 i) i x = DirectSum.of (fun i => 𝒢 i) j y := by
  subst h
  rw [Subtype.ext hxy]

theorem of_mul_of_mem {i j l : ι} {x y : L} (hx : x ∈ 𝒢 i) (hy : y ∈ 𝒢 j) (h : i + j = l)
    (hxy : x * y ∈ 𝒢 l) :
    DirectSum.of (fun i => 𝒢 i) i ⟨x, hx⟩ * DirectSum.of (fun i => 𝒢 i) j ⟨y, hy⟩ =
      DirectSum.of (fun i => 𝒢 i) l ⟨x * y, hxy⟩ := by
  rw [DirectSum.of_mul_of]
  exact of_congr_index 𝒢 h _ _ rfl

theorem of_pow_mem {i l : ι} {x : L} (hx : x ∈ 𝒢 i) (n : ℕ) (h : n • i = l)
    (hxn : x ^ n ∈ 𝒢 l) :
    DirectSum.of (fun i => 𝒢 i) i ⟨x, hx⟩ ^ n = DirectSum.of (fun i => 𝒢 i) l ⟨x ^ n, hxn⟩ := by
  rw [DirectSum.ofPow]
  exact of_congr_index 𝒢 h _ _ rfl

theorem one_eq_of_mem (h1 : (1 : L) ∈ 𝒢 0) :
    (1 : ⨁ i, 𝒢 i) = DirectSum.of (fun i => 𝒢 i) 0 ⟨1, h1⟩ := rfl

end OfHelpers

section Away

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {d : ι} {f : A} (hf : f ∈ 𝒜 d)

/-- The degree-`m` piece of the localisation `A_f` at a homogeneous element `f` of degree `d`:
the elements `x` with `x · f^n ∈` (image of) `A_{m + n d}` for some `n`. -/
def awayPiece (m : ι) : Submodule k (Localization.Away f) where
  carrier := {x | ∃ n : ℕ, ∃ a ∈ 𝒜 (m + n • d),
    x * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, ha, hxa⟩ ⟨n', b, hb, hyb⟩
    refine ⟨n + n', a * f ^ n' + b * f ^ n, ?_, ?_⟩
    · have h1 : a * f ^ n' ∈ 𝒜 (m + n • d + n' • d) :=
        SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n' hf)
      have h2 : b * f ^ n ∈ 𝒜 (m + n' • d + n • d) :=
        SetLike.mul_mem_graded hb (SetLike.pow_mem_graded n hf)
      rw [show m + (n + n') • d = m + n • d + n' • d by rw [add_smul, add_assoc]]
      refine add_mem h1 ?_
      rw [show m + n • d + n' • d = m + n' • d + n • d by abel]
      exact h2
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hxa, ← hyb, pow_add]
      ring
  smul_mem' := by
    rintro c x ⟨n, a, ha, hxa⟩
    refine ⟨n, c • a, Submodule.smul_mem _ c ha, ?_⟩
    rw [Algebra.smul_mul_assoc, hxa]
    exact (map_smul (IsScalarTower.toAlgHom k A (Localization.Away f)) c a).symm

theorem mem_awayPiece {m : ι} {x : Localization.Away f} :
    x ∈ awayPiece 𝒜 hf m ↔ ∃ n : ℕ, ∃ a ∈ 𝒜 (m + n • d),
      x * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a :=
  Iff.rfl

theorem algebraMap_mem_awayPiece {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    algebraMap A (Localization.Away f) a ∈ awayPiece 𝒜 hf m :=
  ⟨0, a, by simpa using ha, by simp⟩

instance awayPiece.gradedMonoid : SetLike.GradedMonoid (awayPiece 𝒜 hf) where
  one_mem := ⟨0, 1, by simpa using SetLike.GradedOne.one_mem (A := 𝒜), by simp⟩
  mul_mem := by
    rintro i j x y ⟨n, a, ha, hxa⟩ ⟨n', b, hb, hyb⟩
    refine ⟨n + n', a * b, ?_, ?_⟩
    · have h := SetLike.mul_mem_graded ha hb
      rw [show i + j + (n + n') • d = i + n • d + (j + n' • d) by rw [add_smul]; abel]
      exact h
    · rw [map_mul, ← hxa, ← hyb, pow_add]
      ring

/-- The map `A → ⨁_m (A_f)_m` sending a homogeneous `a` of degree `i` to `a/1` in degree `i`. -/
noncomputable def awaySigma : A →ₐ[k] ⨁ m, awayPiece 𝒜 hf m :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i)
    (fun i => (DirectSum.lof k ι (fun m => awayPiece 𝒜 hf m) i).comp
      (LinearMap.codRestrict (awayPiece 𝒜 hf i)
        ((IsScalarTower.toAlgHom k A (Localization.Away f)).toLinearMap.comp (𝒜 i).subtype)
        (fun a => algebraMap_mem_awayPiece 𝒜 hf a.2)))
    (by
      rw [DirectSum.one_def]
      refine of_congr_index (awayPiece 𝒜 hf) rfl _ _ ?_
      change algebraMap A (Localization.Away f) (1 : A) = 1
      rw [map_one])
    (by
      intro i j ai aj
      change DirectSum.of _ _ _ = DirectSum.of _ _ _ * DirectSum.of _ _ _
      rw [DirectSum.of_mul_of]
      refine of_congr_index (awayPiece 𝒜 hf) rfl _ _ ?_
      change algebraMap A (Localization.Away f) ((ai : A) * (aj : A)) = _
      rw [map_mul]
      rfl)).comp (decomposeAlgEquiv 𝒜).toAlgHom

theorem awaySigma_of_mem {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    awaySigma 𝒜 hf a = DirectSum.of (fun m => awayPiece 𝒜 hf m) m
      ⟨algebraMap A (Localization.Away f) a, algebraMap_mem_awayPiece 𝒜 hf ha⟩ := by
  lift a to 𝒜 m using ha
  rw [awaySigma, AlgHom.comp_apply]
  change DirectSum.toAlgebra k _ _ _ _ (decompose 𝒜 (a : A)) = _
  rw [decompose_coe]
  exact toAddMonoid_of (fun i => ((DirectSum.lof k ι (fun m => awayPiece 𝒜 hf m) i).comp
      (LinearMap.codRestrict (awayPiece 𝒜 hf i)
        ((IsScalarTower.toAlgHom k A (Localization.Away f)).toLinearMap.comp (𝒜 i).subtype)
        (fun a => algebraMap_mem_awayPiece 𝒜 hf a.2))).toAddMonoidHom) m a

theorem coe_awaySigma (a : A) :
    DirectSum.coeAlgHom (awayPiece 𝒜 hf) (awaySigma 𝒜 hf a) =
      algebraMap A (Localization.Away f) a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => rw [awaySigma_of_mem 𝒜 hf a.2, DirectSum.coeAlgHom_of]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

theorem isUnit_awaySigma (y : Submonoid.powers f) : IsUnit (awaySigma 𝒜 hf (y : A)) := by
  obtain ⟨_, n, rfl⟩ := y
  rw [map_pow]
  refine IsUnit.pow n ?_
  obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).exists_right_inv
  have hwmem : w ∈ awayPiece 𝒜 hf (-d) :=
    ⟨1, 1, by simpa using SetLike.GradedOne.one_mem (A := 𝒜), by
      rw [pow_one, mul_comm, hw, map_one]⟩
  rw [awaySigma_of_mem 𝒜 hf hf]
  refine IsUnit.of_mul_eq_one (DirectSum.of (fun m => awayPiece 𝒜 hf m) (-d) ⟨w, hwmem⟩) ?_
  rw [of_mul_of_mem (awayPiece 𝒜 hf) _ _ (add_neg_cancel d)
    (by rw [hw]; exact SetLike.GradedOne.one_mem)]
  rw [DirectSum.one_def]
  exact of_congr_index (awayPiece 𝒜 hf) rfl _ _ hw

/-- The decomposition map of `A_f`. -/
noncomputable def awayDecompose : Localization.Away f →ₐ[k] ⨁ m, awayPiece 𝒜 hf m :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := awaySigma 𝒜 hf) (isUnit_awaySigma 𝒜 hf)

theorem awayDecompose_algebraMap (a : A) :
    awayDecompose 𝒜 hf (algebraMap A (Localization.Away f) a) = awaySigma 𝒜 hf a :=
  IsLocalization.lift_eq (isUnit_awaySigma 𝒜 hf) a

/-- The grading of the localisation `A_f` of a graded algebra at a homogeneous element. -/
noncomputable instance awayPiece.gradedAlgebra : GradedAlgebra (awayPiece 𝒜 hf) :=
  GradedAlgebra.ofAlgHom (awayPiece 𝒜 hf) (awayDecompose 𝒜 hf)
    (by
      have h : (((DirectSum.coeAlgHom (awayPiece 𝒜 hf)).comp (awayDecompose 𝒜 hf) :
          Localization.Away f →ₐ[k] Localization.Away f) : Localization.Away f →+* _) =
          RingHom.id (Localization.Away f) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers f)
        ext a
        change DirectSum.coeAlgHom (awayPiece 𝒜 hf)
          (awayDecompose 𝒜 hf (algebraMap A (Localization.Away f) a)) = algebraMap A _ a
        rw [awayDecompose_algebraMap, coe_awaySigma]
      exact AlgHom.ext fun x => RingHom.congr_fun h x)
    (by
      intro m x
      obtain ⟨n, a, ha, hxa⟩ := x.2
      have hfm : algebraMap A (Localization.Away f) f ∈ awayPiece 𝒜 hf d :=
        algebraMap_mem_awayPiece 𝒜 hf hf
      have hu : IsUnit (DirectSum.of (fun m => awayPiece 𝒜 hf m) d
          ⟨algebraMap A (Localization.Away f) f, hfm⟩ ^ n) := by
        rw [← awaySigma_of_mem 𝒜 hf hf, ← map_pow]
        exact isUnit_awaySigma 𝒜 hf ⟨f ^ n, n, rfl⟩
      refine hu.mul_left_inj.1 ?_
      have hpow : algebraMap A (Localization.Away f) f ^ n ∈ awayPiece 𝒜 hf (n • d) :=
        SetLike.pow_mem_graded n hfm
      have hmem : (x : Localization.Away f) * algebraMap A (Localization.Away f) f ^ n ∈
          awayPiece 𝒜 hf (m + n • d) := by
        rw [hxa]; exact algebraMap_mem_awayPiece 𝒜 hf ha
      have e2 : DirectSum.of (fun m => awayPiece 𝒜 hf m) m x *
          DirectSum.of (fun m => awayPiece 𝒜 hf m) (n • d)
            ⟨algebraMap A (Localization.Away f) f ^ n, hpow⟩ =
          DirectSum.of (fun m => awayPiece 𝒜 hf m) (m + n • d)
            ⟨(x : Localization.Away f) * algebraMap A (Localization.Away f) f ^ n, hmem⟩ :=
        of_mul_of_mem (awayPiece 𝒜 hf) x.2 hpow rfl hmem
      have e1 : awayDecompose 𝒜 hf (x : Localization.Away f) *
          DirectSum.of (fun m => awayPiece 𝒜 hf m) (n • d)
            ⟨algebraMap A (Localization.Away f) f ^ n, hpow⟩ =
          awayDecompose 𝒜 hf ((x : Localization.Away f) *
            algebraMap A (Localization.Away f) f ^ n) := by
        rw [map_mul, map_pow, awayDecompose_algebraMap, awaySigma_of_mem 𝒜 hf hf,
          of_pow_mem (awayPiece 𝒜 hf) hfm n rfl hpow]
      rw [of_pow_mem (awayPiece 𝒜 hf) hfm n rfl hpow, e1, e2]
      refine (congrArg (awayDecompose 𝒜 hf) hxa).trans ?_
      rw [awayDecompose_algebraMap, awaySigma_of_mem 𝒜 hf ha]
      exact of_congr_index (awayPiece 𝒜 hf) rfl _ _ hxa.symm)

end Away

/-- Target for `Spec.AwayGradingExists`. -/
theorem awayGradingExists : Spec.AwayGradingExists.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ d f hf
  exact ⟨awayPiece 𝒜 hf, awayPiece.gradedAlgebra 𝒜 hf, fun m x => Iff.rfl⟩

section Transfer

/-- Two rings with the same image in a third one: smoothness of a map into one of them passes
to the other. -/
theorem smooth_of_range_eq {k T₁ T₂ L : Type*} [CommRing k] [CommRing T₁] [CommRing T₂]
    [CommRing L] (i₁ : T₁ →+* L) (i₂ : T₂ →+* L) (h₁ : Function.Injective i₁)
    (h₂ : Function.Injective i₂) (hr₁ : ∀ t : T₁, ∃ t' : T₂, i₂ t' = i₁ t)
    (hr₂ : ∀ t : T₂, ∃ t' : T₁, i₁ t' = i₂ t)
    (c₁ : k →+* T₁) (c₂ : k →+* T₂) (hc : ∀ x, i₁ (c₁ x) = i₂ (c₂ x)) (hs : c₂.Smooth) :
    c₁.Smooth := by
  choose g hg using hr₂
  let G : T₂ →+* T₁ :=
    { toFun := g
      map_one' := h₁ (by rw [hg, map_one, map_one])
      map_mul' := fun a b => h₁ (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := h₁ (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => h₁ (by rw [hg, map_add, map_add, hg, hg]) }
  have hG : Function.Bijective G := by
    refine ⟨fun a b hab => h₂ ?_, fun t => ?_⟩
    · rw [← hg a, ← hg b]
      exact congrArg i₁ hab
    · obtain ⟨t', ht'⟩ := hr₁ t
      exact ⟨t', h₁ ((hg t').trans ht')⟩
  have e : c₁ = G.comp c₂ := by
    ext x
    exact h₁ ((hc x).trans (hg (c₂ x)).symm)
  rw [e]
  exact hs.comp (RingHom.Smooth.of_bijective hG)

/-- The preimage of a homogeneous ideal under a ring map that respects the gradings (along an
injective map of the grading monoids) is homogeneous. -/
theorem comap_isHomogeneous {A A' ι ι' σ σ' : Type*} [CommRing A] [CommRing A']
    [AddMonoid ι] [AddMonoid ι'] [DecidableEq ι] [DecidableEq ι']
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike σ' A'] [AddSubgroupClass σ' A']
    (𝒜 : ι → σ) [GradedRing 𝒜] (𝒜' : ι' → σ') [GradedRing 𝒜']
    (φ : A →+* A') (e : ι → ι') (he : Function.Injective e)
    (hφ : ∀ i a, a ∈ 𝒜 i → φ a ∈ 𝒜' (e i)) {P : Ideal A'} (hP : P.IsHomogeneous 𝒜') :
    (P.comap φ).IsHomogeneous 𝒜 := by
  classical
  intro i a ha
  have h := hP (e i) ha
  suffices hs : (decompose 𝒜' (φ a) (e i) : A') = φ (decompose 𝒜 a i) by
    rw [Ideal.mem_comap, ← hs]
    exact h
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum, decompose_sum,
    DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single i]
  · exact decompose_of_mem_same 𝒜' (hφ i _ (SetLike.coe_mem _))
  · intro j _ hj
    exact decompose_of_mem_ne 𝒜' (hφ j _ (SetLike.coe_mem _)) (he.ne hj)
  · intro hi
    rw [DFinsupp.notMem_support_iff] at hi
    simp [hi]

end Transfer

open HomogeneousLocalization in
/-- Target for `Spec.FreeQuotientSmoothAwayHomogeneous`. -/
theorem freeQuotientSmoothAwayHomogeneous : Spec.FreeQuotientSmoothAwayHomogeneous.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ _ b d f hf hsm hfree
  have hfree' : ∀ P : Ideal (Localization.Away f), P.IsPrime →
      P.IsHomogeneous (awayPiece 𝒜 hf) → Spec.stabLattice (awayPiece 𝒜 hf) P = ⊤ := by
    intro P hP hPh
    have hQh : (P.comap (algebraMap A (Localization.Away f))).IsHomogeneous 𝒜 :=
      comap_isHomogeneous 𝒜 (awayPiece 𝒜 hf) (algebraMap A (Localization.Away f)) id
        Function.injective_id (fun i a ha => algebraMap_mem_awayPiece 𝒜 hf ha) hPh
    have hfQ : f ∉ P.comap (algebraMap A (Localization.Away f)) := fun h =>
      hP.ne_top (P.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit f))
    have h := hfree _ (hP.comap _) hQh hfQ
    rw [eq_top_iff, ← h]
    refine AddSubgroup.closure_mono ?_
    rintro m ⟨a, ha, haP⟩
    exact ⟨_, algebraMap_mem_awayPiece 𝒜 hf ha, haP⟩
  have hS : Algebra.Smooth k (SetLike.GradeZero.subalgebra (awayPiece 𝒜 hf)) :=
    freeQuotientSmooth k (Localization.Away f) ι (awayPiece 𝒜 hf) κ b hsm hfree'
  refine smooth_of_range_eq (algebraMap (Away 𝒜 f) (Localization.Away f))
    (SetLike.GradeZero.subalgebra (awayPiece 𝒜 hf)).val.toRingHom
    (HomogeneousLocalization.val_injective _) Subtype.val_injective ?_ ?_ _
    (algebraMap k (SetLike.GradeZero.subalgebra (awayPiece 𝒜 hf))) ?_
    (RingHom.smooth_algebraMap.mpr hS)
  · intro t
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf t
    refine ⟨⟨(Away.mk 𝒜 hf n a ha).val, n, a, by simpa using ha, ?_⟩, rfl⟩
    rw [Away.val_mk, Localization.mk_eq_mk', ← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  · rintro ⟨x, n, a, ha, hxa⟩
    rw [zero_add] at ha
    refine ⟨Away.mk 𝒜 hf n a ha, ?_⟩
    change (Away.mk 𝒜 hf n a ha).val = x
    rw [Away.val_mk, Localization.mk_eq_mk']
    symm
    rw [IsLocalization.eq_mk'_iff_mul_eq, map_pow]
    exact hxa
  · intro x
    change (fromZeroRingHom 𝒜 (Submonoid.powers f) (algebraMap k (𝒜 0) x)).val =
      algebraMap k (Localization.Away f) x
    rw [IsScalarTower.algebraMap_apply k A (Localization.Away f)]
    change Localization.mk _ 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl

theorem awayMap_algebraMap {S A : Type*} [CommRing S] [CommRing A] (φ : S →+* A) (F s : S) :
    Localization.awayMap φ F (algebraMap S (Localization.Away F) s) =
      algebraMap A (Localization.Away (φ F)) (φ s) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem awayMap_mk {S A : Type*} [CommRing S] [CommRing A] (φ : S →+* A) (F s : S) (n : ℕ) :
    Localization.awayMap φ F (Localization.mk s (⟨F ^ n, n, rfl⟩ : Submonoid.powers F)) =
      Localization.mk (φ s) (⟨φ F ^ n, n, rfl⟩ : Submonoid.powers (φ F)) := by
  rw [Localization.mk_eq_mk'_apply (φ s), IsLocalization.eq_mk'_iff_mul_eq]
  have h : Localization.mk s (⟨F ^ n, n, rfl⟩ : Submonoid.powers F) *
      algebraMap S (Localization.Away F) (F ^ n) = algebraMap S (Localization.Away F) s := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h2 := congrArg (Localization.awayMap φ F) h
  rw [map_mul] at h2
  simpa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq] using h2

open HomogeneousLocalization in
/-- Target for `Spec.RayChartSmoothOfFree`. -/
theorem rayChartSmoothOfFree : Spec.RayChartSmoothOfFree.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ _ b χ S _ _ ℬ _ φ hφ j F hF hsm hfree
  have hφF : φ F ∈ 𝒜 (j • χ) := (hφ.2 j _).mp ⟨F, hF, rfl⟩
  have key := freeQuotientSmoothAwayHomogeneous k A ι 𝒜 κ b (j • χ) (φ F) hφF hsm hfree
  have hinj : Function.Injective (Localization.awayMap (φ : S →+* A) F) :=
    IsLocalization.map_injective_of_injective _ _ _ hφ.1
  refine smooth_of_range_eq
    ((Localization.awayMap (φ : S →+* A) F).comp (algebraMap (Away ℬ F) (Localization.Away F)))
    (algebraMap (Away 𝒜 (φ F)) (Localization.Away (φ F)))
    (hinj.comp (HomogeneousLocalization.val_injective _))
    (HomogeneousLocalization.val_injective _) ?_ ?_ _ _ ?_ key
  · intro t
    obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective ℬ hF t
    have hs' : φ s ∈ 𝒜 (n • j • χ) := by
      rw [← mul_smul, ← smul_eq_mul]
      exact (hφ.2 _ _).mp ⟨s, hs, rfl⟩
    refine ⟨Away.mk 𝒜 hφF n (φ s) hs', ?_⟩
    change (Away.mk 𝒜 hφF n (φ s) hs').val =
      Localization.awayMap (φ : S →+* A) F (Away.mk ℬ hF n s hs).val
    exact (awayMap_mk (φ : S →+* A) F s n).symm
  · intro t
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hφF t
    have ha' : a ∈ 𝒜 ((n • j) • χ) := by
      rw [smul_eq_mul, mul_smul]
      exact ha
    obtain ⟨s, hs, rfl⟩ := (hφ.2 _ _).mpr ha'
    refine ⟨Away.mk ℬ hF n s hs, ?_⟩
    change Localization.awayMap (φ : S →+* A) F (Away.mk ℬ hF n s hs).val =
      (Away.mk 𝒜 hφF n (φ s) ha).val
    exact awayMap_mk (φ : S →+* A) F s n
  · intro x
    change Localization.awayMap (φ : S →+* A) F
      (fromZeroRingHom ℬ (Submonoid.powers F) (algebraMap k (ℬ 0) x)).val =
      (fromZeroRingHom 𝒜 (Submonoid.powers (φ F)) (algebraMap k (𝒜 0) x)).val
    change Localization.awayMap (φ : S →+* A) F (Localization.mk _ 1) = Localization.mk _ 1
    rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap]
    exact (awayMap_algebraMap (φ : S →+* A) F _).trans (congrArg _ (φ.commutes x))

end QHKernels.RouteC

end
