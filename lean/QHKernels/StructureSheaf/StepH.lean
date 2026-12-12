module

/-
StructureSheaf/StepH.lean — a finite family of homogeneous elements with smooth localisations that
cuts out the semistable locus of a valid stage.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `smooth_away_mul`: `A_{hg}` is smooth over `k` if `A_h` is.
* `smooth_away_prod`: for a non-empty finite set `σ`, `A_{∏_{j ∈ σ} h_j}` is smooth if every
  `A_{h_j}` is.
* `exists_smooth_ray_family`: for a valid stage and `r > 0` there are finitely many non-zero
  homogeneous `h_α` of degrees `r • m_α` with `A_{h_α}` smooth and
  `√(h_α : α) = √(S_+ A)` (`rayIrrelevant`).  The `h_α` are of the form `(h f)^r` with `h`
  homogeneous, `A_h` smooth, and `f ∈ A_{jχ}`, `j > 0`; the ideal they generate is homogeneous,
  every homogeneous prime containing it contains `S_+ A` (`routeCStageGoodEq` and (I1)), and
  `A` is Noetherian.
-/
public import QHKernels.Resolution.ModelMain
public import QHKernels.StructureSheaf.HomRadical

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.RouteC

universe u

/-- `A_{hg}` is smooth if `A_h` is. -/
theorem smooth_away_mul {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (h g : A)
    (hsm : Algebra.Smooth k (Localization.Away h)) :
    Algebra.Smooth k (Localization.Away (h * g)) := by
  have h1 : Algebra.Smooth (Localization.Away h)
      (Localization.Away (algebraMap A (Localization.Away h) g)) :=
    Algebra.Smooth.of_isLocalization_Away (algebraMap A (Localization.Away h) g)
  have h2 : Algebra.Smooth k (Localization.Away (algebraMap A (Localization.Away h) g)) :=
    Algebra.Smooth.comp k (Localization.Away h) _
  have i2 : IsLocalization.Away (h * g)
      (Localization.Away (algebraMap A (Localization.Away h) g)) := inferInstance
  exact Algebra.Smooth.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (h * g))
    (Localization.Away (algebraMap A (Localization.Away h) g))
    (Localization.Away (h * g))).restrictScalars k)

/-- The localisation at a non-empty finite product is smooth if the localisation at every factor
is. -/
theorem smooth_away_prod {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {J : Type}
    [DecidableEq J] (h : J → A) (hsm : ∀ j, Algebra.Smooth k (Localization.Away (h j)))
    (σ : Finset J) (hσ : σ.Nonempty) :
    Algebra.Smooth k (Localization.Away (∏ j ∈ σ, h j)) := by
  obtain ⟨j, hj⟩ := hσ
  rw [← Finset.mul_prod_erase σ h hj]
  exact smooth_away_mul (h j) _ (hsm j)

/-- For a valid stage and `r > 0`: a finite family of non-zero homogeneous elements `h α` of
degrees `r • mh α`, with smooth localisations, generating an ideal with the same radical as
`rayIrrelevant`. -/
theorem exists_smooth_ray_family {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (Ρ : Set R) (s : RouteCStage k R) (hv : s.Valid Ρ) (r : ℕ) (hr : 0 < r) :
    ∃ (a : ℕ) (h : Fin a → s.A) (mh : Fin a → s.ι), (∀ α, h α ∈ s.𝒜 (r • mh α)) ∧
      (∀ α, h α ≠ 0) ∧ (∀ α, Algebra.Smooth k (Localization.Away (h α))) ∧
      (Ideal.span (Set.range h)).radical = (rayIrrelevant s.𝒜 s.χ).radical := by
  have hinv := hv.1
  have := hinv.isDomain
  have := hinv.free
  have := hinv.finiteType
  have hnoeth : IsNoetherianRing s.A := Algebra.FiniteType.isNoetherianRing k s.A
  let T : Set s.A := {t | t ≠ 0 ∧ ∃ m : s.ι, ∃ h ∈ s.𝒜 m, ∃ j : ℕ, 0 < j ∧ ∃ f ∈ s.𝒜 (j • s.χ),
    Algebra.Smooth k (Localization.Away h) ∧ t = (h * f) ^ r}
  have hpow : ∀ h f : s.A, (h * f) ^ r = h * (f * (h * f) ^ (r - 1)) := by
    intro h f
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
  have hT : ∀ t ∈ T, ∃ m : s.ι, t ∈ s.𝒜 (r • m) ∧ t ≠ 0 ∧
      Algebra.Smooth k (Localization.Away t) ∧ t ∈ rayIrrelevant s.𝒜 s.χ := by
    rintro t ⟨ht0, m, h, hh, j, hj, f, hf, hsm, rfl⟩
    refine ⟨m + j • s.χ, SetLike.pow_mem_graded r (SetLike.mul_mem_graded hh hf), ht0, ?_, ?_⟩
    · rw [hpow]
      exact smooth_away_mul h _ hsm
    · rw [hpow, mul_left_comm]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, hf⟩)
  have hhom : (Ideal.span T).IsHomogeneous s.𝒜 :=
    Ideal.homogeneous_span s.𝒜 T fun t ht => ⟨_, (hT t ht).choose_spec.1⟩
  have hle : Ideal.span T ≤ rayIrrelevant s.𝒜 s.χ :=
    Ideal.span_le.mpr fun t ht => (hT t ht).choose_spec.2.2.2
  have hge : rayIrrelevant s.𝒜 s.χ ≤ (Ideal.span T).radical := by
    refine le_radical_of_homogeneous_primes s.𝒜 hhom fun P hP hPh hTP => ?_
    by_contra hnot
    have hPG : P ∈ s.G := by
      rw [routeCStageGoodEq.{u} k R Ρ s hv]
      exact ⟨hP, hPh, hnot⟩
    obtain ⟨m, h, hh, hhP, hsm⟩ := hinv.smooth P hPG
    rw [rayIrrelevant, Ideal.span_le, Set.not_subset] at hnot
    obtain ⟨f, ⟨j, hj, hf⟩, hfP⟩ := hnot
    have htP : (h * f) ^ r ∉ P := fun hmem =>
      (hP.mem_or_mem (hP.mem_of_pow_mem r hmem)).elim hhP hfP
    have ht0 : (h * f) ^ r ≠ 0 := fun h0 => htP (h0 ▸ P.zero_mem)
    exact htP (hTP (Ideal.subset_span ⟨ht0, m, h, hh, j, hj, f, hf, hsm, rfl⟩))
  have hrad : (Ideal.span T).radical = (rayIrrelevant s.𝒜 s.χ).radical :=
    le_antisymm (Ideal.radical_mono hle) (Ideal.radical_le_radical_iff.mpr hge)
  have hfg : (Ideal.span T).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp hfg
  let e := s'.equivFin
  have hmem : ∀ α : Fin s'.card, ((e.symm α : s') : s.A) ∈ T := fun α => hs' (e.symm α).2
  choose mh hmh using fun α => hT _ (hmem α)
  refine ⟨s'.card, fun α => ((e.symm α : s') : s.A), mh, fun α => (hmh α).1,
    fun α => (hmh α).2.1, fun α => (hmh α).2.2.1, ?_⟩
  have hrange : Set.range (fun α : Fin s'.card => ((e.symm α : s') : s.A)) = (s' : Set s.A) := by
    ext y
    constructor
    · rintro ⟨α, rfl⟩
      exact (e.symm α).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
  rw [hrange, ← hrad]
  exact congrArg Ideal.radical heq.symm

end QHKernels.RationalO

end
