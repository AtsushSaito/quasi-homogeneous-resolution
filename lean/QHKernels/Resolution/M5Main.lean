module

/-
Resolution/M5Main.lean — proofs for task T057 (milestones M5 and M6 of lean/PLAN-scheme-M.md), part 7:
the loop `Spec.RouteCLoop` and the two final statements `Spec.StatementMScheme`,
`Spec.StatementMSchemeIsoOffVertex`.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `exists_max_index`: on the good set of a datum the index takes a largest value (the lattices
  are determined by subsets of the finite family of generators).
* `routeCLoop_aux`: well-founded induction on `(r_max, |𝒩|)` (lexicographic), using
  `routeCStepInv`; when the action is free on the good set, `routeCEnd`.
* `isIso_morphismRestrict_iSup`: being an isomorphism over each `U i` gives an isomorphism over
  their union.
* `puncturedSpec_eq_iSup`: the punctured cone is the union of the `D(ρ)`, `ρ` non-zero
  homogeneous of positive degree.
* the final statements: `routeCStart` + `routeCLoop` when `R ≠ k`; `X' = Spec R` when `R = k`.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.M5Start
public import QHKernels.Resolution.M5Step
public import QHKernels.Resolution.M5End

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory DirectSum QHKernels.Spec

universe u

section Loop

/-- On the good set the index takes a largest value, and it is `> 1` if the action is not free
there. -/
theorem exists_max_index {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {Ρ : Set R} {A : Type u} [CommRing A] [Algebra k A] {ι : Type} [AddCommGroup ι]
    [DecidableEq ι] {𝒜 : ι → Submodule k A} [GradedAlgebra 𝒜] {J : Type} {x : J → A} {d : J → ι}
    {G : Set (Ideal A)} {Λ : Set (ι →+ ℤ)} {χ : ι} {θ : R →ₐ[k] A}
    (hinv : RouteCInv Ρ 𝒜 x d G Λ χ θ) (hne : ¬ ∀ P ∈ G, stabLattice 𝒜 P = ⊤) :
    ∃ n : ℕ, 1 < n ∧ (∀ P ∈ G, (stabLattice 𝒜 P).index ≤ n) ∧
      ∃ P₀ ∈ G, (stabLattice 𝒜 P₀).index = n := by
  have hfinJ : Finite J := hinv.finite_gen
  push Not at hne
  obtain ⟨P₁, hP₁, hP₁top⟩ := hne
  let I : Set ℕ := (fun P => (stabLattice 𝒜 P).index) '' G
  have hIfin : I.Finite := by
    refine Set.Finite.subset
      ((Set.finite_univ (α := Set J)).image fun s => (AddSubgroup.closure (d '' s)).index) ?_
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨{i | x i ∉ P}, Set.mem_univ _, ?_⟩
    change (AddSubgroup.closure (d '' {i | x i ∉ P})).index = (stabLattice 𝒜 P).index
    rw [stabLattice_eq_closure 𝒜 hinv.gen_mem hinv.gen_top (hinv.good_prime P hP).1]
  obtain ⟨n, ⟨P₀, hP₀, rfl⟩, hmax⟩ := Set.exists_max_image I id hIfin ⟨_, P₁, hP₁, rfl⟩
  refine ⟨_, ?_, fun P hP => hmax _ ⟨P, hP, rfl⟩, P₀, hP₀, rfl⟩
  have h1 : (stabLattice 𝒜 P₁).index ≠ 1 := fun h => hP₁top (AddSubgroup.index_eq_one.mp h)
  have h0 := hinv.index_ne_zero P₁ hP₁
  have h2 : (stabLattice 𝒜 P₁).index ≤ (stabLattice 𝒜 P₀).index := hmax _ ⟨P₁, hP₁, rfl⟩
  change 1 < (stabLattice 𝒜 P₀).index
  omega

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R] (Ρ : Set R)

/-- The loop, as an induction on the measure. -/
theorem routeCLoop_aux (hΡne : Ρ.Nonempty) (hΡ0 : ∀ ρ ∈ Ρ, ρ ≠ 0) (p : ℕ × ℕ) :
    ∀ (A : Type u) [CommRing A] [Algebra k A] (ι : Type) [AddCommGroup ι] [DecidableEq ι]
      (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (J : Type) (x : J → A) (d : J → ι)
      (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A),
      RouteCInv Ρ 𝒜 x d G Λ χ θ → (∀ P ∈ G, (stabLattice 𝒜 P).index ≤ p.1) →
      (∃ P₀ ∈ G, (stabLattice 𝒜 P₀).index = p.1) → 1 < p.1 →
      (stepExtremal 𝒜 G p.1).ncard = p.2 → RouteCModel k R Ρ := by
  have wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  induction p using wf.induction with
  | _ p ih =>
    intro A _ _ ι _ _ 𝒜 _ J x d G Λ χ θ hinv hle ⟨P₀, hP₀, hn⟩ hn1 hcard
    obtain ⟨B, _, _, ι', _, _, ℬ, _, J', x', d', G', Λ', χ', θ', hinv', -, hlex⟩ :=
      routeCStepInv k R Ρ A ι 𝒜 J x d G Λ χ θ hinv p.1 P₀ hP₀ hle hn hn1
    by_cases hfree : ∀ P ∈ G', stabLattice ℬ P = ⊤
    · exact routeCEnd k R Ρ B ι' ℬ J' x' d' G' Λ' χ' θ' hinv' hfree hΡne hΡ0
    · obtain ⟨n', hn'1, hle', P₀', hP₀', hn'⟩ := exists_max_index hinv' hfree
      have hlt := hlex n' ⟨P₀', hP₀', hn'⟩
      rw [hcard] at hlt
      exact ih (n', (stepExtremal ℬ G' n').ncard) hlt B ι' ℬ J' x' d' G' Λ' χ' θ' hinv' hle'
        ⟨P₀', hP₀', hn'⟩ hn'1 rfl

end Loop

/-- Target for `Spec.RouteCLoop`. -/
theorem routeCLoop : Spec.RouteCLoop.{u} := by
  intro k _ R _ _ _ Ρ A _ _ ι _ _ 𝒜 _ J x d G Λ χ θ hinv hΡne hΡ0
  by_cases hfree : ∀ P ∈ G, stabLattice 𝒜 P = ⊤
  · exact routeCEnd k R Ρ A ι 𝒜 J x d G Λ χ θ hinv hfree hΡne hΡ0
  · obtain ⟨n, hn1, hle, P₀, hP₀, hn⟩ := exists_max_index hinv hfree
    exact routeCLoop_aux k R Ρ hΡne hΡ0 (n, (stepExtremal 𝒜 G n).ncard) A ι 𝒜 J x d G Λ χ θ
      hinv hle ⟨P₀, hP₀, hn⟩ hn1 rfl

section Glue

/-- A morphism that is an isomorphism over each `U i` is an isomorphism over their union. -/
theorem isIso_morphismRestrict_iSup {X Y : Scheme.{u}} (f : X ⟶ Y) {κ : Type*}
    (U : κ → Y.Opens) (H : ∀ i, IsIso (f ∣_ U i)) : IsIso (f ∣_ ⨆ i, U i) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun i => (⨆ i, U i).ι ⁻¹ᵁ U i) ?_ fun i => ?_
  · rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · have heq : (⨆ i, U i).ι ''ᵁ ((⨆ i, U i).ι ⁻¹ᵁ U i) = U i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr (le_iSup U i)
    refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f (⨆ i, U i) ((⨆ i, U i).ι ⁻¹ᵁ U i) ≪≫
        morphismRestrictEq f heq)).mpr ?_
    exact (MorphismProperty.isomorphisms.iff _).mpr (H i)

end Glue

section Punctured

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- The punctured cone is the union of the `D(ρ)`, `ρ ≠ 0` homogeneous of positive degree. -/
theorem puncturedSpec_eq_iSup :
    Spec.puncturedSpec 𝒜 = ⨆ ρ : {ρ : R // ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n},
      (PrimeSpectrum.basicOpen (ρ : R) : (Spec (CommRingCat.of R)).Opens) := by
  classical
  apply le_antisymm
  · intro p hp
    have hp' : ¬ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal : Set R) ⊆ p.asIdeal := hp
    rw [Set.not_subset] at hp'
    obtain ⟨f, hf, hfp⟩ := hp'
    have hex : ∃ c ∈ (decompose 𝒜 f).support, (decompose 𝒜 f c : R) ∉ p.asIdeal := by
      by_contra hall
      push Not at hall
      apply hfp
      rw [← sum_support_decompose 𝒜 f]
      exact Ideal.sum_mem _ hall
    obtain ⟨c, -, hc⟩ := hex
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h0 : (decompose 𝒜 f 0 : R) = 0 := hf
      exact hc (h0 ▸ zero_mem _)
    refine TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨(decompose 𝒜 f c : R), fun h => hc (h ▸ zero_mem _), c, Nat.pos_of_ne_zero hc0,
        SetLike.coe_mem _⟩, hc⟩
  · refine iSup_le ?_
    rintro ⟨ρ, -, n, hn, hρ⟩
    intro p hp
    have hp' : ρ ∉ p.asIdeal := hp
    intro hsub
    exact hp' (hsub (mem_irrelevant_of_mem_pos 𝒜 hn hρ))

end Punctured

/-- Target for `Spec.StatementMSchemeIsoOffVertex`. -/
theorem statementMSchemeIsoOffVertex : Spec.StatementMSchemeIsoOffVertex.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0
  · obtain ⟨d₀, hd₀, f₀, hf₀, hf₀0⟩ := h
    obtain ⟨B, _, _, ι, _, _, ℬ, _, J, x, d, G, Λ, χ, θ, hinv⟩ := routeCStart k R 𝒜 hQ
    obtain ⟨X', π, hsm, hpr, hbir, hiso⟩ :=
      routeCLoop k R {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} B ι ℬ J x d G Λ χ θ hinv
        ⟨f₀, hf₀0, d₀, hd₀, hf₀⟩ (fun ρ hρ => hρ.1)
    refine ⟨X', π, hsm, hpr, hbir, ?_⟩
    have hglue := isIso_morphismRestrict_iSup π
      (fun ρ : {ρ : R // ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} =>
        (PrimeSpectrum.basicOpen (ρ : R) : (Spec (CommRingCat.of R)).Opens))
      (fun ρ => hiso ρ.1 ρ.2)
    exact (puncturedSpec_eq_iSup 𝒜) ▸ hglue
  · have h0 : ∀ d : ℕ, 0 < d → ∀ f ∈ 𝒜 d, f = 0 := fun d hd f hf => by
      by_contra hf0
      exact h ⟨d, hd, f, hf, hf0⟩
    obtain ⟨X', π, hsm, hpr, hbir⟩ := statementMSchemeFree_of_trivial 𝒜 hQ h0
    classical
    have hbij : Function.Bijective (algebraMap k R) := by
      refine ⟨(algebraMap k R).injective, fun r => ?_⟩
      have hr : r ∈ 𝒜 0 := by
        rw [← DirectSum.sum_support_decompose 𝒜 r]
        refine sum_mem fun c _ => ?_
        by_cases hc : c = 0
        · subst hc
          exact SetLike.coe_mem _
        · rw [h0 c (Nat.pos_of_ne_zero hc) _ (SetLike.coe_mem _)]
          exact zero_mem _
      exact hQ.2.1 r hr
    have hall : ∀ U : (Spec (CommRingCat.of R)).Opens,
        IsIso (𝟙 (Spec (CommRingCat.of R)) ∣_ U) := fun U => inferInstance
    refine ⟨Spec (CommRingCat.of R), 𝟙 _, ?_, inferInstance, Scheme.BirationalOver.refl _,
      hall _⟩
    rw [Category.id_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.Smooth.of_bijective hbij

/-- Target for `Spec.StatementMScheme`. -/
theorem statementMScheme : Spec.StatementMScheme.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  obtain ⟨X', π, hsm, hpr, hbir, -⟩ := statementMSchemeIsoOffVertex k R 𝒜 hQ
  exact ⟨X', π, hsm, hpr, hbir⟩

end QHKernels.RouteC

end
