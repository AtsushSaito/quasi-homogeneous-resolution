module

/-
TopForms/StepFine/AsmCore.lean — the core of Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md in the form of `step_core` of
StructureSheaf/StepCore.lean, CONDITIONAL on the two statements `StepKOver`, `StepHIff` of
TopForms/StepFine/CoreDefs.lean (hypotheses `hK`, `hH`; nothing is assumed otherwise).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `gRadical_of_radical_eq`: `Spec.LocCechPieceGRadicalIff` for `⋀^d Ω_{A/k}` of a graded algebra
  and two finite families of homogeneous elements generating ideals with the same radical.
* `step_core_omega`: the multidegree-`0` complex of `⋀^{dd+1} Ω_{B/k}` on the products
  `hB α * y β` and that of `⋀^{dd} Ω_{A/k}` on the `h α` are exact at the same positions `p ≥ 2`.
-/
public import QHKernels.TopForms.StepFine.CoreDefs
public import QHKernels.TopForms.StepFine.GChain
public import QHKernels.TopForms.StepFine.GRadical
public import QHKernels.TopForms.Chain.TopPiece
public import QHKernels.StructureSheaf.DegZero

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u

/-- Two finite families of homogeneous elements of a graded algebra generating ideals with the
same radical: the complexes of `⋀^d Ω_{A/k}` on the two families are exact at the same positions,
in every degree. -/
theorem gRadical_of_radical_eq {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
    {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (d : ℕ) {J J' : Type} [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J']
    (F : J → A) (e : J → ι) (F' : J' → A) (e' : J' → ι)
    (hF : ∀ j, F j ∈ 𝒜 (e j)) (hF' : ∀ j, F' j ∈ 𝒜 (e' j))
    (hrad : (Ideal.span (Set.range F)).radical = (Ideal.span (Set.range F')).radical)
    (n : ι) (p : ℕ) :
    LocCechExactAt F (⋀[A]^d Ω[A⁄k])
        (locCechPieceG F (⋀[A]^d Ω[A⁄k]) (kaehlerTopPiece k 𝒜 d) e n) p ↔
      LocCechExactAt F' (⋀[A]^d Ω[A⁄k])
        (locCechPieceG F' (⋀[A]^d Ω[A⁄k]) (kaehlerTopPiece k 𝒜 d) e' n) p := by
  classical
  have key : ∀ {K K' : Type} [Fintype K] (G : K → A) (ε : K → ι) (G' : K' → A) (ε' : K' → ι),
      (∀ j, G j ∈ 𝒜 (ε j)) → (∀ j, G' j ∈ 𝒜 (ε' j)) →
      (Ideal.span (Set.range G)).radical = (Ideal.span (Set.range G')).radical →
      ∀ j', ∃ (N : ℕ) (t : K → A), (∀ i, t i ∈ (𝒜 (N • ε' j' - ε i)).toAddSubgroup) ∧
        G' j' ^ N = ∑ i, t i * G i := by
    intro K K' _ G ε G' ε' hG hG' hr j'
    have hmem : G' j' ∈ (Ideal.span (Set.range G)).radical :=
      hr ▸ Ideal.le_radical (Ideal.subset_span ⟨j', rfl⟩)
    obtain ⟨N, hN⟩ := hmem
    obtain ⟨t, ht, hsum⟩ := RationalO.exists_homogeneous_coeff (ℬ := 𝒜) (b := G) (δ := ε) hG
      (U := Finset.univ) (SetLike.pow_mem_graded N (hG' j'))
      (by rwa [Finset.coe_univ, Set.image_univ])
    exact ⟨N, t, ht, hsum⟩
  exact locCechPieceGRadicalIff A (⋀[A]^d Ω[A⁄k]) ι (fun μ => (𝒜 μ).toAddSubgroup)
    (kaehlerTopPiece k 𝒜 d) (SetLike.GradedOne.one_mem (A := 𝒜))
    (fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb)
    (fun p' n' a y ha hy =>
      RationalOmega2.kaehlerTopPieceSmul k A ι (Submodule k A) 𝒜 d p' n' a ha y hy)
    J F e J' F' e' hF hF' (key F e F' e' hF hF' hrad) (key F' e' F e hF' hF hrad.symm) n p

/-- The core of Proposition 5.5, from `StepKOver` and `StepHIff`. -/
theorem step_core_omega (hK : StepKOver.{u}) (hH : StepHIff.{u})
    {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {ι : Type} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)
    {B : Type u} [CommRing B] [Algebra k B] (ℬ : stepLattice ω → Submodule k B)
    [GradedAlgebra ℬ] (φ : B →ₐ[k] A[T;T⁻¹]) (hstep : IsStep 𝒜 ω ℬ φ) (hr : 2 ≤ r)
    {a c : ℕ} (h : Fin a → A) (mh : Fin a → ι) (hh : ∀ α, h α ∈ 𝒜 (mh α))
    (hω : ∀ α, ω (mh α) = 0) (h0 : ∀ α, h α ≠ 0)
    (hsm : ∀ α, Algebra.Smooth k (Localization.Away (h α)))
    (x : Fin c → A) (d : Fin c → ι) (hx : ∀ β, x β ∈ 𝒜 (d β)) (hd : ∀ β, ω (d β) ≠ 0)
    (hx0 : ∀ β, x β ≠ 0)
    (hgen : ∀ (m : ι) (z : A), z ∈ 𝒜 m → ω m ≠ 0 → z ∈ Ideal.span (Set.range x)) (hc : 0 < c)
    (hB : Fin a → B) (δH : Fin a → stepLattice ω) (hBmem : ∀ α, hB α ∈ ℬ (δH α))
    (hδH : ∀ α, (δH α).1 = (mh α, 0)) (hBφ : ∀ α, φ (hB α) = C (h α))
    (y : Fin c → B) (dy : Fin c → stepLattice ω) (hymem : ∀ β, y β ∈ ℬ (dy β))
    (hdy : ∀ β, (dy β).1 = (d β, stepWeight ω (d β)))
    (hyφ : ∀ β, φ (y β) = C (x β) * T (stepWeight ω (d β)))
    (dd : ℕ) (htor : ∀ α, ∀ η : ⋀[A]^(dd + 1) Ω[A⁄k], ∃ N : ℕ, h α ^ N • η = 0)
    (p : ℕ) (hp : 2 ≤ p) :
    LocCechExactAt (fun q : Fin (a * c) =>
          hB (finProdFinEquiv.symm q).1 * y (finProdFinEquiv.symm q).2)
        (⋀[B]^(dd + 1) Ω[B⁄k])
        (locCechPieceG (fun q : Fin (a * c) =>
            hB (finProdFinEquiv.symm q).1 * y (finProdFinEquiv.symm q).2)
          (⋀[B]^(dd + 1) Ω[B⁄k]) (fun p : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) p)
          (fun q => δH (finProdFinEquiv.symm q).1 + dy (finProdFinEquiv.symm q).2) 0) p ↔
      LocCechExactAt h (⋀[A]^dd Ω[A⁄k])
        (locCechPieceG h (⋀[A]^dd Ω[A⁄k]) (kaehlerTopPiece k 𝒜 dd) mh 0) p := by
  classical
  let gH : Fin a → Fin a ⊕ₗ (Fin c ⊕ₗ Fin (a * c)) := fun α => toLex (Sum.inl α)
  let gY : Fin c → Fin a ⊕ₗ (Fin c ⊕ₗ Fin (a * c)) := fun β =>
    toLex (Sum.inr (toLex (Sum.inl β)))
  let gG : Fin (a * c) → Fin a ⊕ₗ (Fin c ⊕ₗ Fin (a * c)) := fun q =>
    toLex (Sum.inr (toLex (Sum.inr q)))
  have hgH : StrictMono gH := Sum.Lex.inl_strictMono
  have hgY : StrictMono gY := Sum.Lex.inr_strictMono.comp Sum.Lex.inl_strictMono
  have hgG : StrictMono gG := Sum.Lex.inr_strictMono.comp Sum.Lex.inr_strictMono
  let b : Fin a ⊕ₗ (Fin c ⊕ₗ Fin (a * c)) → B := fun t =>
    Sum.elim hB (fun t' => Sum.elim y
      (fun q => hB (finProdFinEquiv.symm q).1 * y (finProdFinEquiv.symm q).2) (ofLex t'))
      (ofLex t)
  let δ : Fin a ⊕ₗ (Fin c ⊕ₗ Fin (a * c)) → stepLattice ω := fun t =>
    Sum.elim δH (fun t' => Sum.elim dy
      (fun q => δH (finProdFinEquiv.symm q).1 + dy (finProdFinEquiv.symm q).2) (ofLex t'))
      (ofLex t)
  have hb : ∀ t, b t ∈ ℬ (δ t) := by
    rintro (α | β | q)
    · exact hBmem α
    · exact hymem β
    · exact SetLike.mul_mem_graded (hBmem _) (hymem _)
  have hC : GCompat (fun μ : stepLattice ω => (ℬ μ).toAddSubgroup)
      (fun μ : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) μ) b δ :=
    ⟨SetLike.GradedOne.one_mem (A := ℬ),
      fun _ _ _ _ ha hb' => SetLike.mul_mem_graded (A := ℬ) ha hb',
      fun p' n' z η hz hη => RationalOmega2.kaehlerTopPieceSmul k B (stepLattice ω)
        (Submodule k B) ℬ (dd + 1) p' n' z hz η hη, hb⟩
  have key := gChain_exact_iff (M := ⋀[B]^(dd + 1) Ω[B⁄k]) hC
    (Finset.univ.image gH) (Finset.univ.image gY) (Finset.univ.image gG) 0
    (by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨β, -, e⟩ := Finset.mem_image.mp h2
      exact Sum.inr_ne_inl (toLex.injective e))
    (by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨β, -, e⟩ := Finset.mem_image.mp h2
      exact Sum.inr_ne_inl (toLex.injective e))
    (by
      intro t h1 t' h2
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp h2
      refine ⟨gG (finProdFinEquiv (α, β)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
      · change hB (finProdFinEquiv.symm (finProdFinEquiv (α, β))).1 *
          y (finProdFinEquiv.symm (finProdFinEquiv (α, β))).2 = hB α * y β
        rw [Equiv.symm_apply_apply]
      · change δH (finProdFinEquiv.symm (finProdFinEquiv (α, β))).1 +
          dy (finProdFinEquiv.symm (finProdFinEquiv (α, β))).2 = δH α + dy β
        rw [Equiv.symm_apply_apply])
    (by
      intro t h1
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨gH (finProdFinEquiv.symm q).1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        gY (finProdFinEquiv.symm q).2, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl, rfl⟩)
    (by
      intro σ hσ hne q
      have hσ' : σ = (Finset.univ.filter fun α => gH α ∈ σ).image gH := by
        ext t
        constructor
        · intro ht
          obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp (hσ ht)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        · intro ht
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ht
          exact (Finset.mem_filter.mp hα).2
      have hne' : (Finset.univ.filter fun α => gH α ∈ σ).Nonempty := by
        obtain ⟨t, ht⟩ := hne
        obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp (hσ ht)
        exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      generalize (Finset.univ.filter fun α => gH α ∈ σ) = σ₀ at hσ' hne'
      subst hσ'
      exact hK k A ι 𝒜 r ω B ℬ φ hstep hr a c h mh hh hω h0 hsm x d hx hd hx0 hgen hc
        hB δH hBmem hδH hBφ y dy hymem hdy hyφ dd htor _ b δ gH gY hgH hgY
        (fun α β => Sum.Lex.inl_lt_inr _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) σ₀ hne' q) p
  have eG := gLocCechExactAt_iff_locExactOn (X := b) (M := ⋀[B]^(dd + 1) Ω[B⁄k]) hgG
    (fun μ : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) μ) δ 0 p
  have eH := gLocCechExactAt_iff_locExactOn (X := b) (M := ⋀[B]^(dd + 1) Ω[B⁄k]) hgH
    (fun μ : stepLattice ω => kaehlerTopPiece k ℬ (dd + 1) μ) δ 0 p
  have hHc := hH k A ι 𝒜 r ω B ℬ φ hstep hr ⟨d ⟨0, hc⟩, x ⟨0, hc⟩, hx _, hd _, hx0 _⟩
    a h mh hh hω h0 hsm hB δH hBmem hδH hBφ dd htor p hp
  exact eG.trans (key.trans (eH.symm.trans hHc))

end QHKernels.RationalOmega5

end
