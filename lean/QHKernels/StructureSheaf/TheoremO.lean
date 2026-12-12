module

/-
StructureSheaf/TheoremO.lean — assembly of Theorem O ((S-O) of
docs/notes-ja/rationality-route-c-2026-12-10.md §4), conditional on the invariance of the
multidegree-`0` Čech complex along the loop (`Spec.RouteCReachCechIff`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `start_rayCechExactAt_iff`, `start_isRayGenerators` — the start side: for the stage `R[s]`
  the multidegree-`0` complex on the constants `f j` is exact at `p` iff all the degree-`n`
  complexes of `R` on the `f j` are (`reesStartCechDegreeZeroFinite`), and the constants are ray
  generators.
* `exists_homogeneous_generators_irrelevant` — a Noetherian ℕ-graded ring has a finite family of
  homogeneous elements of positive degrees generating the irrelevant ideal.
* `projCoh_iff_rayCech` — the final side: for a ray subring `(S, ℬ, φ)` of a valid stage `t`
  there is a finite family of ray generators `F` of `t` with
  `H^{i+1}(Proj ℬ, O) = 0 ⇔ RayCechExactAt t.𝒜 t.χ F m (i + 2)` for all `i`.
* `routeCTheoremO_assuming_reach` — the combination.
-/
public import QHKernels.Spec.RationalO
public import QHKernels.StructureSheaf.Start
public import QHKernels.Foundations.ProjCoh.Main
public import QHKernels.Foundations.ProjCoh.AlgSide
public import QHKernels.Resolution.Ray
public import QHKernels.Resolution.ModelMain

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec AlgebraicGeometry Polynomial

universe u

section Start

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]
  (ℬ' : ℤ → Submodule k (Polynomial R))
  (hℬ : ∀ m : ℤ, (ℬ' m : Set (Polynomial R)) = reesPiece 𝒜 m)
  {J : Type} (f : J → R) (deg : J → ℕ) (hf : ∀ j, f j ∈ 𝒜 (deg j))

include hℬ hf in
/-- Start side, exactness: the multidegree-`0` complex of the start stage on the constants
`f j` is exact at `p` iff every degree-`n` complex of `R` on the `f j` is exact at `p`. -/
theorem start_rayCechExactAt_iff [LinearOrder J] [Finite J] (p : ℕ) :
    RayCechExactAt ℬ' (1 : ℤ) (fun j => C (f j)) deg p ↔
      ∀ n : ℕ, LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ)) p := by
  have key : (fun n : ℤ => (ℬ' (n • (1 : ℤ))).toAddSubgroup) =
      fun n : ℤ => AddSubgroup.closure (reesPiece 𝒜 n) := by
    funext n
    rw [smul_eq_mul, mul_one, ← hℬ]
    exact (AddSubgroup.closure_eq (ℬ' n).toAddSubgroup).symm
  unfold RayCechExactAt
  rw [key]
  exact reesStartCechDegreeZeroFinite R (Submodule k R) 𝒜 J f deg hf p

include hℬ hf in
/-- Start side, generators: the constants `f j` are ray generators of the start stage when the
`f j` have positive degrees and generate `R_+` up to radical. -/
theorem start_isRayGenerators (hpos : ∀ j, 0 < deg j)
    (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical) :
    IsRayGenerators ℬ' (1 : ℤ) (fun j => C (f j)) deg := by
  have hC : ∀ j, C (f j) ∈ ℬ' (deg j • (1 : ℤ)) := by
    intro j
    change C (f j) ∈ (ℬ' (deg j • (1 : ℤ)) : Set (Polynomial R))
    rw [hℬ]
    intro a
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using hf j
      · simp [coeff_C, ha.ne']
    · simp only [nsmul_eq_mul, mul_one] at h; omega
  refine ⟨hC, le_antisymm (Ideal.radical_mono ?_) ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨deg j, hpos j, hC j⟩
  · rw [Ideal.radical_le_radical_iff, rayIrrelevant, Ideal.span_le]
    rintro q ⟨j, hj, hq⟩
    have hq' : q ∈ reesPiece 𝒜 (j • (1 : ℤ)) := by rw [← hℬ]; exact hq
    change q ∈ (Ideal.span (Set.range fun j => C (f j))).radical
    rw [q.as_sum_range_C_mul_X_pow]
    refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ ?_
    have h0 : (0 : ℤ) ≤ j • (1 : ℤ) + a := by simp only [nsmul_eq_mul, mul_one]; omega
    have hca := (hq' a).1 h0
    have hd : 0 < (j • (1 : ℤ) + a).toNat := by simp only [nsmul_eq_mul, mul_one]; omega
    obtain ⟨N, hN⟩ := hirr (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hca)
    refine ⟨N, ?_⟩
    rw [← C_pow]
    have := Ideal.mem_map_of_mem (C : R →+* Polynomial R) hN
    rwa [Ideal.map_span, ← Set.range_comp] at this

end Start

section Final

/-- A Noetherian ℕ-graded ring has a finite family of homogeneous elements of positive degrees
generating the irrelevant ideal. -/
theorem exists_homogeneous_generators_irrelevant {S : Type*} [CommRing S] [IsNoetherianRing S]
    {τ : Type*} [SetLike τ S] [AddSubgroupClass τ S] (ℬ : ℕ → τ) [GradedRing ℬ] :
    ∃ (n : ℕ) (G : Fin n → S) (m : Fin n → ℕ), (∀ j, 0 < m j) ∧ (∀ j, G j ∈ ℬ (m j)) ∧
      Ideal.span (Set.range G) = (HomogeneousIdeal.irrelevant ℬ).toIdeal := by
  have hfg : (Ideal.span (⋃ i > 0, (ℬ i : Set S))).FG := IsNoetherian.noetherian _
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hmem : ∀ x : T, ∃ i : ℕ, 0 < i ∧ (x : S) ∈ ℬ i := by
    intro x
    have := hT x.2
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at this
    exact this
  choose m hm hG using hmem
  refine ⟨T.card, fun j => (T.equivFin.symm j : S), fun j => m (T.equivFin.symm j),
    fun j => hm _, fun j => hG _, ?_⟩
  have hr : Set.range (fun j => (T.equivFin.symm j : S)) = (T : Set S) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (T.equivFin.symm j).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩
  rw [hr, HomogeneousIdeal.irrelevant_eq_span]
  exact hspan.symm

/-- Final side: for a ray subring `(S, ℬ, φ)` of a valid stage `t` there is a finite family of
ray generators of `t` on which the multidegree-`0` Čech complex computes the vanishing of
`H^{i+1}(Proj ℬ, O)`. -/
theorem projCoh_iff_rayCech (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (Ρ : Set R) (t : RouteCStage k R) (ht : t.Valid Ρ)
    (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] t.A) (hφ : IsRaySubring t.𝒜 t.χ ℬ (φ : S →+* t.A)) :
    ∃ (n : ℕ) (F : Fin n → t.A) (m : Fin n → ℕ), IsRayGenerators t.𝒜 t.χ F m ∧
      ∀ i : ℕ, CohomologyVanishesOn (structureModule (Proj ℬ)) (i + 1) ⊤ ↔
        RayCechExactAt t.𝒜 t.χ F m (i + 2) := by
  have hft : Algebra.FiniteType k S :=
    RouteC.raySubringFiniteTypeOver k t.A t.ι t.𝒜 t.χ S ℬ φ ht.1.finiteType hφ
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨n, G, m, hm, hG, hspan⟩ := exists_homogeneous_generators_irrelevant ℬ
  have hF : ∀ j, φ (G j) ∈ t.𝒜 (m j • t.χ) := fun j => (hφ.2 (m j) _).mp ⟨G j, hG j, rfl⟩
  refine ⟨n, fun j => φ (G j), m, ⟨hF, congrArg Ideal.radical (le_antisymm ?_ ?_)⟩, fun i => ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨m j, hm j, hF j⟩
  · rw [rayIrrelevant, Ideal.span_le]
    rintro a ⟨j, hj, ha⟩
    obtain ⟨b, hb, rfl⟩ := (hφ.2 j a).mpr ha
    have hb' : b ∈ Ideal.span (Set.range G) := by
      rw [hspan]; exact HomogeneousIdeal.mem_irrelevant_of_mem ℬ hj hb
    have := Ideal.mem_map_of_mem (φ : S →+* t.A) hb'
    rwa [Ideal.map_span, ← Set.range_comp] at this
  · have hirr : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ (Ideal.span (Set.range G)).radical :=
      hspan ▸ Ideal.le_radical
    rw [ProjCoh.projCohVanishingIffAway S (Submodule k S) ℬ (Fin n) G m hG hm hirr i,
      ProjCoh.awayCechIffLocCech S (Submodule k S) ℬ (Fin n) G m hG (i + 2),
      ProjCoh.rayCechIffMultigraded k t.A t.ι t.𝒜 t.χ S ℬ φ hφ (Fin n) G m hG (i + 2)]
    exact Iff.rfl

end Final

/-- Theorem O (`Spec.RouteCTheoremO`), assuming the invariance of the multidegree-`0` Čech
complex along the loop. -/
theorem routeCTheoremO_assuming_reach (hreach : Spec.RouteCReachCechIff.{u}) :
    Spec.RouteCTheoremO.{u} := by
  intro k _ R _ _ 𝒜 _ s t hstart hvalid hst hne S _ _ ℬ _ φ hφ J _ _ f deg hf hpos hirr i
  obtain ⟨ℬ', _, n₀, g, dg, θ, hℬ, -, -, -, rfl⟩ := hstart
  have hΡ : ∃ ρ ∈ {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n}, ρ ≠ 0 := by
    obtain ⟨d, hd, a, ha, ha0⟩ := hne
    exact ⟨a, ⟨ha0, d, hd, ha⟩, ha0⟩
  have ht := RouteC.routeCReachValid k R _ _ t hvalid hst
  obtain ⟨n, F, m, hFgen, hF⟩ := projCoh_iff_rayCech k R _ t ht S ℬ φ hφ
  rw [hF i, ← start_rayCechExactAt_iff 𝒜 ℬ' hℬ f deg hf (i + 2)]
  exact (hreach k R _ _ t hvalid hΡ hst J (fun j => C (f j)) deg (Fin n) F m
    (start_isRayGenerators 𝒜 ℬ' hℬ f deg hf hpos hirr) hFgen (i + 2)).symm

end QHKernels.RationalO
