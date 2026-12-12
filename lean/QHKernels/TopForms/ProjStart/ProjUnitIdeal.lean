module

/-
TopForms/ProjStart/ProjUnitIdeal.lean — hypothesis (U) of `Spec.FreeTopForm`
(Spec/RationalOmega3Proj.lean) from a free action: if every homogeneous prime of a graded
algebra `B` has the full stabiliser lattice, the products `∏_i a_i c_i` (`a_i ∈ B_{b i}`,
`c_i ∈ B_{-b i}`, `b` a ℤ-basis of the grading group) generate the unit ideal of `B_0`
(from `RouteC.freeLocalHomogeneousUnits`); the case of a localisation `A_f` of a graded algebra
that is free on `D(f)`; the case of a valid stage that is free on its good set and `f` on the
ray.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.Resolution.FreeSmooth
public import QHKernels.Resolution.M2Graded
public import QHKernels.Resolution.M5Lattice

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec QHKernels.RouteC

universe u v

/-- (U) from freeness: the products `∏_i a_i c_i` generate the unit ideal of `B_0`. -/
theorem unitIdeal_of_free (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (ℬ : ι → Submodule k B) [GradedAlgebra ℬ]
    (n : ℕ) (b : Module.Basis (Fin n) ℤ ι)
    (hfree : ∀ P : Ideal B, P.IsPrime → P.IsHomogeneous ℬ → stabLattice ℬ P = ⊤) :
    Ideal.span {p : SetLike.GradeZero.subalgebra ℬ | ∃ a c : Fin n → B,
      (∀ i, a i ∈ ℬ (b i)) ∧ (∀ i, c i ∈ ℬ (-(b i))) ∧ (p : B) = ∏ i, a i * c i} = ⊤ := by
  by_contra hne
  obtain ⟨𝔮, h𝔮max, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨h, hh𝔮, hu⟩ := freeLocalHomogeneousUnits k B ι ℬ (Fin n) b hfree 𝔮 h𝔮max.isPrime
  choose a ha c hc N hac using fun i : Fin n => hu (b i)
  refine hh𝔮 (h𝔮max.isPrime.mem_of_pow_mem (∑ i, N i) (hle (Ideal.subset_span
    ⟨a, c, ha, hc, ?_⟩)))
  change ((h : B)) ^ (∑ i, N i) = ∏ i, a i * c i
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => (hac i).symm

/-- Freeness passes to the localisation at a homogeneous element. -/
theorem away_free_of_free (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    {δ : ι} {f : A} (hf : f ∈ 𝒜 δ)
    (hfree : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → f ∉ P → stabLattice 𝒜 P = ⊤)
    (P : Ideal (Localization.Away f)) (hP : P.IsPrime) (hPh : P.IsHomogeneous (awayPiece 𝒜 hf)) :
    stabLattice (awayPiece 𝒜 hf) P = ⊤ := by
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

/-- (U) for the localisation `A_f` of a graded algebra that is free on `D(f)`. -/
theorem away_unitIdeal_of_free (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (n : ℕ) (b : Module.Basis (Fin n) ℤ ι) {δ : ι} {f : A} (hf : f ∈ 𝒜 δ)
    (hfree : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → f ∉ P → stabLattice 𝒜 P = ⊤) :
    Ideal.span {p : SetLike.GradeZero.subalgebra (awayPiece 𝒜 hf) |
      ∃ a c : Fin n → Localization.Away f,
        (∀ i, a i ∈ awayPiece 𝒜 hf (b i)) ∧ (∀ i, c i ∈ awayPiece 𝒜 hf (-(b i))) ∧
        (p : Localization.Away f) = ∏ i, a i * c i} = ⊤ :=
  unitIdeal_of_free k (Localization.Away f) ι (awayPiece 𝒜 hf) n b
    (away_free_of_free k A ι 𝒜 hf hfree)

/-- A valid stage that is free on its good set is free on `D(f)` for every `f` of positive
degree on the ray (Lemma 1, `semistableSubsetGood`). -/
theorem stage_free_away {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {Ρ : Set R} (t : RouteCStage k R) (ht : t.Valid Ρ) (hfree : t.Free) {j : ℕ} (hj : 0 < j)
    {f : t.A} (hf : f ∈ t.𝒜 (j • t.χ)) (P : Ideal t.A) (hP : P.IsPrime)
    (hPh : P.IsHomogeneous t.𝒜) (hfP : f ∉ P) : stabLattice t.𝒜 P = ⊤ :=
  hfree P (semistableSubsetGood k t.A t.ι t.𝒜 t.J t.x t.d ht.1.gen_mem ht.1.gen_top t.G t.Λ t.χ
    ht.1.cert_pos ht.1.cert P hP hPh j f hj hf hfP)

end QHKernels.RationalOmega3

end
