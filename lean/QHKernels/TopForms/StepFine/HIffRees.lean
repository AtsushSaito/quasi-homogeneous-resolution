module

/-
TopForms/StepFine/HIffRees.lean — auxiliary facts on the weighted Rees algebras
`weightedReesAdjoin (stepCoarse 𝒜 ω) s` for Proposition 5.5 of
docs/notes-ja/rationality-route-c-2026-12-10.md:
* `reesFinePiece_r_eq_zero`: the pieces of `A″` (`s = r`) of degree outside `stepLattice ω` are
  zero; `kaehlerTopPiece_lattice`: the pieces of the top differentials of `A″` for the family
  of pieces indexed by `stepLattice ω` are those of the family indexed by `ι × ℤ`;
* `laurentMap`, `reesMap`: the map of weighted Rees algebras induced by a graded algebra map;
* `awayMap`: `A[1/h] → A[1/h']` when `h` is invertible in `A[1/h']`, and its effect on
  `awayPiece`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.Away
public import QHKernels.TopForms.StepFine.FineRootMain

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

noncomputable section

section Lattice

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} [NeZero r] (ω : ι →+ ZMod r)

attribute [local instance] stepCoarseGradedAlgebra

/-- The pieces of `A″` of degree outside the lattice are zero. -/
theorem reesFinePiece_r_eq_zero {q : ι × ℤ} (hq : q ∉ stepLattice ω)
    {z : weightedReesAdjoin (stepCoarse 𝒜 ω) r} (hz : z ∈ reesFinePiece 𝒜 ω r q) : z = 0 := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω r).mp hz
  have h0 := biComp_eq_zero_of_mem_rees_r (stepCoarse 𝒜 ω) z.2 (ω q.1, q.2)
    (fun h => hq ((mem_stepLattice' ω).mpr h))
  rw [e, biComp_of (stepCoarse 𝒜 ω) (mem_stepCoarse_of_mem 𝒜 ω rfl ha)] at h0
  simp only [↓reduceIte] at h0
  exact Subtype.ext (by rw [e, h0]; rfl)

/-- The pieces of `A″` indexed by the lattice. -/
def latticePiece (p : stepLattice ω) : AddSubgroup (weightedReesAdjoin (stepCoarse 𝒜 ω) r) :=
  reesFinePiece 𝒜 ω r p.1

omit [NeZero r] in
theorem latticePiece_gradedMonoid : SetLike.GradedMonoid (latticePiece 𝒜 ω) where
  one_mem := one_mem_reesFinePiece 𝒜 ω r
  mul_mem := fun _ _ _ _ hz hw => mul_mem_reesFinePiece 𝒜 ω r hz hw

theorem kaehlerTopPiece_lattice (n : ℕ) (p : stepLattice ω) :
    kaehlerTopPiece k (latticePiece 𝒜 ω) n p =
      kaehlerTopPiece k (reesFinePiece 𝒜 ω r) n p.1 := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
    refine AddSubgroup.subset_closure ⟨q.1, a, fun j => (e j).1, b, ha, hb, ?_, rfl⟩
    rw [← hq, AddSubgroup.coe_add]
    congr 1
    exact (map_sum (stepLattice ω).subtype e Finset.univ).symm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
    by_cases hq' : q ∈ stepLattice ω
    · by_cases he : ∀ j, e j ∈ stepLattice ω
      · refine AddSubgroup.subset_closure ⟨⟨q, hq'⟩, a, fun j => ⟨e j, he j⟩, b, ha, hb,
          Subtype.ext ?_, rfl⟩
        rw [AddSubgroup.coe_add, ← hq]
        congr 1
        exact map_sum (stepLattice ω).subtype (fun j => (⟨e j, he j⟩ : stepLattice ω))
          Finset.univ
      · push Not at he
        obtain ⟨j, hj⟩ := he
        have hbj := reesFinePiece_r_eq_zero 𝒜 ω hj (hb j)
        rw [(exteriorPower.ιMulti _ n).map_coord_zero j (by rw [hbj, map_zero]), smul_zero]
        exact zero_mem _
    · rw [reesFinePiece_r_eq_zero 𝒜 ω hq' ha, zero_smul]
      exact zero_mem _

end Lattice

section Map

variable {k : Type*} [CommRing k] {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂] [Algebra k A₁]
  [Algebra k A₂] (f : A₁ →ₐ[k] A₂)

/-- The coefficientwise map `A₁[T;T⁻¹] → A₂[T;T⁻¹]`. -/
def laurentMap : A₁[T;T⁻¹] →ₐ[k] A₂[T;T⁻¹] := AddMonoidAlgebra.mapAlgHom ℤ f

theorem laurentMap_C_mul_T (a : A₁) (n : ℤ) :
    laurentMap f (C a * T n) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, laurentMap, AddMonoidAlgebra.mapAlgHom_single]

theorem laurentMap_T (n : ℤ) : laurentMap f (T n : A₁[T;T⁻¹]) = T n := by
  simpa using laurentMap_C_mul_T f 1 n

theorem laurentMap_C (a : A₁) : laurentMap f (C a) = C (f a) := by
  simpa using laurentMap_C_mul_T f a 0

variable {r : ℕ} (𝒞₁ : ZMod r → Submodule k A₁) (𝒞₂ : ZMod r → Submodule k A₂)
  (hf : ∀ c, ∀ a ∈ 𝒞₁ c, f a ∈ 𝒞₂ c) (s : ℕ)

include hf in
theorem laurentMap_mem {x : A₁[T;T⁻¹]} (hx : x ∈ weightedReesAdjoin 𝒞₁ s) :
    laurentMap f x ∈ weightedReesAdjoin 𝒞₂ s := by
  have : weightedReesAdjoin 𝒞₁ s ≤ (weightedReesAdjoin 𝒞₂ s).comap (laurentMap f) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨c, a, ha, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentMap_T]
      exact T_mem_rees _ s
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, laurentMap_C_mul_T]
      exact C_mul_T_mem_rees _ s (hf c a ha)
  exact this hx

/-- The map of weighted Rees algebras induced by a graded map. -/
def reesMap : weightedReesAdjoin 𝒞₁ s →ₐ[k] weightedReesAdjoin 𝒞₂ s :=
  ((laurentMap f).comp (weightedReesAdjoin 𝒞₁ s).val).codRestrict _
    fun x => laurentMap_mem f 𝒞₁ 𝒞₂ hf s x.2

theorem reesMap_coe (x : weightedReesAdjoin 𝒞₁ s) :
    ((reesMap f 𝒞₁ 𝒞₂ hf s x : weightedReesAdjoin 𝒞₂ s) : A₂[T;T⁻¹]) =
      laurentMap f (x : A₁[T;T⁻¹]) := rfl

end Map

section AwayMap

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A] {h h' : A}
  (hu : IsUnit (algebraMap A (Localization.Away h') h))

/-- `A[1/h] → A[1/h']` when `h` is invertible in `A[1/h']`. -/
def awayMap : Localization.Away h →ₐ[k] Localization.Away h' :=
  IsLocalization.liftAlgHom (M := Submonoid.powers h)
    (f := IsScalarTower.toAlgHom k A (Localization.Away h')) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (algebraMap A (Localization.Away h') (h ^ n))
      rw [map_pow]
      exact hu.pow n)

theorem awayMap_algebraMap (a : A) :
    awayMap k hu (algebraMap A (Localization.Away h) a) =
      algebraMap A (Localization.Away h') a := by
  rw [awayMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem laurentMap_laurentAway (z : A[T;T⁻¹]) :
    laurentMap (awayMap k hu) (laurentAway k h z) = laurentAway k h' z := by
  induction z using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [laurentAway_C_mul_T, laurentAway_C_mul_T, laurentMap_C_mul_T, awayMap_algebraMap]

variable {k} {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A)
  [GradedAlgebra 𝒜] {mh mh' mg : ι} (hh : h ∈ 𝒜 mh) (hh' : h' ∈ 𝒜 mh') {g : A}
  (hg : g ∈ 𝒜 mg) (e : h' = h * g) (em : mh' = mh + mg)

include hg e em in
theorem awayMap_mem_awayPiece {m : ι} {x : Localization.Away h} (hx : x ∈ awayPiece 𝒜 hh m) :
    awayMap k hu x ∈ awayPiece 𝒜 hh' m := by
  obtain ⟨n, a, ha, ea⟩ := (mem_awayPiece 𝒜 hh).mp hx
  refine (mem_awayPiece 𝒜 hh').mpr ⟨n, a * g ^ n, ?_, ?_⟩
  · have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)
    have h2 : m + n • mh + n • mg = m + n • mh' := by rw [em, smul_add]; abel
    rwa [h2] at h1
  · have h3 := congrArg (awayMap k hu) ea
    rw [map_mul, map_pow, awayMap_algebraMap, awayMap_algebraMap] at h3
    have e' := congrArg (algebraMap A (Localization.Away h')) e
    rw [e', map_mul, mul_pow, ← mul_assoc, h3, map_mul, map_pow]

variable {r : ℕ} (ω : ι →+ ZMod r)

include hg e em in
theorem awayMap_mem_stepCoarse (c : ZMod r) (x : Localization.Away h)
    (hx : x ∈ stepCoarse (awayPiece 𝒜 hh) ω c) :
    awayMap k hu x ∈ stepCoarse (awayPiece 𝒜 hh') ω c := by
  refine Submodule.iSup_induction (fun m : {m : ι // ω m = c} => awayPiece 𝒜 hh m)
    (motive := fun x => awayMap k hu x ∈ stepCoarse (awayPiece 𝒜 hh') ω c) hx
    (fun m x hx => ?_) ?_ (fun x y hx hy => ?_)
  · exact mem_stepCoarse_of_mem (awayPiece 𝒜 hh') ω m.2
      (awayMap_mem_awayPiece hu 𝒜 hh hh' hg e em hx)
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hx hy

end AwayMap

end

end QHKernels.RationalOmega5

end
