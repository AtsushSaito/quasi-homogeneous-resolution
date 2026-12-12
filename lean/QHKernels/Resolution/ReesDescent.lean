module

/-
Resolution/ReesDescent.lean — proofs for Spec/RouteCRees.lean, part (vi), the algebra `A″` (task T054
= M3 of lean/PLAN-scheme-M.md; note docs/notes-ja/route-c-proof-2026-12-10.md §5.6).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `formallySmooth_of_adjoinRoot`: if `B[X]/(X^r − b)` is formally smooth over `k`, so is `B`
  (a lifting argument; it replaces the descent of regularity used in the note, and needs no
  hypothesis on `r`).
* `coeff_mem_of_mem_rees`, `rees_free`: `A′` is free over `A″` on `1, τ, …, τ^{r-1}`.
* Targets `weightedReesDescent`, `weightedReesSmooth`.
-/
public import QHKernels.Spec.RouteCRees
public import QHKernels.Resolution.ReesSmooth
public import QHKernels.Resolution.Ray
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.FinitePresentation

@[expose] public section

namespace QHKernels.RouteC

open DirectSum Algebra
open QHKernels.Spec (fixedIdeal reesGenerators weightedReesAdjoin)

universe u

section Abstract

open Polynomial

/-- If `B[X]/(X^r − b)` is formally smooth over `k` (`r ≠ 0`), then `B` is formally smooth over
`k`. -/
theorem formallySmooth_of_adjoinRoot {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (b : B) {r : ℕ} (hr : r ≠ 0)
    [Algebra.FormallySmooth k (AdjoinRoot (X ^ r - C b : B[X]))] :
    Algebra.FormallySmooth k B := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro D _ _ I hI g
  rcases subsingleton_or_nontrivial D with hD | hD
  · refine ⟨{ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := by simp,
              map_zero' := rfl, map_add' := by simp,
              commutes' := fun _ => Subsingleton.elim _ _ }, AlgHom.ext fun x => ?_⟩
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (g x)
    rw [← hd, Subsingleton.elim d 0]
    rfl
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g b)
  have hmon : (X ^ r - C c : D[X]).Monic := monic_X_pow_sub_C c hr
  let D' := AdjoinRoot (X ^ r - C c : D[X])
  let I' : Ideal D' := I.map (algebraMap D D')
  have hI' : I' ^ 2 = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let φ : D ⧸ I →ₐ[k] D' ⧸ I' :=
    Ideal.quotientMapₐ I' (IsScalarTower.toAlgHom k D D') Ideal.le_comap_map
  have hφ : ∀ d : D, φ (Ideal.Quotient.mk I d) = Ideal.Quotient.mk I' (algebraMap D D' d) :=
    fun _ => rfl
  have hroot : (AdjoinRoot.root (X ^ r - C c : D[X]) : D') ^ r = algebraMap D D' c := by
    have := AdjoinRoot.eval₂_root (X ^ r - C c : D[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    exact this
  let g' : AdjoinRoot (X ^ r - C b : B[X]) →ₐ[k] D' ⧸ I' :=
    AdjoinRoot.liftAlgHom _ (φ.comp g) (Ideal.Quotient.mk I' (AdjoinRoot.root _)) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← map_pow, hroot, sub_eq_zero]
      change _ = φ (g b)
      rw [← hc, hφ])
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.comp_surjective k _ I' hI' g'
  have hGx : ∀ (x : B) (cx : D), Ideal.Quotient.mk I cx = g x →
      G (AdjoinRoot.of _ x) - algebraMap D D' cx ∈ I' := by
    intro x cx hcx
    rw [← Ideal.Quotient.eq, ← hφ, hcx]
    have := congrArg (fun F : _ →ₐ[k] D' ⧸ I' => F (AdjoinRoot.of _ x)) hG
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [this]
    exact AdjoinRoot.liftAlgHom_of _ _ _ _ x
  have hdeg : 0 < (X ^ r - C c : D[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]; exact Nat.pos_of_ne_zero hr
  let pb := AdjoinRoot.powerBasis' hmon
  let π : D' →ₗ[D] D := pb.basis.coord ⟨0, hdeg⟩
  have hπ1 : ∀ d : D, π (algebraMap D D' d) = d := by
    intro d
    have h1 : pb.basis ⟨0, hdeg⟩ = 1 := by rw [pb.coe_basis]; exact pow_zero _
    have e : algebraMap D D' d = d • pb.basis ⟨0, hdeg⟩ := by
      rw [h1, Algebra.algebraMap_eq_smul_one]
    rw [e, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hπI : ∀ n ∈ I', ∀ y : D', π (y * n) ∈ I := by
    intro n hn
    refine Submodule.span_induction (p := fun n _ => ∀ y : D', π (y * n) ∈ I)
      ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨i, hi, rfl⟩ y
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hi
    · intro y; rw [mul_zero, map_zero]; exact zero_mem _
    · intro n₁ n₂ _ _ h₁ h₂ y
      rw [mul_add, map_add]; exact add_mem (h₁ y) (h₂ y)
    · intro z n₁ _ h₁ y
      rw [smul_eq_mul, ← mul_assoc]; exact h₁ _
  have key : ∀ (u v : D') (a a' : D), u - algebraMap D D' a ∈ I' → v - algebraMap D D' a' ∈ I' →
      π (u * v) = π u * π v := by
    intro u v a a' hn hn'
    have hnn : (u - algebraMap D D' a) * (v - algebraMap D D' a') = 0 := by
      have : (u - algebraMap D D' a) * (v - algebraMap D D' a') ∈ I' ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hn hn'
      rwa [hI', Ideal.mem_bot] at this
    have hpp : π (u - algebraMap D D' a) * π (v - algebraMap D D' a') = 0 := by
      have : π (u - algebraMap D D' a) * π (v - algebraMap D D' a') ∈ I ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (by simpa using hπI _ hn 1) (by simpa using hπI _ hn' 1)
      rwa [hI, Ideal.mem_bot] at this
    have e : u * v = algebraMap D D' (a * a') + a • (v - algebraMap D D' a') +
        a' • (u - algebraMap D D' a) +
        (u - algebraMap D D' a) * (v - algebraMap D D' a') := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    rw [e, hnn, add_zero, map_add, map_add, map_smul, map_smul, hπ1, smul_eq_mul, smul_eq_mul]
    rw [map_sub, map_sub, hπ1, hπ1] at hpp ⊢
    linear_combination -hpp
  let F : B →ₐ[k] D :=
    { toFun := fun x => π (G (AdjoinRoot.of _ x))
      map_one' := by rw [map_one, map_one, ← map_one (algebraMap D D'), hπ1]
      map_mul' := fun x y => by
        obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (g x)
        obtain ⟨cy, hcy⟩ := Ideal.Quotient.mk_surjective (g y)
        rw [map_mul, map_mul]
        exact key _ _ cx cy (hGx x cx hcx) (hGx y cy hcy)
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      commutes' := fun t => by
        have e1 : AdjoinRoot.of (X ^ r - C b : B[X]) (algebraMap k B t) =
            algebraMap k (AdjoinRoot (X ^ r - C b : B[X])) t := rfl
        rw [e1, AlgHom.commutes, IsScalarTower.algebraMap_apply k D D', hπ1] }
  refine ⟨F, AlgHom.ext fun x => ?_⟩
  obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (g x)
  change Ideal.Quotient.mk I (π (G (AdjoinRoot.of _ x))) = g x
  rw [← hcx, Ideal.Quotient.eq]
  have := hπI _ (hGx x cx hcx) 1
  rwa [one_mul, map_sub, hπ1] at this

end Abstract

section Rees

open LaurentPolynomial

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- In `A″` the coefficient of `T^n` is homogeneous of degree `n mod r`. -/
theorem coeff_mem_of_mem_rees {z : A[T;T⁻¹]} (hz : z ∈ weightedReesAdjoin 𝒜 r) (n : ℤ) :
    z.coeff n ∈ 𝒜 (n : ZMod r) := by
  classical
  induction hz using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    rcases hx with rfl | ⟨c, a, ha, rfl⟩
    · rw [T_apply]
      split_ifs with h
      · subst h
        have : ((-(r : ℤ) : ℤ) : ZMod r) = 0 := by simp
        rw [this]; exact SetLike.GradedOne.one_mem
      · exact zero_mem _
    · rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        have : (((c.val : ℕ) : ℤ) : ZMod r) = c := by simp
        rw [this]; exact ha
      · exact zero_mem _
  | algebraMap t =>
    rw [LaurentPolynomial.algebraMap_apply, C_apply]
    split_ifs with h
    · subst h
      rw [Int.cast_zero]
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ t SetLike.GradedOne.one_mem
    · exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx n) (hy n)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · subst h
      rw [Int.cast_add]
      exact SetLike.mul_mem_graded (hx m₁) (hy m₂)
    · exact zero_mem _

/-- `1, τ, …, τ^{r-1}` are linearly independent over `A″`. -/
theorem rees_free {d : ℕ} (hd : d ≤ r) (β : Fin d → A[T;T⁻¹])
    (hβ : ∀ i, β i ∈ weightedReesAdjoin 𝒜 r) (h : ∑ i, β i * T (-((i : ℕ) : ℤ)) = 0) (i : Fin d) :
    β i = 0 := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext n
  have h1 := congrArg (fun z : A[T;T⁻¹] => z.coeff (n - ((i : ℕ) : ℤ))) h
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
  have h2 : ∀ j : Fin d, (β j * T (-((j : ℕ) : ℤ))).coeff (n - ((i : ℕ) : ℤ)) =
      (β j).coeff (n - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) := by
    intro j
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, neg_neg]
  simp only [h2] at h1
  have h3 := congrArg (GradedAlgebra.proj 𝒜 ((n : ℤ) : ZMod r)) h1
  rw [map_sum] at h3
  have h4 : ∀ j : Fin d, GradedAlgebra.proj 𝒜 ((n : ℤ) : ZMod r)
      ((β j).coeff (n - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))) =
      if j = i then (β i).coeff n else 0 := by
    intro j
    rw [proj_of_mem 𝒜 (coeff_mem_of_mem_rees 𝒜 (hβ j) _)]
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : ¬ (((n - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) : ℤ) : ZMod r) = ((n : ℤ) : ZMod r)) := by
        intro e
        apply hji
        have e' : ((j : ℕ) : ZMod r) = ((i : ℕ) : ZMod r) := by
          push_cast at e
          linear_combination e
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (j.2.trans_le hd),
          Nat.mod_eq_of_lt (i.2.trans_le hd)] at e'
        exact Fin.ext e'
      simp only [hji, hne, ↓reduceIte]
  simp only [h4, Finset.sum_ite_eq', Finset.mem_univ] at h3
  simpa using h3

end Rees

section Iso

open Polynomial
open scoped LaurentPolynomial
open LaurentPolynomial (T T_pow)

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem rees_r_le_one : weightedReesAdjoin 𝒜 r ≤ weightedReesAdjoin 𝒜 1 := by
  refine Algebra.adjoin_le ?_
  rintro y (rfl | ⟨c, a, ha, rfl⟩)
  · exact T_neg_nat_mem 𝒜 r
  · exact C_mul_T_mem_rees 𝒜 1 ha

/-- `τ″ = T^{-r}` as an element of `A″`. -/
noncomputable def reesTauR : weightedReesAdjoin 𝒜 r := ⟨T (-(r : ℤ)), T_mem_rees 𝒜 r⟩

/-- `A″[X]/(X^r − τ″) → A′`, `X ↦ τ`. -/
noncomputable def reesRootHom :
    AdjoinRoot (X ^ r - C (reesTauR 𝒜) : (weightedReesAdjoin 𝒜 r)[X]) →ₐ[k]
      weightedReesAdjoin 𝒜 1 :=
  AdjoinRoot.liftAlgHom _ (Subalgebra.inclusion (rees_r_le_one 𝒜)) (reesTau 𝒜) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    apply Subtype.ext
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ r = T (-(r : ℤ))
    rw [T_pow]; simp)

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem reesRootHom_surjective : Function.Surjective (reesRootHom (k := k) 𝒜) := by
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨c, a, ha, rfl⟩
    · exact ⟨AdjoinRoot.root _, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    · exact ⟨AdjoinRoot.of _ ⟨_, C_mul_T_mem_rees 𝒜 r ha⟩, AdjoinRoot.liftAlgHom_of _ _ _ _ _⟩
  | algebraMap t => exact ⟨algebraMap k _ t, (reesRootHom 𝒜).commutes t⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, hx', hy']; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' * y', by rw [map_mul, hx', hy']; rfl⟩

theorem reesRootHom_injective : Function.Injective (reesRootHom (k := k) 𝒜) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  rcases subsingleton_or_nontrivial (weightedReesAdjoin 𝒜 r) with hS | hS
  · have : (1 : AdjoinRoot (X ^ r - C (reesTauR 𝒜) : (weightedReesAdjoin 𝒜 r)[X])) = 0 := by
      rw [← map_one (AdjoinRoot.of _), Subsingleton.elim (1 : weightedReesAdjoin 𝒜 r) 0, map_zero]
    rw [← mul_one y, this, mul_zero]
  have hmon : (X ^ r - C (reesTauR 𝒜) : (weightedReesAdjoin 𝒜 r)[X]).Monic :=
    monic_X_pow_sub_C _ (NeZero.ne r)
  let pb := AdjoinRoot.powerBasis' hmon
  have hdim : pb.dim ≤ r := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  have hsum := pb.basis.sum_repr y
  have h1 := congrArg (fun z => ((reesRootHom (k := k) 𝒜 z : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]))
    hsum
  simp only [hy, map_sum] at h1
  have h2 : ∀ i : Fin pb.dim, ((reesRootHom (k := k) 𝒜 (pb.basis.repr y i • pb.basis i) :
      weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) =
      ((pb.basis.repr y i : weightedReesAdjoin 𝒜 r) : A[T;T⁻¹]) * T (-((i : ℕ) : ℤ)) := by
    intro i
    rw [pb.coe_basis, Algebra.smul_def, map_mul, map_pow]
    have e1 : reesRootHom (k := k) 𝒜 pb.gen = reesTau 𝒜 := AdjoinRoot.liftAlgHom_root _ _ _ _
    have e2 : reesRootHom (k := k) 𝒜 (algebraMap _ _ (pb.basis.repr y i)) =
        Subalgebra.inclusion (rees_r_le_one 𝒜) (pb.basis.repr y i) :=
      AdjoinRoot.liftAlgHom_of _ _ _ _ _
    rw [e1, e2]
    change ((pb.basis.repr y i : weightedReesAdjoin 𝒜 r) : A[T;T⁻¹]) *
      (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ (i : ℕ) = _
    rw [T_pow]; simp
  have h3 : ∑ i : Fin pb.dim, ((pb.basis.repr y i : weightedReesAdjoin 𝒜 r) : A[T;T⁻¹]) *
      T (-((i : ℕ) : ℤ)) = 0 := by
    rw [← Finset.sum_congr rfl fun i _ => h2 i]
    simpa using h1
  have h4 : ∀ i, pb.basis.repr y i = 0 := fun i =>
    Subtype.ext (rees_free 𝒜 hdim _ (fun j => (pb.basis.repr y j).2) h3 i)
  rw [← hsum]
  exact Finset.sum_eq_zero fun i _ => by rw [h4 i, zero_smul]

end Iso

theorem weightedReesDescent : Spec.WeightedReesDescent.{u} := by
  intro k _ A _ _ r _ 𝒜 _ h
  have : Algebra.FormallySmooth k
      (AdjoinRoot (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜) :
        Polynomial (weightedReesAdjoin 𝒜 r))) :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (reesRootHom (k := k) 𝒜)
      ⟨reesRootHom_injective 𝒜, reesRootHom_surjective 𝒜⟩).symm
  exact formallySmooth_of_adjoinRoot (reesTauR 𝒜) (NeZero.ne r)

theorem weightedReesSmooth : Spec.WeightedReesSmooth.{u} := by
  intro k _ _ A _ _ r _ 𝒜 _ hA
  have h1 : Algebra.Smooth k (weightedReesAdjoin 𝒜 1) := extendedWeightedReesSmooth k A r 𝒜 hA
  have h2 : Algebra.FormallySmooth k (weightedReesAdjoin 𝒜 r) :=
    weightedReesDescent k A r 𝒜 h1.1
  have hft : Algebra.FiniteType k A := inferInstance
  obtain ⟨ι₀, _, x, deg, hx, hgen⟩ := exists_fintype_homogeneous_generators 𝒜 hft
  have hfg : (weightedReesAdjoin 𝒜 r).FG := by
    rw [rees_eq_adjoin_generators 𝒜 (dvd_refl r) x deg hx hgen]
    have hfin : (insert (LaurentPolynomial.T (-(r : ℤ)))
        (Set.range fun i => LaurentPolynomial.C (x i) *
          LaurentPolynomial.T ((deg i).val : ℤ))).Finite :=
      (Set.finite_range _).insert _
    rw [← hfin.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have : Algebra.FiniteType k (weightedReesAdjoin 𝒜 r) :=
    (Subalgebra.fg_iff_finiteType _).mp hfg
  exact ⟨h2, Algebra.FinitePresentation.of_finiteType.mp this⟩

end QHKernels.RouteC

end
