module

/-
TopForms/ProjStart/StepReesDiff.lean — the étale local model of Lemma K-ω
(docs/notes-ja/rationality-route-c-2026-12-10.md §5.3), the grading part: for `B` étale over
`k[X_1..X_N]` as in `Spec.ReesCechLocalModel` and `B′ = weightedReesAdjoin ℬ 1` with its étale
coordinates `ψ : k[Y_1..Y_N, τ] → B′`, the differential of an element of `t`-degree `e` of `B′`
has coordinates of `t`-degree `e - deg` in the basis `dY_i, dτ` (`rees_hom_diff`).

No Euler derivation is used (it only sees degrees modulo the characteristic): `B′` is generated
by `B` (degree `0`), `τ` and the `Y_i`; the differential of an element of `B` is a combination
of the `dX_i = d(Y_i τ^{ω_i})` with coefficients in `B`; and the elements with homogeneous
differential are closed under products (Leibniz rule).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.StepTopBasis
public import QHKernels.TopForms.ProjStart.StepEtaleBasis
public import QHKernels.TopForms.ProjStart.StepHomDiff
public import QHKernels.TopForms.Chain.PolyTop
public import QHKernels.Resolution.ReesBaseChange
public import QHKernels.Resolution.ReesSmooth
public import QHKernels.Spec.CechRees

@[expose] public section

namespace QHKernels.RationalOmega3

open LaurentPolynomial MvPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC

universe u

section Pieces

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {r : ℕ}
  (ℬ : ZMod r → Submodule k B)

theorem mem_reesTPiece {n : ℤ} {z : weightedReesAdjoin ℬ 1} :
    z ∈ reesTPiece ℬ 1 n ↔ ∃ a : B, (z : B[T;T⁻¹]) = LaurentPolynomial.C a * T n := by
  constructor
  · intro hz
    refine AddSubgroup.closure_induction
      (p := fun (z : weightedReesAdjoin ℬ 1) _ => ∃ a : B, (z : B[T;T⁻¹]) = LaurentPolynomial.C a * T n)
      (fun z hz => hz) ⟨0, by simp⟩ ?_ ?_ hz
    · rintro x y _ _ ⟨a, ha⟩ ⟨a', ha'⟩
      exact ⟨a + a', by rw [AddMemClass.coe_add, ha, ha', map_add, add_mul]⟩
    · rintro x _ ⟨a, ha⟩
      exact ⟨-a, by rw [NegMemClass.coe_neg, ha, map_neg, neg_mul]⟩
  · intro hz
    exact AddSubgroup.subset_closure hz

theorem coeff_C_mul_T (u : B) (a n : ℤ) :
    (LaurentPolynomial.C u * T a : B[T;T⁻¹]).coeff n = if a = n then u else 0 := by
  classical
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem one_mem_reesTPiece : (1 : weightedReesAdjoin ℬ 1) ∈ reesTPiece ℬ 1 0 :=
  (mem_reesTPiece ℬ).mpr ⟨1, by simp⟩

theorem mul_mem_reesTPiece (a c : ℤ) (x y : weightedReesAdjoin ℬ 1)
    (hx : x ∈ reesTPiece ℬ 1 a) (hy : y ∈ reesTPiece ℬ 1 c) : x * y ∈ reesTPiece ℬ 1 (a + c) := by
  obtain ⟨u, hu⟩ := (mem_reesTPiece ℬ).mp hx
  obtain ⟨v, hv⟩ := (mem_reesTPiece ℬ).mp hy
  refine (mem_reesTPiece ℬ).mpr ⟨u * v, ?_⟩
  rw [MulMemClass.coe_mul, hu, hv, T_add, map_mul]
  ring

theorem pow_mem_reesTPiece {a : ℤ} {x : weightedReesAdjoin ℬ 1} (hx : x ∈ reesTPiece ℬ 1 a)
    (m : ℕ) : x ^ m ∈ reesTPiece ℬ 1 (m * a) := by
  induction m with
  | zero => simpa using one_mem_reesTPiece ℬ
  | succ m ih =>
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * a = m * a + a by push_cast; ring]
    exact mul_mem_reesTPiece ℬ _ _ _ _ ih hx

theorem algebraMap_mem_reesTPiece (c : k) :
    algebraMap k (weightedReesAdjoin ℬ 1) c ∈ reesTPiece ℬ 1 0 :=
  (mem_reesTPiece ℬ).mpr ⟨algebraMap k B c, by
    rw [T_zero, mul_one]
    rfl⟩

end Pieces

/-- The `t`-degrees of the coordinates `Y_i` (`some i`) and `τ` (`none`). -/
def wtO {r : ℕ} {N : ℕ} (w : Fin N → ZMod r) : Option (Fin N) → ℤ :=
  fun o => o.elim (-1) fun i => ((w i).val : ℤ)

section Model

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {r : ℕ} [NeZero r]
  (ℬ : ZMod r → Submodule k B) [GradedAlgebra ℬ] {N : ℕ} (w : Fin N → ZMod r)
  [Algebra (MvPolynomial (Fin N) k) B] [IsScalarTower k (MvPolynomial (Fin N) k) B]
  (ψ : MvPolynomial (Option (Fin N)) k →ₐ[k] weightedReesAdjoin ℬ 1)

omit [GradedAlgebra ℬ] [IsScalarTower k (MvPolynomial (Fin N) k) B] in
include ψ in
/-- `ψ` maps weighted homogeneous polynomials to homogeneous elements. -/
theorem psi_mem_reesTPiece
    (hψτ : (ψ (X none) : B[T;T⁻¹]) = T (-1))
    (hψY : ∀ i, (ψ (X (some i)) : B[T;T⁻¹]) =
      LaurentPolynomial.C (algebraMap (MvPolynomial (Fin N) k) B (X i)) * T ((w i).val : ℤ))
    {p : MvPolynomial (Option (Fin N)) k} {e : ℤ} (hp : IsWeightedHomogeneous (wtO w) p e) :
    ψ p ∈ reesTPiece ℬ 1 e := by
  classical
  have hX : ∀ o, ψ (X o) ∈ reesTPiece ℬ 1 (wtO w o) := by
    intro o
    cases o with
    | none => exact (mem_reesTPiece ℬ).mpr ⟨1, by rw [hψτ]; simp [wtO]⟩
    | some i => exact (mem_reesTPiece ℬ).mpr ⟨_, hψY i⟩
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine sum_mem fun s hs => ?_
  have hs' : Finsupp.weight (wtO w) s = e := hp (mem_support_iff.mp hs)
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  have h1 := prod_mem_graded (reesTPiece ℬ 1) (one_mem_reesTPiece ℬ) (mul_mem_reesTPiece ℬ)
    s.support (fun o => ψ (X o ^ s o)) (fun o => (s o : ℤ) * wtO w o)
    (fun o _ => by rw [map_pow]; exact pow_mem_reesTPiece ℬ (hX o) (s o))
  have h2 := mul_mem_reesTPiece ℬ _ _ _ _ (algebraMap_mem_reesTPiece ℬ (p.coeff s)) h1
  have hdeg : (0 : ℤ) + ∑ o ∈ s.support, (s o : ℤ) * wtO w o = e := by
    rw [zero_add, ← hs', Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun o _ => by rw [nsmul_eq_mul]
  rw [hdeg] at h2
  exact h2

variable (b : Module.Basis (Option (Fin N)) (weightedReesAdjoin ℬ 1)
  Ω[weightedReesAdjoin ℬ 1⁄k])

omit [GradedAlgebra ℬ] [IsScalarTower k (MvPolynomial (Fin N) k) B] in
include ψ in
/-- `ψ` maps weighted homogeneous polynomials to elements with homogeneous differential. -/
theorem psi_mem_goodSub
    (hψτ : (ψ (X none) : B[T;T⁻¹]) = T (-1))
    (hψY : ∀ i, (ψ (X (some i)) : B[T;T⁻¹]) =
      LaurentPolynomial.C (algebraMap (MvPolynomial (Fin N) k) B (X i)) * T ((w i).val : ℤ))
    (hb : ∀ (p : MvPolynomial (Option (Fin N)) k) (i : Option (Fin N)),
      b.repr (D k (weightedReesAdjoin ℬ 1) (ψ p)) i = ψ (pderiv i p))
    {p : MvPolynomial (Option (Fin N)) k} {e : ℤ} (hp : IsWeightedHomogeneous (wtO w) p e) :
    ψ p ∈ goodSub b (reesTPiece ℬ 1) (wtO w) e := by
  refine ⟨psi_mem_reesTPiece ℬ w ψ hψτ hψY hp, fun i => ?_⟩
  rw [hb]
  exact psi_mem_reesTPiece ℬ w ψ hψτ hψY
    (QHKernels.RationalOmega2.pderiv_isWeightedHomogeneous (wtO w) i hp)

include ψ in
/-- The elements of `B` have homogeneous differential (degree `0`). -/
theorem reesC_mem_goodSub [Algebra.FormallyEtale (MvPolynomial (Fin N) k) B]
    (hψτ : (ψ (X none) : B[T;T⁻¹]) = T (-1))
    (hψY : ∀ i, (ψ (X (some i)) : B[T;T⁻¹]) =
      LaurentPolynomial.C (algebraMap (MvPolynomial (Fin N) k) B (X i)) * T ((w i).val : ℤ))
    (hb : ∀ (p : MvPolynomial (Option (Fin N)) k) (i : Option (Fin N)),
      b.repr (D k (weightedReesAdjoin ℬ 1) (ψ p)) i = ψ (pderiv i p)) (β : B) :
    reesC ℬ β ∈ goodSub b (reesTPiece ℬ 1) (wtO w) 0 := by
  have hC : ∀ c : B, reesC ℬ c ∈ reesTPiece ℬ 1 0 := fun c =>
    (mem_reesTPiece ℬ).mpr ⟨c, by rw [reesC_coe, T_zero, mul_one]⟩
  refine ⟨hC β, fun i => ?_⟩
  rw [repr_D_ringHom (reesC ℬ) (fun c => rfl) (etaleBasis k (Fin N) B)
    (fun j => algebraMap (MvPolynomial (Fin N) k) B (X j)) (fun j => etaleBasis_apply k (Fin N) B j)
    b β i]
  refine sum_mem fun j _ => ?_
  have hq : IsWeightedHomogeneous (wtO w)
      (X (some j) * X none ^ (w j).val : MvPolynomial (Option (Fin N)) k) 0 := by
    have h := IsWeightedHomogeneous.mul (isWeightedHomogeneous_X k (wtO w) (some j))
      ((isWeightedHomogeneous_X k (wtO w) none).pow (w j).val)
    have hd : wtO w (some j) + (w j).val • wtO w none = 0 := by simp [wtO]
    rwa [hd] at h
  have hj : reesC ℬ (algebraMap (MvPolynomial (Fin N) k) B (X j)) =
      ψ (X (some j) * X none ^ (w j).val) := by
    apply Subtype.ext
    rw [reesC_coe, map_mul, map_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hψτ, hψY,
      T_pow, mul_assoc, ← T_add]
    simp
  rw [hj]
  have h := mul_mem_reesTPiece ℬ _ _ _ _ (hC ((etaleBasis k (Fin N) B).repr
    (D k B β) j)) ((psi_mem_goodSub ℬ w ψ b hψτ hψY hb hq).2 i)
  rwa [zero_add] at h

include ψ in
/-- (Étale local model, the grading of the differentials.)  The differential of an element of
`t`-degree `e` of `B′` has coordinates of `t`-degree `e - deg` in the basis `b`. -/
theorem rees_hom_diff [Algebra.FormallyEtale (MvPolynomial (Fin N) k) B]
    (hf : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (X i) ∈ ℬ (w i))
    (hI : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial (Fin N) k) B (X i)))
    (hψτ : (ψ (X none) : B[T;T⁻¹]) = T (-1))
    (hψY : ∀ i, (ψ (X (some i)) : B[T;T⁻¹]) =
      LaurentPolynomial.C (algebraMap (MvPolynomial (Fin N) k) B (X i)) * T ((w i).val : ℤ))
    (hb : ∀ (p : MvPolynomial (Option (Fin N)) k) (i : Option (Fin N)),
      b.repr (D k (weightedReesAdjoin ℬ 1) (ψ p)) i = ψ (pderiv i p))
    (e : ℤ) (x : weightedReesAdjoin ℬ 1) (hx : x ∈ reesTPiece ℬ 1 e) (i : Option (Fin N)) :
    b.repr (D k (weightedReesAdjoin ℬ 1) x) i ∈ reesTPiece ℬ 1 (e - wtO w i) := by
  classical
  set 𝒢 := goodSub b (reesTPiece ℬ 1) (wtO w) with h𝒢
  have heq := weightedReesGeneratedOverBase k B r ℬ (Fin N) w
    (fun i => algebraMap (MvPolynomial (Fin N) k) B (X i)) hf hI
  -- the sum of the good subgroups is closed under products
  have hmulT : ∀ x y : weightedReesAdjoin ℬ 1, x ∈ ⨆ e, 𝒢 e → y ∈ ⨆ e, 𝒢 e →
      x * y ∈ ⨆ e, 𝒢 e := by
    intro x y hx hy
    refine AddSubgroup.iSup_induction 𝒢 (C := fun x => x * y ∈ ⨆ e, 𝒢 e) hx ?_ ?_ ?_
    · intro a x hxa
      refine AddSubgroup.iSup_induction 𝒢 (C := fun y => x * y ∈ ⨆ e, 𝒢 e) hy ?_ ?_ ?_
      · intro c y hyc
        exact AddSubgroup.mem_iSup_of_mem (a + c)
          (goodSub_mul b _ _ (mul_mem_reesTPiece ℬ) hxa hyc)
      · rw [mul_zero]; exact zero_mem _
      · intro y y' h h'
        rw [mul_add]; exact add_mem h h'
    · rw [zero_mul]; exact zero_mem _
    · intro x x' h h'
      rw [add_mul]; exact add_mem h h'
  -- every element is a sum of good elements
  have hall : ∀ (z : B[T;T⁻¹]) (hz : z ∈ weightedReesAdjoin ℬ 1),
      (⟨z, hz⟩ : weightedReesAdjoin ℬ 1) ∈ ⨆ e, 𝒢 e := by
    intro z hz
    have hz' := hz
    rw [heq] at hz'
    refine Algebra.adjoin_induction
      (p := fun z _ => ∀ h : z ∈ weightedReesAdjoin ℬ 1,
        (⟨z, h⟩ : weightedReesAdjoin ℬ 1) ∈ ⨆ e, 𝒢 e) ?_ ?_ ?_ ?_ hz' hz
    · rintro z (⟨β, rfl⟩ | hz | ⟨j, rfl⟩) h
      · exact AddSubgroup.mem_iSup_of_mem 0 (reesC_mem_goodSub ℬ w ψ b hψτ hψY hb β)
      · have hz1 : z = T (-1) := hz
        subst hz1
        have h1 : (⟨T (-1), h⟩ : weightedReesAdjoin ℬ 1) = ψ (X none) := Subtype.ext hψτ.symm
        rw [h1]
        exact AddSubgroup.mem_iSup_of_mem (wtO w none)
          (psi_mem_goodSub ℬ w ψ b hψτ hψY hb (isWeightedHomogeneous_X k (wtO w) none))
      · have h1 : (⟨_, h⟩ : weightedReesAdjoin ℬ 1) = ψ (X (some j)) :=
          Subtype.ext (hψY j).symm
        rw [h1]
        exact AddSubgroup.mem_iSup_of_mem (wtO w (some j))
          (psi_mem_goodSub ℬ w ψ b hψτ hψY hb (isWeightedHomogeneous_X k (wtO w) (some j)))
    · intro c h
      exact AddSubgroup.mem_iSup_of_mem 0
        (reesC_mem_goodSub ℬ w ψ b hψτ hψY hb (algebraMap k B c))
    · intro z z' hz hz' ih ih' h
      rw [← heq] at hz hz'
      exact add_mem (ih hz) (ih' hz')
    · intro z z' hz hz' ih ih' h
      rw [← heq] at hz hz'
      exact hmulT _ _ (ih hz) (ih' hz')
  -- homogeneous components
  have hcomp : ∀ z : weightedReesAdjoin ℬ 1, z ∈ ⨆ e, 𝒢 e →
      ∀ n : ℤ, ∃ h : weightedReesAdjoin ℬ 1, h ∈ 𝒢 n ∧
        (h : B[T;T⁻¹]) = LaurentPolynomial.C ((z : B[T;T⁻¹]).coeff n) * T n := by
    intro z hz
    refine AddSubgroup.iSup_induction 𝒢 (C := fun z => ∀ n : ℤ, ∃ h : weightedReesAdjoin ℬ 1,
      h ∈ 𝒢 n ∧ (h : B[T;T⁻¹]) = LaurentPolynomial.C ((z : B[T;T⁻¹]).coeff n) * T n) hz ?_ ?_ ?_
    · intro a z hza n
      obtain ⟨u, hu⟩ := (mem_reesTPiece ℬ).mp hza.1
      by_cases han : a = n
      · subst han
        refine ⟨z, hza, ?_⟩
        rw [hu, coeff_C_mul_T]
        simp
      · refine ⟨0, zero_mem _, ?_⟩
        rw [hu, coeff_C_mul_T]
        simp [han]
    · intro n
      exact ⟨0, zero_mem _, by simp⟩
    · intro z z' h h' n
      obtain ⟨u, hu, hu'⟩ := h n
      obtain ⟨v, hv, hv'⟩ := h' n
      refine ⟨u + v, add_mem hu hv, ?_⟩
      rw [AddMemClass.coe_add, AddMemClass.coe_add, hu', hv', AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, map_add, add_mul]
  obtain ⟨u, hu⟩ := (mem_reesTPiece ℬ).mp hx
  obtain ⟨h, hh, hh'⟩ := hcomp x (hall x.1 x.2) e
  have hxh : h = x := by
    apply Subtype.ext
    rw [hh', hu, coeff_C_mul_T]
    simp
  rw [← hxh]
  exact hh.2 i

end Model

end QHKernels.RationalOmega3

end
