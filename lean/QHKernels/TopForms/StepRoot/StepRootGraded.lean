module

/-
TopForms/StepRoot/StepRootGraded.lean — the bigrading by `ZMod r × ℤ` of `A[T;T⁻¹]` and of the
weighted Rees algebras `weightedReesAdjoin 𝒜 s` (pieces `Spec.reesBiPiece`), and the homogeneous
component of a derivation; for Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `biComp 𝒜 g z`: the component of `z` of degree `g = (c, n)`, `C (proj_c (coeff_n z)) * T^n`.
* `biClosed_rees`: the weighted Rees algebras are closed under `biComp`.
* `compS`, `mem_reesBiPiece`, `mul_mem_reesBiPiece`: the pieces of a weighted Rees algebra.
* `homDer ∂ h`: the component of degree `h` of a derivation `∂` of a weighted Rees algebra; it is
  a derivation and maps the piece of degree `g` into the piece of degree `g + h`.
-/
public import QHKernels.Spec.RationalOmega3Step
public import QHKernels.Resolution.ReesDescent
public import QHKernels.Resolution.ReesNorm
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace QHKernels.RationalOmega4

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

omit [Algebra k A] in
theorem coeff_C_mul_T' (u : A) (a n : ℤ) :
    (C u * T a : A[T;T⁻¹]).coeff n = if a = n then u else 0 := by
  classical
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The component of degree `g = (c, n)`. -/
def biComp (g : ZMod r × ℤ) : A[T;T⁻¹] →ₗ[k] A[T;T⁻¹] where
  toFun z := AddMonoidAlgebra.single g.2 (GradedAlgebra.proj 𝒜 g.1 (z.coeff g.2))
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, AddMonoidAlgebra.single_add]
  map_smul' c x := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul, RingHom.id_apply,
      AddMonoidAlgebra.smul_single]

omit [NeZero r] in
theorem biComp_apply (g : ZMod r × ℤ) (z : A[T;T⁻¹]) :
    biComp 𝒜 g z = C (GradedAlgebra.proj 𝒜 g.1 (z.coeff g.2)) * T g.2 := by
  rw [← single_eq_C_mul_T]; rfl

omit [NeZero r] in
theorem biComp_of {c : ZMod r} {a : A} (ha : a ∈ 𝒜 c) (m : ℤ) (g : ZMod r × ℤ) :
    biComp 𝒜 g (C a * T m) = if g = (c, m) then C a * T m else 0 := by
  rw [biComp_apply, coeff_C_mul_T']
  by_cases hg : g = (c, m)
  · subst hg
    simp [proj_of_mem 𝒜 ha]
  · by_cases h2 : m = g.2
    · have h1 : c ≠ g.1 := fun h1 => hg (Prod.ext h1.symm h2.symm)
      have hg' : g ≠ (c, g.2) := fun h => h1 (by rw [h])
      simp [h2, hg', proj_of_mem 𝒜 ha, h1]
    · simp [h2, hg]

omit [NeZero r] in
theorem biComp_mul {c : ZMod r} {a : A} (ha : a ∈ 𝒜 c) (m : ℤ) (g : ZMod r × ℤ)
    (z : A[T;T⁻¹]) :
    biComp 𝒜 g (z * (C a * T m)) = biComp 𝒜 (g - (c, m)) z * (C a * T m) := by
  rw [← single_eq_C_mul_T]
  change AddMonoidAlgebra.single g.2 (GradedAlgebra.proj 𝒜 g.1
      ((z * AddMonoidAlgebra.single m a).coeff g.2)) =
    AddMonoidAlgebra.single (g - (c, m)).2 (GradedAlgebra.proj 𝒜 (g - (c, m)).1
      (z.coeff (g - (c, m)).2)) * AddMonoidAlgebra.single m a
  rw [AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.single_mul_single,
    proj_mul_of_mem_right 𝒜 ha, Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_eq_add_neg g.2 m]

omit [NeZero r] in
theorem biComp_mem (g : ZMod r × ℤ) (z : A[T;T⁻¹]) :
    ∃ a ∈ 𝒜 g.1, biComp 𝒜 g z = C a * T g.2 :=
  ⟨_, by rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _, biComp_apply 𝒜 g z⟩

theorem exists_sum_biComp (z : A[T;T⁻¹]) :
    ∃ F : Finset (ZMod r × ℤ), (∀ g, g ∉ F → biComp 𝒜 g z = 0) ∧ z = ∑ g ∈ F, biComp 𝒜 g z := by
  classical
  induction z using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨F, hF0, hF⟩ := hp
    obtain ⟨F', hF0', hF'⟩ := hq
    refine ⟨F ∪ F', fun g hg => ?_, ?_⟩
    · rw [map_add, hF0 g (fun h => hg (Finset.mem_union_left _ h)),
        hF0' g (fun h => hg (Finset.mem_union_right _ h)), add_zero]
    · simp only [map_add]
      rw [Finset.sum_add_distrib,
        ← Finset.sum_subset Finset.subset_union_left (fun g _ hg => hF0 g hg),
        ← Finset.sum_subset Finset.subset_union_right (fun g _ hg => hF0' g hg), ← hF, ← hF']
  | C_mul_T n a =>
    refine ⟨Finset.univ ×ˢ {n}, fun g hg => ?_, ?_⟩
    · have hn : n ≠ g.2 := fun h => hg (by simp [h])
      rw [biComp_apply, coeff_C_mul_T']
      simp [hn]
    · rw [Finset.sum_product]
      simp only [Finset.sum_singleton, biComp_apply, coeff_C_mul_T', ite_true]
      rw [← Finset.sum_mul, ← map_sum, sum_proj]

/-- A subalgebra closed under the bihomogeneous components. -/
def BiClosed (S : Subalgebra k A[T;T⁻¹]) : Prop := ∀ z ∈ S, ∀ g, biComp 𝒜 g z ∈ S

theorem biClosed_rees (s : ℕ) : BiClosed 𝒜 (weightedReesAdjoin 𝒜 s) := by
  classical
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    intro g
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · have e : (T (-(s : ℤ)) : A[T;T⁻¹]) = C 1 * T (-(s : ℤ)) := by rw [map_one, one_mul]
      rw [e, biComp_of 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
      split_ifs
      · rw [← e]; exact T_mem_rees 𝒜 s
      · exact zero_mem _
    · rw [biComp_of 𝒜 ha]
      split_ifs
      · exact C_mul_T_mem_rees 𝒜 s ha
      · exact zero_mem _
  | algebraMap t =>
    intro g
    have e : algebraMap k A[T;T⁻¹] t = C (algebraMap k A t) * T 0 := by
      rw [T_zero, mul_one]; rfl
    have h0 : algebraMap k A t ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ t SetLike.GradedOne.one_mem
    rw [e, biComp_of 𝒜 h0]
    split_ifs
    · rw [← e]; exact Subalgebra.algebraMap_mem _ t
    · exact zero_mem _
  | add x y _ _ hx hy =>
    intro g
    rw [map_add]
    exact add_mem (hx g) (hy g)
  | mul x y _ _ hx hy =>
    intro g
    obtain ⟨F, -, hF⟩ := exists_sum_biComp 𝒜 y
    rw [hF, Finset.mul_sum, map_sum]
    refine sum_mem fun h _ => ?_
    obtain ⟨a, ha, e⟩ := biComp_mem 𝒜 h y
    have e2 := biComp_mul 𝒜 ha h.2 g x
    rw [← e] at e2
    rw [e2]
    exact mul_mem (hx _) (hy h)

/-! ### The pieces of a weighted Rees algebra -/

variable (s : ℕ)

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem mem_reesBiPiece {p : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s} :
    z ∈ reesBiPiece 𝒜 s p ↔ ∃ a ∈ 𝒜 p.1, (z : A[T;T⁻¹]) = C a * T p.2 := by
  constructor
  · intro hz
    refine AddSubgroup.closure_induction (p := fun (z : weightedReesAdjoin 𝒜 s) _ => ∃ a ∈ 𝒜 p.1,
      (z : A[T;T⁻¹]) = C a * T p.2) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨a, ha, e⟩; exact ⟨a, ha, e⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y _ _ ⟨a, ha, e⟩ ⟨b, hb, e'⟩
      exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, e, e', map_add, add_mul]⟩
    · rintro x _ ⟨a, ha, e⟩
      exact ⟨-a, neg_mem ha, by rw [Subalgebra.coe_neg, e, map_neg, neg_mul]⟩
  · rintro ⟨a, ha, e⟩
    exact AddSubgroup.subset_closure ⟨a, ha, e⟩

omit [NeZero r] in
theorem mul_mem_reesBiPiece {p q : ZMod r × ℤ} {z w : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s p) (hw : w ∈ reesBiPiece 𝒜 s q) :
    z * w ∈ reesBiPiece 𝒜 s (p + q) := by
  obtain ⟨a, ha, e⟩ := (mem_reesBiPiece 𝒜 s).mp hz
  obtain ⟨b, hb, e'⟩ := (mem_reesBiPiece 𝒜 s).mp hw
  refine (mem_reesBiPiece 𝒜 s).mpr ⟨a * b, SetLike.mul_mem_graded ha hb, ?_⟩
  rw [Subalgebra.coe_mul, e, e', Prod.snd_add, T_add, map_mul]
  ring

omit [NeZero r] [GradedAlgebra 𝒜] in
theorem cast_mem_reesBiPiece {p q : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s p) (h : p = q) : z ∈ reesBiPiece 𝒜 s q := h ▸ hz

/-- The component of degree `g`, on a weighted Rees algebra. -/
def compS (g : ZMod r × ℤ) : weightedReesAdjoin 𝒜 s →ₗ[k] weightedReesAdjoin 𝒜 s :=
  ((biComp 𝒜 g).comp (weightedReesAdjoin 𝒜 s).val.toLinearMap).codRestrict
    (Subalgebra.toSubmodule (weightedReesAdjoin 𝒜 s)) (fun z => biClosed_rees 𝒜 s z z.2 g)

theorem compS_coe (g : ZMod r × ℤ) (z : weightedReesAdjoin 𝒜 s) :
    ((compS 𝒜 s g z : weightedReesAdjoin 𝒜 s) : A[T;T⁻¹]) = biComp 𝒜 g z := rfl

theorem compS_mem (g : ZMod r × ℤ) (z : weightedReesAdjoin 𝒜 s) :
    compS 𝒜 s g z ∈ reesBiPiece 𝒜 s g := by
  obtain ⟨a, ha, e⟩ := biComp_mem 𝒜 g (z : A[T;T⁻¹])
  exact (mem_reesBiPiece 𝒜 s).mpr ⟨a, ha, e⟩

theorem compS_of_mem {g₀ : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s g₀) (g : ZMod r × ℤ) :
    compS 𝒜 s g z = if g = g₀ then z else 0 := by
  obtain ⟨a, ha, e⟩ := (mem_reesBiPiece 𝒜 s).mp hz
  apply Subtype.ext
  rw [compS_coe, e, biComp_of 𝒜 ha]
  split_ifs
  · exact e.symm
  · rfl

theorem compS_mul_of_mem {h : ZMod r × ℤ} {w : weightedReesAdjoin 𝒜 s}
    (hw : w ∈ reesBiPiece 𝒜 s h) (g : ZMod r × ℤ) (z : weightedReesAdjoin 𝒜 s) :
    compS 𝒜 s g (z * w) = compS 𝒜 s (g - h) z * w := by
  obtain ⟨a, ha, e⟩ := (mem_reesBiPiece 𝒜 s).mp hw
  apply Subtype.ext
  rw [compS_coe, Subalgebra.coe_mul, Subalgebra.coe_mul, compS_coe, e]
  exact biComp_mul 𝒜 ha h.2 g z

theorem exists_sum_compS (z : weightedReesAdjoin 𝒜 s) :
    ∃ F : Finset (ZMod r × ℤ), (∀ g, g ∉ F → compS 𝒜 s g z = 0) ∧ z = ∑ g ∈ F, compS 𝒜 s g z := by
  obtain ⟨F, hF0, hF⟩ := exists_sum_biComp 𝒜 (z : A[T;T⁻¹])
  refine ⟨F, fun g hg => Subtype.ext (hF0 g hg), Subtype.ext ?_⟩
  change (z : A[T;T⁻¹]) = (weightedReesAdjoin 𝒜 s).val (∑ g ∈ F, compS 𝒜 s g z)
  rw [map_sum]
  exact hF

/-! ### The homogeneous component of a derivation -/

section HomDer

variable (dd : Derivation k (weightedReesAdjoin 𝒜 s) (weightedReesAdjoin 𝒜 s)) (h : ZMod r × ℤ)

/-- The underlying function of `homDer`. -/
def homDerFun (z : weightedReesAdjoin 𝒜 s) : weightedReesAdjoin 𝒜 s :=
  ∑ᶠ g : ZMod r × ℤ, compS 𝒜 s (g + h) (dd (compS 𝒜 s g z))

theorem homDerFun_eq_sum (z : weightedReesAdjoin 𝒜 s) (F : Finset (ZMod r × ℤ))
    (hF : ∀ g, g ∉ F → compS 𝒜 s g z = 0) :
    homDerFun 𝒜 s dd h z = ∑ g ∈ F, compS 𝒜 s (g + h) (dd (compS 𝒜 s g z)) := by
  refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
  by_contra hgF
  exact Function.mem_support.mp hg (by simp only [hF g (by simpa using hgF), map_zero])

theorem homDerFun_of_mem {g : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s g) : homDerFun 𝒜 s dd h z = compS 𝒜 s (g + h) (dd z) := by
  classical
  rw [homDerFun_eq_sum 𝒜 s dd h z {g} (fun g' hg' => by
    have hne : g' ≠ g := by simpa using hg'
    simp [compS_of_mem 𝒜 s hz, hne]), Finset.sum_singleton, compS_of_mem 𝒜 s hz]
  simp

theorem homDerFun_add (x y : weightedReesAdjoin 𝒜 s) :
    homDerFun 𝒜 s dd h (x + y) = homDerFun 𝒜 s dd h x + homDerFun 𝒜 s dd h y := by
  classical
  obtain ⟨F, hF0, -⟩ := exists_sum_compS 𝒜 s x
  obtain ⟨F', hF0', -⟩ := exists_sum_compS 𝒜 s y
  have h1 : ∀ g, g ∉ F ∪ F' → compS 𝒜 s g x = 0 := fun g hg =>
    hF0 g fun h => hg (Finset.mem_union_left _ h)
  have h2 : ∀ g, g ∉ F ∪ F' → compS 𝒜 s g y = 0 := fun g hg =>
    hF0' g fun h => hg (Finset.mem_union_right _ h)
  rw [homDerFun_eq_sum 𝒜 s dd h x _ h1, homDerFun_eq_sum 𝒜 s dd h y _ h2,
    homDerFun_eq_sum 𝒜 s dd h (x + y) (F ∪ F') (fun g hg => by
      rw [map_add, h1 g hg, h2 g hg, add_zero]), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by simp only [map_add]

theorem homDerFun_smul (c : k) (x : weightedReesAdjoin 𝒜 s) :
    homDerFun 𝒜 s dd h (c • x) = c • homDerFun 𝒜 s dd h x := by
  obtain ⟨F, hF0, -⟩ := exists_sum_compS 𝒜 s x
  rw [homDerFun_eq_sum 𝒜 s dd h x _ hF0, homDerFun_eq_sum 𝒜 s dd h (c • x) F (fun g hg => by
    rw [map_smul, hF0 g hg, smul_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by
    rw [LinearMap.map_smul, Derivation.map_smul, LinearMap.map_smul]

/-- `homDerFun` as a linear map. -/
def homDerLin : weightedReesAdjoin 𝒜 s →ₗ[k] weightedReesAdjoin 𝒜 s where
  toFun := homDerFun 𝒜 s dd h
  map_add' := homDerFun_add 𝒜 s dd h
  map_smul' := homDerFun_smul 𝒜 s dd h

theorem homDerLin_mul_of_mem {g g' : ZMod r × ℤ} {u v : weightedReesAdjoin 𝒜 s}
    (hu : u ∈ reesBiPiece 𝒜 s g) (hv : v ∈ reesBiPiece 𝒜 s g') :
    homDerLin 𝒜 s dd h (u * v) = u • homDerLin 𝒜 s dd h v + v • homDerLin 𝒜 s dd h u := by
  change homDerFun 𝒜 s dd h (u * v) = u • homDerFun 𝒜 s dd h v + v • homDerFun 𝒜 s dd h u
  have e1 : compS 𝒜 s (g + g' + h) (u * dd v) = u * compS 𝒜 s (g' + h) (dd v) := by
    have hd : g + g' + h - g = g' + h := by abel
    rw [mul_comm, compS_mul_of_mem 𝒜 s hu, hd, mul_comm]
  have e2 : compS 𝒜 s (g + g' + h) (v * dd u) = v * compS 𝒜 s (g + h) (dd u) := by
    have hd : g + g' + h - g' = g + h := by abel
    rw [mul_comm, compS_mul_of_mem 𝒜 s hv, hd, mul_comm]
  rw [homDerFun_of_mem 𝒜 s dd h (mul_mem_reesBiPiece 𝒜 s hu hv), homDerFun_of_mem 𝒜 s dd h hu,
    homDerFun_of_mem 𝒜 s dd h hv, dd.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, e1, e2]

/-- The component of degree `h` of a derivation of a weighted Rees algebra. -/
def homDer : Derivation k (weightedReesAdjoin 𝒜 s) (weightedReesAdjoin 𝒜 s) :=
  Derivation.mk' (homDerLin 𝒜 s dd h) (fun a b => by
    classical
    obtain ⟨F, hF0, hF⟩ := exists_sum_compS 𝒜 s a
    obtain ⟨F', hF0', hF'⟩ := exists_sum_compS 𝒜 s b
    have e1 : homDerLin 𝒜 s dd h (a * b) =
        ∑ g ∈ F, ∑ g' ∈ F', homDerLin 𝒜 s dd h (compS 𝒜 s g a * compS 𝒜 s g' b) := by
      conv_lhs => rw [hF, hF', Finset.sum_mul_sum]
      simp only [map_sum]
    have e2 : homDerLin 𝒜 s dd h b = ∑ g' ∈ F', homDerLin 𝒜 s dd h (compS 𝒜 s g' b) := by
      conv_lhs => rw [hF']
      rw [map_sum]
    have e3 : homDerLin 𝒜 s dd h a = ∑ g ∈ F, homDerLin 𝒜 s dd h (compS 𝒜 s g a) := by
      conv_lhs => rw [hF]
      rw [map_sum]
    have t1 : ∑ g ∈ F, ∑ g' ∈ F', compS 𝒜 s g a • homDerLin 𝒜 s dd h (compS 𝒜 s g' b) =
        a • homDerLin 𝒜 s dd h b := by
      rw [e2]
      simp_rw [← Finset.smul_sum]
      rw [← Finset.sum_smul, ← hF]
    have t2 : ∑ g ∈ F, ∑ g' ∈ F', compS 𝒜 s g' b • homDerLin 𝒜 s dd h (compS 𝒜 s g a) =
        b • homDerLin 𝒜 s dd h a := by
      rw [e3]
      simp_rw [← Finset.sum_smul]
      rw [← Finset.smul_sum, ← hF']
    rw [e1]
    simp only [homDerLin_mul_of_mem 𝒜 s dd h (compS_mem 𝒜 s _ a) (compS_mem 𝒜 s _ b),
      Finset.sum_add_distrib]
    rw [t1, t2])

theorem homDer_of_mem {g : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s g) : homDer 𝒜 s dd h z = compS 𝒜 s (g + h) (dd z) :=
  homDerFun_of_mem 𝒜 s dd h hz

theorem homDer_mem {g : ZMod r × ℤ} {z : weightedReesAdjoin 𝒜 s}
    (hz : z ∈ reesBiPiece 𝒜 s g) : homDer 𝒜 s dd h z ∈ reesBiPiece 𝒜 s (g + h) := by
  rw [homDer_of_mem 𝒜 s dd h hz]
  exact compS_mem 𝒜 s _ _

end HomDer

end

end QHKernels.RationalOmega4

end
