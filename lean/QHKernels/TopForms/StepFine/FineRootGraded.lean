module

/-
TopForms/StepFine/FineRootGraded.lean — the grading by `ι × ℤ` of `A[T;T⁻¹]` (for an `ι`-graded
algebra `A`) and of the weighted Rees algebras `weightedReesAdjoin (stepCoarse 𝒜 ω) s` of the
`ZMod r`-grading induced by `ω : ι →+ ZMod r` (pieces `Spec.reesFinePiece`), and the homogeneous
component of a derivation; for Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md with
the degrees in `ι × ℤ` (`Spec.ReesRootTopFormFine`).  Generalisation of
TopForms/StepRoot/StepRootGraded.lean (the case `ι = ZMod r`, `ω = id`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `stepCoarseGradedAlgebra`: `stepCoarse 𝒜 ω` is a grading (a `def`; use as a local instance).
* `fineBiComp 𝒜 g z`: the component of `z` of degree `g = (m, n)`, `C (proj_m (coeff_n z)) * T^n`.
* `fineBiClosed_rees`: the weighted Rees algebras are closed under `fineBiComp`.
* `mem_reesFinePiece`, `mul_mem_reesFinePiece`, `one_mem_reesFinePiece`, `fineComp`,
  `fineComp_mem`, `fineComp_of_mem`, `exists_sum_fineComp`: the pieces of a weighted Rees algebra.
* `fineHomDer ∂ h`: the component of degree `h` of a derivation `∂` of a weighted Rees algebra; it
  is a derivation and maps the piece of degree `g` into the piece of degree `g + h`.
* `reesFineSubmodule`, `reesFineGradedAlgebra`: the pieces as a `GradedAlgebra`.
-/
public import QHKernels.Spec.RationalOmega5Step
public import QHKernels.TopForms.StepRoot.StepRootGraded
public import QHKernels.Resolution.M5Bridge

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

noncomputable section

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} (ω : ι →+ ZMod r)

/-- `stepCoarse 𝒜 ω` is a grading (`coarsePiece.gradedAlgebra`). -/
abbrev stepCoarseGradedAlgebra : GradedAlgebra (stepCoarse 𝒜 ω) :=
  coarsePiece.gradedAlgebra 𝒜 ω

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem mem_stepCoarse_of_mem {m : ι} {c : ZMod r} (hc : ω m = c) {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ stepCoarse 𝒜 ω c :=
  le_iSup (fun m : {m : ι // ω m = c} => 𝒜 m) ⟨m, hc⟩ ha

theorem proj_mul_of_mem_right' {d : ι} {f : A} (hf : f ∈ 𝒜 d) (c : ι) (t : A) :
    GradedAlgebra.proj 𝒜 c (t * f) = GradedAlgebra.proj 𝒜 (c - d) t * f := by
  induction t using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous e m =>
    rw [proj_of_mem 𝒜 m.2, proj_of_mem 𝒜 (SetLike.GradedMul.mul_mem m.2 hf)]
    by_cases h : e + d = c
    · have h' : e = c - d := by rw [← h]; abel
      simp [h']
    · have h' : ¬ e = c - d := fun h' => h (by rw [h']; abel)
      simp [h, h']
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]

/-- The component of degree `g = (m, n)`. -/
def fineBiComp (g : ι × ℤ) : A[T;T⁻¹] →ₗ[k] A[T;T⁻¹] where
  toFun z := AddMonoidAlgebra.single g.2 (GradedAlgebra.proj 𝒜 g.1 (z.coeff g.2))
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, AddMonoidAlgebra.single_add]
  map_smul' c x := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul, RingHom.id_apply,
      AddMonoidAlgebra.smul_single]

theorem fineBiComp_apply (g : ι × ℤ) (z : A[T;T⁻¹]) :
    fineBiComp 𝒜 g z = C (GradedAlgebra.proj 𝒜 g.1 (z.coeff g.2)) * T g.2 := by
  rw [← single_eq_C_mul_T]; rfl

theorem fineBiComp_of {c : ι} {a : A} (ha : a ∈ 𝒜 c) (m : ℤ) (g : ι × ℤ) :
    fineBiComp 𝒜 g (C a * T m) = if g = (c, m) then C a * T m else 0 := by
  rw [fineBiComp_apply, coeff_C_mul_T']
  by_cases hg : g = (c, m)
  · subst hg
    simp [proj_of_mem 𝒜 ha]
  · by_cases h2 : m = g.2
    · have h1 : c ≠ g.1 := fun h1 => hg (Prod.ext h1.symm h2.symm)
      have hg' : g ≠ (c, g.2) := fun h => h1 (by rw [h])
      simp [h2, hg', proj_of_mem 𝒜 ha, h1]
    · simp [h2, hg]

theorem fineBiComp_mul {c : ι} {a : A} (ha : a ∈ 𝒜 c) (m : ℤ) (g : ι × ℤ)
    (z : A[T;T⁻¹]) :
    fineBiComp 𝒜 g (z * (C a * T m)) = fineBiComp 𝒜 (g - (c, m)) z * (C a * T m) := by
  rw [← single_eq_C_mul_T]
  change AddMonoidAlgebra.single g.2 (GradedAlgebra.proj 𝒜 g.1
      ((z * AddMonoidAlgebra.single m a).coeff g.2)) =
    AddMonoidAlgebra.single (g - (c, m)).2 (GradedAlgebra.proj 𝒜 (g - (c, m)).1
      (z.coeff (g - (c, m)).2)) * AddMonoidAlgebra.single m a
  rw [AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.single_mul_single,
    proj_mul_of_mem_right' 𝒜 ha, Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_eq_add_neg g.2 m]

theorem fineBiComp_mem (g : ι × ℤ) (z : A[T;T⁻¹]) :
    ∃ a ∈ 𝒜 g.1, fineBiComp 𝒜 g z = C a * T g.2 :=
  ⟨_, by rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _, fineBiComp_apply 𝒜 g z⟩

theorem exists_sum_fineBiComp (z : A[T;T⁻¹]) :
    ∃ F : Finset (ι × ℤ), (∀ g, g ∉ F → fineBiComp 𝒜 g z = 0) ∧
      z = ∑ g ∈ F, fineBiComp 𝒜 g z := by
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
    refine ⟨(DirectSum.decompose 𝒜 a).support ×ˢ {n}, fun g hg => ?_, ?_⟩
    · rw [fineBiComp_apply, coeff_C_mul_T']
      by_cases hn : n = g.2
      · have h0 : GradedAlgebra.proj 𝒜 g.1 a = 0 := by
          rw [GradedAlgebra.proj_apply]
          by_contra hne
          exact hg (Finset.mem_product.mpr ⟨by
            rw [DFinsupp.mem_support_toFun]
            exact fun h => hne (by rw [h]; rfl), by simp [hn]⟩)
        simp [hn, h0]
      · simp [hn]
    · rw [Finset.sum_product]
      simp only [Finset.sum_singleton, fineBiComp_apply, coeff_C_mul_T', ite_true]
      rw [← Finset.sum_mul, ← map_sum]
      congr 2
      simp only [GradedAlgebra.proj_apply]
      exact (DirectSum.sum_support_decompose 𝒜 a).symm

/-- A subalgebra closed under the fine homogeneous components. -/
def FineBiClosed (S : Subalgebra k A[T;T⁻¹]) : Prop := ∀ z ∈ S, ∀ g, fineBiComp 𝒜 g z ∈ S

theorem fineBiClosed_rees (s : ℕ) :
    FineBiClosed 𝒜 (weightedReesAdjoin (stepCoarse 𝒜 ω) s) := by
  classical
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    intro g
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · have e : (T (-(s : ℤ)) : A[T;T⁻¹]) = C 1 * T (-(s : ℤ)) := by rw [map_one, one_mul]
      rw [e, fineBiComp_of 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)]
      split_ifs
      · rw [← e]; exact T_mem_rees (stepCoarse 𝒜 ω) s
      · exact zero_mem _
    · refine Submodule.iSup_induction (fun m : {m : ι // ω m = c} => 𝒜 m)
        (motive := fun a => fineBiComp 𝒜 g (C a * T (c.val : ℤ)) ∈
          weightedReesAdjoin (stepCoarse 𝒜 ω) s) ha (fun m a ha => ?_) ?_ (fun a b ha hb => ?_)
      · rw [fineBiComp_of 𝒜 ha]
        split_ifs
        · exact C_mul_T_mem_rees (stepCoarse 𝒜 ω) s (mem_stepCoarse_of_mem 𝒜 ω m.2 ha)
        · exact zero_mem _
      · simp
      · rw [map_add, add_mul, map_add]
        exact add_mem ha hb
  | algebraMap t =>
    intro g
    have e : algebraMap k A[T;T⁻¹] t = C (algebraMap k A t) * T 0 := by
      rw [T_zero, mul_one]; rfl
    have h0 : algebraMap k A t ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ t SetLike.GradedOne.one_mem
    rw [e, fineBiComp_of 𝒜 h0]
    split_ifs
    · rw [← e]; exact Subalgebra.algebraMap_mem _ t
    · exact zero_mem _
  | add x y _ _ hx hy =>
    intro g
    rw [map_add]
    exact add_mem (hx g) (hy g)
  | mul x y _ _ hx hy =>
    intro g
    obtain ⟨F, -, hF⟩ := exists_sum_fineBiComp 𝒜 y
    rw [hF, Finset.mul_sum, map_sum]
    refine sum_mem fun h _ => ?_
    obtain ⟨a, ha, e⟩ := fineBiComp_mem 𝒜 h y
    have e2 := fineBiComp_mul 𝒜 ha h.2 g x
    rw [← e] at e2
    rw [e2]
    exact mul_mem (hx _) (hy h)

/-! ### The pieces of a weighted Rees algebra -/

variable (s : ℕ)

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem mem_reesFinePiece {p : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s} :
    z ∈ reesFinePiece 𝒜 ω s p ↔ ∃ a ∈ 𝒜 p.1, (z : A[T;T⁻¹]) = C a * T p.2 := by
  constructor
  · intro hz
    refine AddSubgroup.closure_induction (p := fun (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) _ => ∃ a ∈ 𝒜 p.1,
      (z : A[T;T⁻¹]) = C a * T p.2) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨a, ha, e⟩; exact ⟨a, ha, e⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y _ _ ⟨a, ha, e⟩ ⟨b, hb, e'⟩
      exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, e, e', map_add, add_mul]⟩
    · rintro x _ ⟨a, ha, e⟩
      exact ⟨-a, neg_mem ha, by rw [Subalgebra.coe_neg, e, map_neg, neg_mul]⟩
  · rintro ⟨a, ha, e⟩
    exact AddSubgroup.subset_closure ⟨a, ha, e⟩

theorem mul_mem_reesFinePiece {p q : ι × ℤ} {z w : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s p) (hw : w ∈ reesFinePiece 𝒜 ω s q) :
    z * w ∈ reesFinePiece 𝒜 ω s (p + q) := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω s).mp hz
  obtain ⟨b, hb, e'⟩ := (mem_reesFinePiece 𝒜 ω s).mp hw
  refine (mem_reesFinePiece 𝒜 ω s).mpr ⟨a * b, SetLike.mul_mem_graded ha hb, ?_⟩
  rw [Subalgebra.coe_mul, e, e', Prod.snd_add, T_add, map_mul]
  ring

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem cast_mem_reesFinePiece {p q : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s p) (h : p = q) : z ∈ reesFinePiece 𝒜 ω s q := h ▸ hz

/-- The component of degree `g`, on a weighted Rees algebra. -/
def fineComp (g : ι × ℤ) : weightedReesAdjoin (stepCoarse 𝒜 ω) s →ₗ[k] weightedReesAdjoin (stepCoarse 𝒜 ω) s :=
  ((fineBiComp 𝒜 g).comp (weightedReesAdjoin (stepCoarse 𝒜 ω) s).val.toLinearMap).codRestrict
    (Subalgebra.toSubmodule (weightedReesAdjoin (stepCoarse 𝒜 ω) s)) (fun z => fineBiClosed_rees 𝒜 ω s z z.2 g)

theorem fineComp_coe (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    ((fineComp 𝒜 ω s g z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) : A[T;T⁻¹]) = fineBiComp 𝒜 g z := rfl

theorem fineComp_mem (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    fineComp 𝒜 ω s g z ∈ reesFinePiece 𝒜 ω s g := by
  obtain ⟨a, ha, e⟩ := fineBiComp_mem 𝒜 g (z : A[T;T⁻¹])
  exact (mem_reesFinePiece 𝒜 ω s).mpr ⟨a, ha, e⟩

theorem fineComp_of_mem {g₀ : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s g₀) (g : ι × ℤ) :
    fineComp 𝒜 ω s g z = if g = g₀ then z else 0 := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω s).mp hz
  apply Subtype.ext
  rw [fineComp_coe, e, fineBiComp_of 𝒜 ha]
  split_ifs
  · exact e.symm
  · rfl

theorem fineComp_mul_of_mem {h : ι × ℤ} {w : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hw : w ∈ reesFinePiece 𝒜 ω s h) (g : ι × ℤ) (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    fineComp 𝒜 ω s g (z * w) = fineComp 𝒜 ω s (g - h) z * w := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω s).mp hw
  apply Subtype.ext
  rw [fineComp_coe, Subalgebra.coe_mul, Subalgebra.coe_mul, fineComp_coe, e]
  exact fineBiComp_mul 𝒜 ha h.2 g z

theorem exists_sum_fineComp (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    ∃ F : Finset (ι × ℤ), (∀ g, g ∉ F → fineComp 𝒜 ω s g z = 0) ∧ z = ∑ g ∈ F, fineComp 𝒜 ω s g z := by
  obtain ⟨F, hF0, hF⟩ := exists_sum_fineBiComp 𝒜 (z : A[T;T⁻¹])
  refine ⟨F, fun g hg => Subtype.ext (hF0 g hg), Subtype.ext ?_⟩
  change (z : A[T;T⁻¹]) = (weightedReesAdjoin (stepCoarse 𝒜 ω) s).val (∑ g ∈ F, fineComp 𝒜 ω s g z)
  rw [map_sum]
  exact hF

theorem one_mem_reesFinePiece :
    (1 : weightedReesAdjoin (stepCoarse 𝒜 ω) s) ∈ reesFinePiece 𝒜 ω s (0, 0) :=
  (mem_reesFinePiece 𝒜 ω s).mpr ⟨1, SetLike.GradedOne.one_mem, by
    rw [map_one, one_mul, T_zero]; rfl⟩

/-! ### The pieces as a graded algebra -/

section Graded

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem smul_mem_reesFinePiece (c : k) {p : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s p) : c • z ∈ reesFinePiece 𝒜 ω s p := by
  obtain ⟨a, ha, e⟩ := (mem_reesFinePiece 𝒜 ω s).mp hz
  refine (mem_reesFinePiece 𝒜 ω s).mpr ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
  rw [Subalgebra.coe_smul, e, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
    AddMonoidAlgebra.smul_single]

/-- `reesFinePiece 𝒜 ω s p` as a `k`-submodule. -/
def reesFineSubmodule (p : ι × ℤ) : Submodule k (weightedReesAdjoin (stepCoarse 𝒜 ω) s) :=
  { reesFinePiece 𝒜 ω s p with
    smul_mem' := fun c _ hz => smul_mem_reesFinePiece 𝒜 ω s c hz }

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem reesFineSubmodule_toAddSubgroup (p : ι × ℤ) :
    (reesFineSubmodule 𝒜 ω s p).toAddSubgroup = reesFinePiece 𝒜 ω s p := rfl

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
theorem mem_reesFineSubmodule {p : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s} :
    z ∈ reesFineSubmodule 𝒜 ω s p ↔ z ∈ reesFinePiece 𝒜 ω s p := Iff.rfl

theorem fineComp_coeLinearMap (x : DirectSum (ι × ℤ) fun p => reesFineSubmodule 𝒜 ω s p)
    (g : ι × ℤ) :
    fineComp 𝒜 ω s g (DirectSum.coeLinearMap (reesFineSubmodule 𝒜 ω s) x) = (x g : _) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [DirectSum.coeLinearMap_of, fineComp_of_mem 𝒜 ω s y.2, DirectSum.coe_of_apply]
    by_cases h : g = i
    · simp [h]
    · have h' : ¬ i = g := fun e => h e.symm
      simp [h, h']
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, Submodule.coe_add]

theorem reesFine_isInternal : DirectSum.IsInternal (reesFineSubmodule 𝒜 ω s) := by
  classical
  constructor
  · intro x y hxy
    refine DFinsupp.ext fun g => Subtype.ext ?_
    rw [← fineComp_coeLinearMap, ← fineComp_coeLinearMap]
    exact congrArg (fineComp 𝒜 ω s g) hxy
  · intro z
    obtain ⟨F, -, hF⟩ := exists_sum_fineComp 𝒜 ω s z
    refine ⟨∑ g ∈ F, DirectSum.of (fun p => reesFineSubmodule 𝒜 ω s p) g
      ⟨fineComp 𝒜 ω s g z, fineComp_mem 𝒜 ω s g z⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [hF]
    exact Finset.sum_congr rfl fun g _ => DirectSum.coeAddMonoidHom_of _ _ _

/-- The weighted Rees algebra is graded by `ι × ℤ` with the pieces `reesFinePiece`. -/
abbrev reesFineGradedAlgebra : GradedAlgebra (reesFineSubmodule 𝒜 ω s) :=
  { one_mem := one_mem_reesFinePiece 𝒜 ω s
    mul_mem := fun _ _ _ _ hz hw => mul_mem_reesFinePiece 𝒜 ω s hz hw
    toDecomposition := (reesFine_isInternal 𝒜 ω s).chooseDecomposition }

end Graded

/-! ### The homogeneous component of a derivation -/

section HomDer

variable (dd : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) s) (weightedReesAdjoin (stepCoarse 𝒜 ω) s)) (h : ι × ℤ)

/-- The underlying function of `fineHomDer`. -/
def fineHomDerFun (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) : weightedReesAdjoin (stepCoarse 𝒜 ω) s :=
  ∑ᶠ g : ι × ℤ, fineComp 𝒜 ω s (g + h) (dd (fineComp 𝒜 ω s g z))

theorem fineHomDerFun_eq_sum (z : weightedReesAdjoin (stepCoarse 𝒜 ω) s) (F : Finset (ι × ℤ))
    (hF : ∀ g, g ∉ F → fineComp 𝒜 ω s g z = 0) :
    fineHomDerFun 𝒜 ω s dd h z = ∑ g ∈ F, fineComp 𝒜 ω s (g + h) (dd (fineComp 𝒜 ω s g z)) := by
  refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
  by_contra hgF
  exact Function.mem_support.mp hg (by simp only [hF g (by simpa using hgF), map_zero])

theorem fineHomDerFun_of_mem {g : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s g) : fineHomDerFun 𝒜 ω s dd h z = fineComp 𝒜 ω s (g + h) (dd z) := by
  classical
  rw [fineHomDerFun_eq_sum 𝒜 ω s dd h z {g} (fun g' hg' => by
    have hne : g' ≠ g := by simpa using hg'
    simp [fineComp_of_mem 𝒜 ω s hz, hne]), Finset.sum_singleton, fineComp_of_mem 𝒜 ω s hz]
  simp

theorem fineHomDerFun_add (x y : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    fineHomDerFun 𝒜 ω s dd h (x + y) = fineHomDerFun 𝒜 ω s dd h x + fineHomDerFun 𝒜 ω s dd h y := by
  classical
  obtain ⟨F, hF0, -⟩ := exists_sum_fineComp 𝒜 ω s x
  obtain ⟨F', hF0', -⟩ := exists_sum_fineComp 𝒜 ω s y
  have h1 : ∀ g, g ∉ F ∪ F' → fineComp 𝒜 ω s g x = 0 := fun g hg =>
    hF0 g fun h => hg (Finset.mem_union_left _ h)
  have h2 : ∀ g, g ∉ F ∪ F' → fineComp 𝒜 ω s g y = 0 := fun g hg =>
    hF0' g fun h => hg (Finset.mem_union_right _ h)
  rw [fineHomDerFun_eq_sum 𝒜 ω s dd h x _ h1, fineHomDerFun_eq_sum 𝒜 ω s dd h y _ h2,
    fineHomDerFun_eq_sum 𝒜 ω s dd h (x + y) (F ∪ F') (fun g hg => by
      rw [map_add, h1 g hg, h2 g hg, add_zero]), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by simp only [map_add]

theorem fineHomDerFun_smul (c : k) (x : weightedReesAdjoin (stepCoarse 𝒜 ω) s) :
    fineHomDerFun 𝒜 ω s dd h (c • x) = c • fineHomDerFun 𝒜 ω s dd h x := by
  obtain ⟨F, hF0, -⟩ := exists_sum_fineComp 𝒜 ω s x
  rw [fineHomDerFun_eq_sum 𝒜 ω s dd h x _ hF0, fineHomDerFun_eq_sum 𝒜 ω s dd h (c • x) F (fun g hg => by
    rw [map_smul, hF0 g hg, smul_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by
    rw [LinearMap.map_smul, Derivation.map_smul, LinearMap.map_smul]

/-- `fineHomDerFun` as a linear map. -/
def fineHomDerLin : weightedReesAdjoin (stepCoarse 𝒜 ω) s →ₗ[k] weightedReesAdjoin (stepCoarse 𝒜 ω) s where
  toFun := fineHomDerFun 𝒜 ω s dd h
  map_add' := fineHomDerFun_add 𝒜 ω s dd h
  map_smul' := fineHomDerFun_smul 𝒜 ω s dd h

theorem fineHomDerLin_mul_of_mem {g g' : ι × ℤ} {u v : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hu : u ∈ reesFinePiece 𝒜 ω s g) (hv : v ∈ reesFinePiece 𝒜 ω s g') :
    fineHomDerLin 𝒜 ω s dd h (u * v) = u • fineHomDerLin 𝒜 ω s dd h v + v • fineHomDerLin 𝒜 ω s dd h u := by
  change fineHomDerFun 𝒜 ω s dd h (u * v) = u • fineHomDerFun 𝒜 ω s dd h v + v • fineHomDerFun 𝒜 ω s dd h u
  have e1 : fineComp 𝒜 ω s (g + g' + h) (u * dd v) = u * fineComp 𝒜 ω s (g' + h) (dd v) := by
    have hd : g + g' + h - g = g' + h := by abel
    rw [mul_comm, fineComp_mul_of_mem 𝒜 ω s hu, hd, mul_comm]
  have e2 : fineComp 𝒜 ω s (g + g' + h) (v * dd u) = v * fineComp 𝒜 ω s (g + h) (dd u) := by
    have hd : g + g' + h - g' = g + h := by abel
    rw [mul_comm, fineComp_mul_of_mem 𝒜 ω s hv, hd, mul_comm]
  rw [fineHomDerFun_of_mem 𝒜 ω s dd h (mul_mem_reesFinePiece 𝒜 ω s hu hv), fineHomDerFun_of_mem 𝒜 ω s dd h hu,
    fineHomDerFun_of_mem 𝒜 ω s dd h hv, dd.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, e1, e2]

/-- The component of degree `h` of a derivation of a weighted Rees algebra. -/
def fineHomDer : Derivation k (weightedReesAdjoin (stepCoarse 𝒜 ω) s) (weightedReesAdjoin (stepCoarse 𝒜 ω) s) :=
  Derivation.mk' (fineHomDerLin 𝒜 ω s dd h) (fun a b => by
    classical
    obtain ⟨F, hF0, hF⟩ := exists_sum_fineComp 𝒜 ω s a
    obtain ⟨F', hF0', hF'⟩ := exists_sum_fineComp 𝒜 ω s b
    have e1 : fineHomDerLin 𝒜 ω s dd h (a * b) =
        ∑ g ∈ F, ∑ g' ∈ F', fineHomDerLin 𝒜 ω s dd h (fineComp 𝒜 ω s g a * fineComp 𝒜 ω s g' b) := by
      conv_lhs => rw [hF, hF', Finset.sum_mul_sum]
      simp only [map_sum]
    have e2 : fineHomDerLin 𝒜 ω s dd h b = ∑ g' ∈ F', fineHomDerLin 𝒜 ω s dd h (fineComp 𝒜 ω s g' b) := by
      conv_lhs => rw [hF']
      rw [map_sum]
    have e3 : fineHomDerLin 𝒜 ω s dd h a = ∑ g ∈ F, fineHomDerLin 𝒜 ω s dd h (fineComp 𝒜 ω s g a) := by
      conv_lhs => rw [hF]
      rw [map_sum]
    have t1 : ∑ g ∈ F, ∑ g' ∈ F', fineComp 𝒜 ω s g a • fineHomDerLin 𝒜 ω s dd h (fineComp 𝒜 ω s g' b) =
        a • fineHomDerLin 𝒜 ω s dd h b := by
      rw [e2]
      simp_rw [← Finset.smul_sum]
      rw [← Finset.sum_smul, ← hF]
    have t2 : ∑ g ∈ F, ∑ g' ∈ F', fineComp 𝒜 ω s g' b • fineHomDerLin 𝒜 ω s dd h (fineComp 𝒜 ω s g a) =
        b • fineHomDerLin 𝒜 ω s dd h a := by
      rw [e3]
      simp_rw [← Finset.sum_smul]
      rw [← Finset.smul_sum, ← hF']
    rw [e1]
    simp only [fineHomDerLin_mul_of_mem 𝒜 ω s dd h (fineComp_mem 𝒜 ω s _ a) (fineComp_mem 𝒜 ω s _ b),
      Finset.sum_add_distrib]
    rw [t1, t2])

theorem fineHomDer_of_mem {g : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s g) : fineHomDer 𝒜 ω s dd h z = fineComp 𝒜 ω s (g + h) (dd z) :=
  fineHomDerFun_of_mem 𝒜 ω s dd h hz

theorem fineHomDer_mem {g : ι × ℤ} {z : weightedReesAdjoin (stepCoarse 𝒜 ω) s}
    (hz : z ∈ reesFinePiece 𝒜 ω s g) : fineHomDer 𝒜 ω s dd h z ∈ reesFinePiece 𝒜 ω s (g + h) := by
  rw [fineHomDer_of_mem 𝒜 ω s dd h hz]
  exact fineComp_mem 𝒜 ω s _ _

end HomDer

end

end QHKernels.RationalOmega5

end
