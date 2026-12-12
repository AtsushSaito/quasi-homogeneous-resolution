module

/-
Resolution/Free.lean — proofs of the first three propositions of Spec/RouteCFree.lean (task T052 =
C05 of lean/PLAN-scheme-M.md): lemma L3 ("closed orbits") and homogeneous primes over the
degree-0 part.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Contents.
* `symLattice 𝒜 P`: for a prime `P`, the subgroup `F` of degrees `m` such that both `m` and `-m`
  are degrees of homogeneous elements outside `P`.
* `foldHom 𝒜 P : A →+* A ⧸ P`, `a ↦ Σ_{m ∈ F} (a_m mod P)`; it is a ring homomorphism, and its
  kernel `foldIdeal 𝒜 P` is a homogeneous prime containing `P` whose homogeneous elements
  outside it have degrees in `F`.  (The plan's Lemma 2 uses the same ideal; realising it as a
  kernel gives primality without any order on the grading group.)
* `stabMonoidNegMem`, `stabMonoidIsGroup`.
* `exists_homogeneous_prime_of_basis`: below any prime there is a homogeneous prime with the same
  homogeneous elements, for a grading group with a ℤ-basis.  The linear order needed by Mathlib's
  `Ideal.IsPrime.homogeneousCore` is put on the grading group inside the proof (lexicographic
  order on coordinates).
* `homogeneousPrimeOverGradeZero`.
-/
public import QHKernels.Spec.RouteCFree
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Order.Extension.Well
public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace QHKernels.RouteC

open DirectSum

universe u v w

section Fold

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  (P : Ideal A)

/-- The degrees `m` such that both `m` and `-m` are degrees of homogeneous elements outside the
prime `P`. -/
def symLattice (hP : P.IsPrime) : AddSubgroup ι where
  carrier := {m | (∃ a ∈ 𝒜 m, a ∉ P) ∧ ∃ c ∈ 𝒜 (-m), c ∉ P}
  zero_mem' := by
    have h1 : ∃ a ∈ 𝒜 (0 : ι), a ∉ P :=
      ⟨1, SetLike.GradedOne.one_mem, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)⟩
    refine ⟨h1, ?_⟩
    rw [neg_zero]
    exact h1
  add_mem' := by
    rintro x y ⟨⟨a, ha, haP⟩, c, hc, hcP⟩ ⟨⟨a', ha', haP'⟩, c', hc', hcP'⟩
    refine ⟨⟨a * a', SetLike.mul_mem_graded ha ha', fun h => (hP.mem_or_mem h).elim haP haP'⟩,
      c * c', ?_, fun h => (hP.mem_or_mem h).elim hcP hcP'⟩
    rw [neg_add]
    exact SetLike.mul_mem_graded hc hc'
  neg_mem' := by
    rintro x ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [neg_neg]
    exact h1

variable {𝒜 P}

theorem mem_symLattice {hP : P.IsPrime} {m : ι} :
    m ∈ symLattice 𝒜 P hP ↔ (∃ a ∈ 𝒜 m, a ∉ P) ∧ ∃ c ∈ 𝒜 (-m), c ∉ P := Iff.rfl

/-- If `i ∉ F`, `i + j ∈ F`, then the product of homogeneous elements of degrees `i`, `j` lies
in `P`. -/
theorem mul_mem_of_notMem_symLattice (hP : P.IsPrime) {i j : ι} {a b : A} (ha : a ∈ 𝒜 i)
    (hb : b ∈ 𝒜 j) (hi : i ∉ symLattice 𝒜 P hP) (hij : i + j ∈ symLattice 𝒜 P hP) :
    a * b ∈ P := by
  by_contra hab
  have haP : a ∉ P := fun h => hab (P.mul_mem_right _ h)
  have hbP : b ∉ P := fun h => hab (P.mul_mem_left _ h)
  obtain ⟨-, c, hc, hcP⟩ := hij
  refine hi ⟨⟨a, ha, haP⟩, b * c, ?_, fun h => (hP.mem_or_mem h).elim hbP hcP⟩
  have h := SetLike.mul_mem_graded hb hc
  have e : j + -(i + j) = -i := by abel
  rwa [e] at h

variable (𝒜 P)

open scoped Classical in
/-- The components of `foldHom`. -/
noncomputable def foldComponent (hP : P.IsPrime) (m : ι) : 𝒜 m →+ A ⧸ P :=
  if m ∈ symLattice 𝒜 P hP then
    (Ideal.Quotient.mk P).toAddMonoidHom.comp (𝒜 m).subtype.toAddMonoidHom
  else 0

theorem foldComponent_of_mem (hP : P.IsPrime) {m : ι} (hm : m ∈ symLattice 𝒜 P hP) (a : 𝒜 m) :
    foldComponent 𝒜 P hP m a = Ideal.Quotient.mk P (a : A) := by
  unfold foldComponent
  split_ifs
  rfl

theorem foldComponent_of_notMem (hP : P.IsPrime) {m : ι} (hm : m ∉ symLattice 𝒜 P hP)
    (a : 𝒜 m) : foldComponent 𝒜 P hP m a = 0 := by
  unfold foldComponent
  split_ifs
  rfl

theorem foldComponent_mul (hP : P.IsPrime) {i j : ι} (ai : 𝒜 i) (aj : 𝒜 j) (c : 𝒜 (i + j))
    (hmul : (c : A) = (ai : A) * (aj : A)) :
    foldComponent 𝒜 P hP (i + j) c =
      foldComponent 𝒜 P hP i ai * foldComponent 𝒜 P hP j aj := by
  by_cases hi : i ∈ symLattice 𝒜 P hP
  · by_cases hj : j ∈ symLattice 𝒜 P hP
    · rw [foldComponent_of_mem 𝒜 P hP hi, foldComponent_of_mem 𝒜 P hP hj,
        foldComponent_of_mem 𝒜 P hP (add_mem hi hj), hmul, map_mul]
    · rw [foldComponent_of_notMem 𝒜 P hP hj, mul_zero, foldComponent_of_notMem 𝒜 P hP
        (fun h => hj ((AddSubgroup.add_mem_cancel_left _ hi).1 h))]
  · rw [foldComponent_of_notMem 𝒜 P hP hi, zero_mul]
    by_cases hij : i + j ∈ symLattice 𝒜 P hP
    · rw [foldComponent_of_mem 𝒜 P hP hij, hmul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (mul_mem_of_notMem_symLattice hP ai.2 aj.2 hi hij)
    · exact foldComponent_of_notMem 𝒜 P hP hij _

/-- `a ↦ Σ_{m ∈ F} (a_m mod P)`, a ring homomorphism `A → A ⧸ P`. -/
noncomputable def foldHom (hP : P.IsPrime) : A →+* A ⧸ P :=
  (DirectSum.toSemiring (foldComponent 𝒜 P hP)
    (by
      rw [foldComponent_of_mem 𝒜 P hP (zero_mem _)]
      exact map_one _)
    (fun ai aj => foldComponent_mul 𝒜 P hP ai aj _ rfl)).comp (decomposeRingEquiv 𝒜).toRingHom

open scoped Classical in
theorem foldHom_of_mem (hP : P.IsPrime) {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    foldHom 𝒜 P hP a = if m ∈ symLattice 𝒜 P hP then Ideal.Quotient.mk P a else 0 := by
  lift a to 𝒜 m using ha
  rw [foldHom, RingHom.comp_apply]
  change DirectSum.toSemiring _ _ _ (decompose 𝒜 (a : A)) = _
  rw [decompose_coe, toSemiring_of]
  split_ifs with hm
  · exact foldComponent_of_mem 𝒜 P hP hm a
  · exact foldComponent_of_notMem 𝒜 P hP hm a

/-- The kernel of `foldHom`: the elements all of whose components of degree in `F` lie in `P`. -/
noncomputable def foldIdeal (hP : P.IsPrime) : Ideal A := RingHom.ker (foldHom 𝒜 P hP)

theorem foldIdeal_isPrime (hP : P.IsPrime) : (foldIdeal 𝒜 P hP).IsPrime := by
  have := hP
  exact RingHom.ker_isPrime (foldHom 𝒜 P hP)

variable {𝒜 P}

/-- A homogeneous element of degree `m` lies in `foldIdeal` iff `m ∉ F` or it lies in `P`. -/
theorem mem_foldIdeal_of_mem (hP : P.IsPrime) {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ foldIdeal 𝒜 P hP ↔ (m ∈ symLattice 𝒜 P hP → a ∈ P) := by
  classical
  rw [foldIdeal, RingHom.mem_ker, foldHom_of_mem 𝒜 P hP ha]
  split_ifs with hm
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h _ => h, fun h => h hm⟩
  · exact ⟨fun _ h => (hm h).elim, fun _ => rfl⟩

theorem le_foldIdeal (hP : P.IsPrime) (hPh : P.IsHomogeneous 𝒜) : P ≤ foldIdeal 𝒜 P hP := by
  classical
  intro x hx
  rw [← sum_support_decompose 𝒜 x]
  exact sum_mem fun i _ =>
    (mem_foldIdeal_of_mem hP (SetLike.coe_mem _)).2 fun _ => hPh i hx

theorem foldIdeal_isHomogeneous (hP : P.IsPrime) (hPh : P.IsHomogeneous 𝒜) :
    (foldIdeal 𝒜 P hP).IsHomogeneous 𝒜 := by
  classical
  intro m x hx
  rw [mem_foldIdeal_of_mem hP (SetLike.coe_mem _)]
  intro hm
  -- the part of `x` in the degrees of `F` lies in `P`
  set s := (decompose 𝒜 x).support.filter (· ∈ symLattice 𝒜 P hP) with hs
  have hy : ∑ i ∈ s, (decompose 𝒜 x i : A) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have hx' : foldHom 𝒜 P hP x = 0 := hx
    rw [← sum_support_decompose 𝒜 x, map_sum] at hx'
    rw [hs, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun i _ =>
      (foldHom_of_mem 𝒜 P hP (SetLike.coe_mem _)).symm).trans hx'
  have hym := hPh m hy
  rw [← GradedRing.proj_apply, map_sum] at hym
  have e : ∀ i ∈ s, GradedRing.proj 𝒜 m (decompose 𝒜 x i : A) =
      if i = m then (decompose 𝒜 x i : A) else 0 := by
    intro i _
    rw [GradedRing.proj_apply]
    split_ifs with him
    · subst him
      exact decompose_of_mem_same 𝒜 (SetLike.coe_mem _)
    · exact decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) him
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq'] at hym
  split_ifs at hym with hmem
  · exact hym
  · have h0 : decompose 𝒜 x m = 0 := by
      by_contra hne
      exact hmem (Finset.mem_filter.2 ⟨DFinsupp.mem_support_iff.2 hne, hm⟩)
    rw [h0]
    exact P.zero_mem

/-- The degrees of homogeneous elements outside `foldIdeal` lie in `F`. -/
theorem stabLattice_foldIdeal_le (hP : P.IsPrime) :
    Spec.stabLattice 𝒜 (foldIdeal 𝒜 P hP) ≤ symLattice 𝒜 P hP := by
  rw [Spec.stabLattice, AddSubgroup.closure_le]
  rintro m ⟨a, ha, haQ⟩
  by_contra hm
  exact haQ ((mem_foldIdeal_of_mem hP ha).2 fun h => (hm h).elim)

end Fold

/-- Target for `Spec.StabMonoidNegMem`. -/
theorem stabMonoidNegMem : Spec.StabMonoidNegMem.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ P hP hPh m hQ ⟨a, ha, haP⟩
  obtain ⟨n, hn, hnm⟩ := hQ _ (foldIdeal_isPrime 𝒜 P hP) (foldIdeal_isHomogeneous hP hPh)
    (le_foldIdeal hP hPh)
  obtain ⟨-, c, hc, hcP⟩ := stabLattice_foldIdeal_le hP hnm
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by lia⟩
  refine ⟨a ^ n * c, ?_, fun h => (hP.mem_or_mem h).elim (fun h' => haP (hP.mem_of_pow_mem _ h'))
    hcP⟩
  have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded n ha) hc
  have e : n • m + -((n + 1) • m) = -m := by
    rw [succ_nsmul]
    abel
  rwa [e] at h

/-- Target for `Spec.StabMonoidIsGroup`. -/
theorem stabMonoidIsGroup : Spec.StabMonoidIsGroup.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ hfin P hP hPh m hm
  refine stabMonoidNegMem k A ι 𝒜 P hP hPh m (fun Q hQ hQh _ => ?_) hm
  obtain ⟨n, hn, -, hnm⟩ :=
    AddSubgroup.exists_nsmul_mem_of_index_ne_zero (hfin Q hQ hQh).index_ne_zero m
  exact ⟨n, hn, hnm⟩

section Core

/-- Below a prime there is a homogeneous prime with the same homogeneous elements, when the
grading type is linearly ordered (Mathlib's homogeneous core). -/
theorem exists_homogeneous_prime_of_linearOrder {A ι σ : Type*} [CommRing A] [AddCommGroup ι]
    [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : ι → σ) [GradedRing 𝒜] (P' : Ideal A) (hP' : P'.IsPrime) :
    ∃ P : Ideal A, P.IsPrime ∧ P.IsHomogeneous 𝒜 ∧ P ≤ P' ∧
      ∀ (m : ι), ∀ a ∈ 𝒜 m, a ∈ P' → a ∈ P :=
  ⟨_, hP'.homogeneousCore, (P'.homogeneousCore 𝒜).isHomogeneous,
    Ideal.toIdeal_homogeneousCore_le 𝒜 P',
    fun m _ ha ha' => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m, ha⟩ ha'⟩

/-- The same for a grading group with a ℤ-basis and no order: the lexicographic order on
coordinates is used inside the proof only. -/
theorem exists_homogeneous_prime_of_basis {A ι σ κ : Type*} [CommRing A] [AddCommGroup ι]
    [inst : DecidableEq ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    (b : Module.Basis κ ℤ ι) (P' : Ideal A) (hP' : P'.IsPrime) :
    ∃ P : Ideal A, P.IsPrime ∧ P.IsHomogeneous 𝒜 ∧ P ≤ P' ∧
      ∀ (m : ι), ∀ a ∈ 𝒜 m, a ∈ P' → a ∈ P := by
  classical
  let _ : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  let f : ι → Lex (κ →₀ ℤ) := fun m => toLex (b.repr m)
  have hf : Function.Injective f := fun x y h => b.repr.injective (toLex.injective h)
  let lo : LinearOrder ι := LinearOrder.lift' f hf
  have : IsOrderedCancelAddMonoid ι :=
    Function.Injective.isOrderedCancelAddMonoid f (fun x y => by simp [f]) Iff.rfl
  obtain rfl : inst = lo.toDecidableEq := Subsingleton.elim _ _
  exact exists_homogeneous_prime_of_linearOrder 𝒜 P' hP'

end Core

/-- Target for `Spec.HomogeneousPrimeOverGradeZero`. -/
theorem homogeneousPrimeOverGradeZero : Spec.HomogeneousPrimeOverGradeZero.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ κ b I hI
  let J : Ideal A := I.map (algebraMap (SetLike.GradeZero.subalgebra 𝒜) A)
  -- the degree-0 component of an element of `J`, even after multiplication, lies in `I`
  have key : ∀ x ∈ J, ∀ f : A, ∃ t ∈ I, (t : A) = (decompose 𝒜 (f * x) 0 : A) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      intro f
      have hg0 : (g : A) ∈ 𝒜 0 := g.2
      have e := coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) (a := f) hg0
      rw [add_zero] at e
      exact ⟨⟨(decompose 𝒜 f 0 : A), SetLike.coe_mem _⟩ * g, I.mul_mem_left _ hg, e.symm⟩
    | zero =>
      intro f
      exact ⟨0, I.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      intro f
      obtain ⟨t, ht, e⟩ := hx f
      obtain ⟨t', ht', e'⟩ := hy f
      refine ⟨t + t', I.add_mem ht ht', ?_⟩
      rw [mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, ← e, ← e']
      rfl
    | smul a x _ hx =>
      intro f
      obtain ⟨t, ht, e⟩ := hx (f * a)
      exact ⟨t, ht, by rw [e, smul_eq_mul, mul_assoc]⟩
  have hJ : J ≠ ⊤ := by
    intro hJ
    obtain ⟨t, ht, e⟩ := key 1 (hJ ▸ Submodule.mem_top) 1
    rw [mul_one, decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at e
    have ht1 : t = 1 := Subtype.ext e
    exact hI ((Ideal.eq_top_iff_one I).2 (ht1 ▸ ht))
  obtain ⟨P', hP'max, hJP'⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨P, hP, hPh, -, hmem⟩ := exists_homogeneous_prime_of_basis 𝒜 b P' hP'max.isPrime
  exact ⟨P, hP, hPh, fun x hx => hmem 0 _ x.2 (hJP' (Ideal.mem_map_of_mem _ hx))⟩

end QHKernels.RouteC

end
