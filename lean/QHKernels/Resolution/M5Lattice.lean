module

/-
Resolution/M5Lattice.lean — proofs for task T057 (milestone M5 of lean/PLAN-scheme-M.md), part 1:
the lattice statements of Spec/RouteCM5.lean (`StepLatticeFree`, `CyclicQuotientExists`,
`SubgroupsOfIndexFinite`), Fact G3 (`StabDegreesGenerated`) and Lemma 1 (`SemistableSubsetGood`).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RouteCM5
public import QHKernels.Resolution.StepBasic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

namespace QHKernels.RouteC

open DirectSum QHKernels.Spec

universe u v w

/-- Target for `Spec.StepLatticeFree`. -/
theorem stepLatticeFree : Spec.StepLatticeFree.{v} := by
  intro ι _ r ω hfree hfin
  let S : Submodule ℤ (ι × ℤ) := AddSubgroup.toIntSubmodule (stepLattice ω)
  let e₀ : S ≃+ stepLattice ω :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : S ≃ₗ[ℤ] stepLattice ω := e₀.toIntLinearEquiv
  have h1 : Module.Finite ℤ S := inferInstance
  have h2 : Module.Free ℤ S := inferInstance
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

/-- Target for `Spec.CyclicQuotientExists`. -/
theorem cyclicQuotientExists : Spec.CyclicQuotientExists.{v} := by
  intro ι _ N h0 h1
  have hfin : Finite (ι ⧸ N) := by
    have : N.FiniteIndex := ⟨h0⟩
    exact AddSubgroup.finite_quotient_of_finiteIndex
  obtain ⟨κ, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (ι ⧸ N)
  have hne : Nonempty κ := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    apply h1
    rw [AddSubgroup.index_eq_one, eq_top_iff]
    intro m _
    have h : e (QuotientAddGroup.mk m) = e 0 := Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff m).mp (e.injective h)
  obtain ⟨i⟩ := hne
  classical
  refine ⟨n i, ((DirectSum.component ℤ κ (fun i => ZMod (n i)) i).toAddMonoidHom.comp
    e.toAddMonoidHom).comp (QuotientAddGroup.mk' N), hn i, ?_, ?_⟩
  · intro z
    obtain ⟨q, hq⟩ := e.surjective (DirectSum.of (fun i => ZMod (n i)) i z)
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨m, ?_⟩
    change DirectSum.component ℤ κ (fun i => ZMod (n i)) i (e (QuotientAddGroup.mk m)) = z
    rw [hq]
    exact DirectSum.of_eq_same (β := fun i => ZMod (n i)) i z
  · intro m hm
    rw [AddMonoidHom.mem_ker]
    change DirectSum.component ℤ κ (fun i => ZMod (n i)) i (e (QuotientAddGroup.mk m)) = 0
    rw [(QuotientAddGroup.eq_zero_iff m).mpr hm, map_zero, map_zero]

/-- Target for `Spec.SubgroupsOfIndexFinite`. -/
theorem subgroupsOfIndexFinite : Spec.SubgroupsOfIndexFinite.{v} := by
  intro ι _ hfin n hn
  classical
  -- the finite quotient `ι / nι`
  let K : AddSubgroup ι := (nsmulAddMonoidHom (α := ι) n).range
  have hK : ∀ N : AddSubgroup ι, N.index = n → K ≤ N := by
    rintro N hN _ ⟨m, rfl⟩
    rw [← hN]
    exact AddSubgroup.nsmul_index_mem N m
  have hQ : Finite (ι ⧸ K) := by
    obtain ⟨s, hs⟩ := hfin.fg_top
    -- every class is a combination of the generators with coefficients in `{0, …, n − 1}`
    have hsurj : Function.Surjective fun c : s → Fin n =>
        (QuotientAddGroup.mk (∑ i : s, (c i : ℕ) • (i : ι)) : ι ⧸ K) := by
      intro q
      obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hm : m ∈ Submodule.span ℤ (s : Set ι) := by rw [hs]; trivial
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_finset' (R := ℤ)).mp hm
      have : NeZero n := ⟨hn⟩
      refine ⟨fun i => ⟨(c i % n).toNat, by
        have := Int.emod_lt_of_pos (c i) (by positivity : (0 : ℤ) < n)
        have := Int.emod_nonneg (c i) (by positivity : (n : ℤ) ≠ 0)
        omega⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      have key : -(∑ i : s, (((c i % n).toNat : ℕ)) • (i : ι)) + ∑ i : s, c i • (i : ι) =
          n • ∑ i : s, (c i / n) • (i : ι) := by
        rw [Finset.smul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ((c i % n).toNat : ℤ) = c i % n :=
          Int.toNat_of_nonneg (Int.emod_nonneg (c i) (by positivity : (n : ℤ) ≠ 0))
        rw [← natCast_zsmul, h1, ← sub_smul, ← natCast_zsmul, smul_smul]
        congr 1
        have := Int.emod_add_mul_ediv (c i) n
        linarith
      rw [key]
      exact ⟨_, rfl⟩
    exact Finite.of_surjective _ hsurj
  -- a subgroup of index `n` is determined by its image in the quotient
  refine Set.Finite.of_injOn (f := fun N : AddSubgroup ι => (QuotientAddGroup.mk '' (N : Set ι) :
    Set (ι ⧸ K))) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro N hN N' hN' hNN'
  have key : ∀ N N' : AddSubgroup ι, N.index = n → N'.index = n →
      (QuotientAddGroup.mk '' (N : Set ι) : Set (ι ⧸ K)) = QuotientAddGroup.mk '' (N' : Set ι) →
      N ≤ N' := by
    intro N N' _ hN' h m hm
    have : (QuotientAddGroup.mk m : ι ⧸ K) ∈ QuotientAddGroup.mk '' (N' : Set ι) :=
      h ▸ ⟨m, hm, rfl⟩
    obtain ⟨m', hm', e⟩ := this
    have h2 : -m' + m ∈ K := QuotientAddGroup.eq.mp e
    have h3 := add_mem hm' (hK N' hN' h2)
    rwa [add_neg_cancel_left] at h3
  exact le_antisymm (key N N' hN hN' hNN') (key N' N hN' hN hNN'.symm)

section Generated

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type v} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

/-- Target for `Spec.StabDegreesGenerated`. -/
theorem stabDegreesGenerated : Spec.StabDegreesGenerated.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ J x d hx hgen P hP
  classical
  -- every element is, modulo `P`, a sum of homogeneous elements of degrees in the monoid
  let S : AddSubmonoid ι := AddSubmonoid.closure {e | ∃ i, x i ∉ P ∧ d i = e}
  have key : ∀ a : A, ∀ m : ι, m ∉ S → (decompose 𝒜 a m : A) ∈ P := by
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by rw [hgen]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      intro m hm
      by_cases hmi : d i = m
      · subst hmi
        rw [decompose_of_mem_same 𝒜 (hx i)]
        by_contra hxi
        exact hm (AddSubmonoid.subset_closure ⟨i, hxi, rfl⟩)
      · rw [decompose_of_mem_ne 𝒜 (hx i) hmi]
        exact zero_mem _
    | algebraMap c =>
      intro m hm
      have hc : algebraMap k A c ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 c
      have hm0 : (0 : ι) ≠ m := fun h => hm (h ▸ zero_mem S)
      rw [decompose_of_mem_ne 𝒜 hc hm0]
      exact zero_mem _
    | add a b _ _ iha ihb =>
      intro m hm
      rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact add_mem (iha m hm) (ihb m hm)
    | mul a b _ _ iha ihb =>
      intro m hm
      rw [decompose_mul, DirectSum.coe_mul_apply]
      refine sum_mem fun ij hij => ?_
      have hsum : ij.1 + ij.2 = m := (Finset.mem_filter.mp hij).2
      by_cases h1 : ij.1 ∈ S
      · have h2 : ij.2 ∉ S := fun h2 => hm (hsum ▸ add_mem h1 h2)
        exact P.mul_mem_left _ (ihb _ h2)
      · exact P.mul_mem_right _ (iha _ h1)
  rintro m ⟨a, ha, haP⟩
  by_contra hm
  have := key a m hm
  rw [decompose_of_mem_same 𝒜 ha] at this
  exact haP this

/-- Target for `Spec.SemistableSubsetGood`. -/
theorem semistableSubsetGood : Spec.SemistableSubsetGood.{u, v, w} := by
  intro k _ A _ _ ι _ _ 𝒜 _ J x d hx hgen G Λ χ hpos hcert P hP hPh j f hj hf hfP
  by_contra hPG
  obtain ⟨lam, hlam, hle⟩ := hcert P hP hPh hPG
  have hmem := stabDegreesGenerated k A ι 𝒜 J x d hx hgen P hP (j • χ) ⟨f, hf, hfP⟩
  have hall : ∀ m ∈ AddSubmonoid.closure {e | ∃ i, x i ∉ P ∧ d i = e}, lam m ≤ 0 := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem m hm =>
      obtain ⟨i, hi, rfl⟩ := hm
      exact hle i hi
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_nonpos ha hb
  have h1 := hall _ hmem
  rw [map_nsmul, nsmul_eq_mul] at h1
  have h2 := hpos lam hlam
  have h3 : (0 : ℤ) < (j : ℤ) * lam χ := mul_pos (by exact_mod_cast hj) h2
  omega

end Generated

end QHKernels.RouteC

end
