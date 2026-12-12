module

/-
OmegaDuality/Minor.lean — linear algebra for the residue map of a complete intersection.
`N` a module presented as `π : Rⁿ → N` with kernel spanned by `c` vectors `v`; `n ≃ α ⊕ Fin D`.
The alternating map `w ↦ det (v ; w)` descends to `ρ : ⋀^D N → R`; for every `φ : Fin D → n` the
"bordered minor" `Δ_φ = det (v ; e_{φ 0}, …, e_{φ (D-1)})` multiplies `N` into the span of the
`π e_{φ j}`, hence `Δ_φ ^ (D + 1)` kills the kernel of `ρ` and `⋀^{D+1} N`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace QHKernels.OmegaDuality

section Abstract

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [DecidableEq α] {D : ℕ}
  (e : α ⊕ Fin D ≃ n)

/-- The determinant as an alternating map of rows indexed by `α ⊕ Fin D`. -/
noncomputable def detAlt : (n → R) [⋀^(α ⊕ Fin D)]→ₗ[R] R :=
  (Matrix.detRowAlternating (R := R) (n := n)).domDomCongr e.symm

omit [DecidableEq α] in
theorem detAlt_apply (u : α ⊕ Fin D → n → R) :
    detAlt e u = Matrix.det (Matrix.of fun i : n => u (e.symm i)) :=
  rfl

/-- The alternating map `w ↦ det (v ; w)`. -/
noncomputable def detSum (v : α → n → R) : (n → R) [⋀^Fin D]→ₗ[R] R where
  toFun w := detAlt e (Sum.elim v w)
  map_update_add' := by
    intro inst w i x y
    obtain rfl : inst = instDecidableEqFin D := Subsingleton.elim _ _
    rw [← Sum.update_elim_inr, ← Sum.update_elim_inr, ← Sum.update_elim_inr,
      AlternatingMap.map_update_add]
  map_update_smul' := by
    intro inst w i c x
    obtain rfl : inst = instDecidableEqFin D := Subsingleton.elim _ _
    rw [← Sum.update_elim_inr, ← Sum.update_elim_inr, AlternatingMap.map_update_smul]
    rfl
  map_eq_zero_of_eq' w i j h hij :=
    (detAlt e).map_eq_zero_of_eq _ (i := Sum.inr i) (j := Sum.inr j) (by simpa using h)
      (by simpa using hij)

theorem detSum_apply (v : α → n → R) (w : Fin D → n → R) :
    detSum e v w = detAlt e (Sum.elim v w) :=
  rfl

theorem detSum_update_span (v : α → n → R) (W : Fin D → n → R) (i : Fin D) (z : n → R)
    (hz : z ∈ Submodule.span R (Set.range v)) : detSum e v (Function.update W i z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    rw [detSum_apply]
    exact (detAlt e).map_eq_zero_of_eq _ (i := Sum.inl j) (j := Sum.inr i) (by simp)
      Sum.inl_ne_inr
  | zero => exact (detSum e v).map_update_zero W i
  | add a b _ _ ha hb => rw [AlternatingMap.map_update_add, ha, hb, add_zero]
  | smul c a _ ha => rw [AlternatingMap.map_update_smul, ha, smul_zero]

theorem detSum_update_congr (v : α → n → R) (W : Fin D → n → R) (i : Fin D) (x y : n → R)
    (h : x - y ∈ Submodule.span R (Set.range v)) :
    detSum e v (Function.update W i x) = detSum e v (Function.update W i y) := by
  have hx : x = y + (x - y) := by abel
  rw [hx, AlternatingMap.map_update_add, detSum_update_span e v W i _ h, add_zero]

theorem detSum_congr (v : α → n → R) (w w' : Fin D → n → R)
    (h : ∀ j, w j - w' j ∈ Submodule.span R (Set.range v)) : detSum e v w = detSum e v w' := by
  suffices H : ∀ (s : Finset (Fin D)) (w : Fin D → n → R),
      (∀ j, w j - w' j ∈ Submodule.span R (Set.range v)) → (∀ j, j ∉ s → w j = w' j) →
      detSum e v w = detSum e v w' from H Finset.univ w h (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ h0
    rw [funext fun j => h0 j (Finset.notMem_empty j)]
  | insert i s hi ih =>
    intro w hK h0
    have h1 : detSum e v w = detSum e v (Function.update w i (w' i)) := by
      conv_lhs => rw [← Function.update_eq_self i w]
      exact detSum_update_congr e v w i _ _ (hK i)
    rw [h1]
    refine ih _ (fun j => ?_) (fun j hj => ?_)
    · by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj]
        exact hK j
    · by_cases hji : j = i
      · subst hji
        simp
      · rw [Function.update_of_ne hji]
        exact h0 j (by simp [hji, hj])

/-- The alternating map on `N` obtained by descending `detSum e v` along the surjection `π`. -/
noncomputable def descDetSum (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π)
    (v : α → n → R) (hker : ∀ u, π u = 0 → u ∈ Submodule.span R (Set.range v)) :
    N [⋀^Fin D]→ₗ[R] R where
  toFun ω := detSum e v (Function.surjInv hπ ∘ ω)
  map_update_add' := by
    intro inst ω i a b
    obtain rfl : inst = instDecidableEqFin D := Subsingleton.elim _ _
    rw [Function.comp_update, Function.comp_update, Function.comp_update,
      ← AlternatingMap.map_update_add]
    refine detSum_update_congr e v _ _ _ _ (hker _ ?_)
    rw [map_sub, map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ,
      Function.surjInv_eq hπ, sub_self]
  map_update_smul' := by
    intro inst ω i c a
    obtain rfl : inst = instDecidableEqFin D := Subsingleton.elim _ _
    rw [Function.comp_update, Function.comp_update, ← AlternatingMap.map_update_smul]
    refine detSum_update_congr e v _ _ _ _ (hker _ ?_)
    rw [map_sub, map_smul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, RingHom.id_apply,
      sub_self]
  map_eq_zero_of_eq' ω i j h hij :=
    (detSum e v).map_eq_zero_of_eq _ (by simp [h]) hij

theorem descDetSum_comp (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π)
    (v : α → n → R) (hker : ∀ u, π u = 0 → u ∈ Submodule.span R (Set.range v))
    (w : Fin D → n → R) :
    descDetSum e π hπ v hker (fun j => π (w j)) = detSum e v w :=
  detSum_congr e v _ _ fun j => hker _ (by
    rw [map_sub, Function.comp_apply, Function.surjInv_eq hπ, sub_self])

/-- The bordered minor `Δ_φ = det (v ; e_{φ 0}, …, e_{φ (D-1)})`. -/
noncomputable def bminor (v : α → n → R) (φ : Fin D → n) : R :=
  detSum e v fun j => Pi.single (φ j) (1 : R)

/-- `Δ_φ • N ⊆ span (π e_{φ j})` when the `v j` are in the kernel of `π`. -/
theorem bminor_smul_mem (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π) (v : α → n → R)
    (hv : ∀ j, π (v j) = 0) (φ : Fin D → n) (u : N) :
    bminor e v φ • u ∈ Submodule.span R (Set.range fun j => π (Pi.single (φ j) (1 : R))) := by
  obtain ⟨x, rfl⟩ := hπ u
  have hx : x ∈ Submodule.span R (Set.range (Pi.basisFun R n)) := by
    rw [Module.Basis.span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    set A : Matrix n n R :=
      Matrix.of fun i : n => Sum.elim v (fun j => Pi.single (φ j) (1 : R)) (e.symm i) with hA
    have hdet : A.det = bminor e v φ := rfl
    have hvec : ∑ i, A.adjugate l i • A i = bminor e v φ • Pi.basisFun R n l := by
      funext c
      have h := congrFun (congrFun (Matrix.adjugate_mul A) l) c
      rw [Matrix.mul_apply, hdet] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
      rw [h]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [← map_smul, ← hvec, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change π (Sum.elim v (fun j => Pi.single (φ j) (1 : R)) (e.symm i)) ∈ _
    rcases e.symm i with j | j
    · rw [Sum.elim_inl, hv j]
      exact zero_mem _
    · rw [Sum.elim_inr]
      exact Submodule.subset_span ⟨j, rfl⟩
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, smul_comm]; exact Submodule.smul_mem _ _ ha

end Abstract

section Wedge

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] {D : ℕ}

/-- `D` vectors in the span of `D` vectors `ε`: their wedge is a multiple of the wedge of `ε`. -/
theorem ιMulti_mem_span_singleton (ε u : Fin D → N)
    (hu : ∀ j, u j ∈ Submodule.span R (Set.range ε)) :
    exteriorPower.ιMulti R D u ∈ Submodule.span R {exteriorPower.ιMulti R D ε} := by
  classical
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R).1 (hu j)
  have hu' : u = fun j => ∑ l, c j l • ε l := funext fun j => (hc j).symm
  rw [hu', ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine sum_mem fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  refine Submodule.smul_mem _ _ ?_
  by_cases hinj : Function.Injective r
  · have hbij : Function.Bijective r := Finite.injective_iff_bijective.mp hinj
    have hperm : (fun i => ε (r i)) = ε ∘ (Equiv.ofBijective r hbij) := rfl
    rw [AlternatingMap.coe_multilinearMap, hperm, AlternatingMap.map_perm]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
      by_contra hcon
      exact hinj fun i j h => by
        by_contra hne
        exact hcon ⟨i, j, h, hne⟩
    rw [AlternatingMap.coe_multilinearMap,
      (exteriorPower.ιMulti R D).map_eq_zero_of_eq (fun i => ε (r i)) (i := i) (j := j)
        (by simp only [hij]) hne]
    exact zero_mem _

/-- `D + 1` vectors in the span of `D` vectors: their wedge is `0`. -/
theorem ιMulti_succ_eq_zero (ε : Fin D → N) (u : Fin (D + 1) → N)
    (hu : ∀ j, u j ∈ Submodule.span R (Set.range ε)) :
    exteriorPower.ιMulti R (D + 1) u = 0 := by
  classical
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R).1 (hu j)
  have hu' : u = fun j => ∑ l, c j l • ε l := funext fun j => (hc j).symm
  rw [hu', ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  rw [AlternatingMap.coe_multilinearMap,
    (exteriorPower.ιMulti R (D + 1)).map_eq_zero_of_eq (fun i => ε (r i)) (i := i) (j := j)
      (by simp only [hij]) hne,
    smul_zero]

end Wedge

section Residue

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [DecidableEq α] {D : ℕ}
  (e : α ⊕ Fin D ≃ n)

/-- `Δ_φ ^ D • ⋀^D N ⊆ R · (π e_{φ 0} ∧ … ∧ π e_{φ (D-1)})`. -/
theorem bminor_pow_smul_mem (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π) (v : α → n → R)
    (hv : ∀ j, π (v j) = 0) (φ : Fin D → n) (y : ⋀[R]^D N) :
    bminor e v φ ^ D • y ∈ Submodule.span R
      {exteriorPower.ιMulti R D fun j => π (Pi.single (φ j) (1 : R))} := by
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R D (M := N))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    have h1 : bminor e v φ ^ D • exteriorPower.ιMulti R D u =
        exteriorPower.ιMulti R D fun j => bminor e v φ • u j := by
      rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ]
      simp
    rw [h1]
    exact ιMulti_mem_span_singleton _ _ fun j => bminor_smul_mem e π hπ v hv φ (u j)
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha

/-- `Δ_φ ^ (D + 1)` kills `⋀^{D+1} N`. -/
theorem bminor_pow_smul_top (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π) (v : α → n → R)
    (hv : ∀ j, π (v j) = 0) (φ : Fin D → n) (y : ⋀[R]^(D + 1) N) :
    bminor e v φ ^ (D + 1) • y = 0 := by
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (D + 1) (M := N))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    have h1 : bminor e v φ ^ (D + 1) • exteriorPower.ιMulti R (D + 1) u =
        exteriorPower.ιMulti R (D + 1) fun j => bminor e v φ • u j := by
      rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ]
      simp
    rw [h1]
    exact ιMulti_succ_eq_zero (fun j => π (Pi.single (φ j) (1 : R))) _
      fun j => bminor_smul_mem e π hπ v hv φ (u j)
  | zero => rw [smul_zero]
  | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_comm, ha, smul_zero]

/-- The residue map of a presentation `Rⁿ → N` with kernel spanned by the `v j`. -/
theorem exists_residue_sum (π : (n → R) →ₗ[R] N) (hπ : Function.Surjective π) (v : α → n → R)
    (hv : ∀ j, π (v j) = 0) (hker : ∀ u, π u = 0 → u ∈ Submodule.span R (Set.range v)) :
    ∃ ρ : ⋀[R]^D N →ₗ[R] R,
      (∀ w : Fin D → n → R,
        ρ (exteriorPower.ιMulti R D fun j => π (w j)) = detSum e v w) ∧
      ∀ (φ : Fin D → n) (y : ⋀[R]^D N), ρ y = 0 → bminor e v φ ^ (D + 1) • y = 0 := by
  refine ⟨exteriorPower.alternatingMapLinearEquiv (descDetSum e π hπ v hker), fun w => ?_,
    fun φ y hy0 => ?_⟩
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, descDetSum_comp]
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (bminor_pow_smul_mem e π hπ v hv φ y)
    have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv (descDetSum e π hπ v hker)) hr
    rw [map_smul, map_smul, hy0, smul_zero,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, descDetSum_comp] at h2
    change r • bminor e v φ = 0 at h2
    rw [pow_succ', mul_smul, ← hr, smul_smul, mul_comm, ← smul_eq_mul, h2, zero_smul]

end Residue

end QHKernels.OmegaDuality

end
