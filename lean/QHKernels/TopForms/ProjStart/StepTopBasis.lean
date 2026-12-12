module

/-
TopForms/ProjStart/StepTopBasis.lean — the top exterior power of a free module with a basis indexed
by `Fin n` is free of rank one, and for the Kähler differentials of an algebra with a family of
subgroups `𝒮 : ℤ → AddSubgroup S` ("grading") the isomorphism shifts the degree, provided the
differential of a homogeneous element has homogeneous coordinates.  General form of
TopForms/Chain/PolyTop.lean; used for the étale local model of Lemma K-ω
(docs/notes-ja/rationality-route-c-2026-12-10.md §5.3).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega2
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v w

section Top

variable {S : Type u} [CommRing S] {M : Type v} [AddCommGroup M] [Module S M] {n : ℕ}
  (b : Module.Basis (Fin n) S M)

/-- The coefficient of `b_0 ∧ … ∧ b_{n-1}`. -/
noncomputable def topCoeff : ⋀[S]^n M →ₗ[S] S :=
  exteriorPower.alternatingMapLinearEquiv b.det

theorem topCoeff_ιMulti (v : Fin n → M) :
    topCoeff b (exteriorPower.ιMulti S n v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- `b_0 ∧ … ∧ b_{n-1}`. -/
noncomputable def topForm : ⋀[S]^n M := exteriorPower.ιMulti S n (fun j => b j)

theorem topCoeff_topForm : topCoeff b (topForm b) = 1 := by
  rw [topForm, topCoeff_ιMulti]
  exact b.det_self

theorem ιMulti_eq_det_smul :
    exteriorPower.ιMulti S n = b.det.smulRight (topForm b) := by
  refine b.ext_alternating fun v hv => ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  have hσ : (fun i => b (v i)) = (fun j => b j) ∘ σ := rfl
  rw [hσ, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  have h1 : b.det (fun j => b j) = 1 := b.det_self
  change exteriorPower.ιMulti _ n (fun j => b j) = b.det (fun j => b j) • topForm b
  rw [h1, one_smul, topForm]

theorem eq_topCoeff_smul (y : ⋀[S]^n M) : y = topCoeff b y • topForm b := by
  have h : (LinearMap.id : _ →ₗ[S] _) = (topCoeff b).smulRight (topForm b) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change exteriorPower.ιMulti _ n v = topCoeff b (exteriorPower.ιMulti _ n v) • topForm b
    rw [topCoeff_ιMulti]
    exact congrArg (fun f => f v) (ιMulti_eq_det_smul b)
  exact congrArg (fun f => f y) h

/-- `⋀^n M ≃ S`, `b_0 ∧ … ∧ b_{n-1} ↦ 1`. -/
noncomputable def topEquiv : ⋀[S]^n M ≃ₗ[S] S :=
  LinearEquiv.ofLinearMap (topCoeff b) (LinearMap.toSpanSingleton _ _ (topForm b))
    (by
      ext
      simp [topCoeff_topForm])
    (LinearMap.ext fun y => (eq_topCoeff_smul b y).symm)

theorem topEquiv_apply (y : ⋀[S]^n M) : topEquiv b y = topCoeff b y := rfl

theorem topEquiv_symm_apply (g : S) : (topEquiv b).symm g = g • topForm b := rfl

end Top

section Graded

variable {S : Type u} [CommRing S] (𝒮 : ℤ → AddSubgroup S)

theorem prod_mem_graded (h1 : (1 : S) ∈ 𝒮 0)
    (hmul : ∀ (a c : ℤ) (x y : S), x ∈ 𝒮 a → y ∈ 𝒮 c → x * y ∈ 𝒮 (a + c))
    {I : Type*} (s : Finset I) (f : I → S) (e : I → ℤ) (hf : ∀ i ∈ s, f i ∈ 𝒮 (e i)) :
    ∏ i ∈ s, f i ∈ 𝒮 (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hmul _ _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a matrix whose `(i, j)` entry has degree `e j - c i` has degree
`Σ e - Σ c`. -/
theorem det_mem_graded (h1 : (1 : S) ∈ 𝒮 0)
    (hmul : ∀ (a c : ℤ) (x y : S), x ∈ 𝒮 a → y ∈ 𝒮 c → x * y ∈ 𝒮 (a + c))
    {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (e c : Fin n → ℤ)
    (hA : ∀ i j, A i j ∈ 𝒮 (e j - c i)) : A.det ∈ 𝒮 (∑ j, e j - ∑ i, c i) := by
  rw [Matrix.det_apply]
  refine (𝒮 _).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine AddSubgroup.zsmul_mem _ ?_ _
  have h := prod_mem_graded 𝒮 h1 hmul Finset.univ (fun j => A (σ j) j)
    (fun j => e j - c (σ j)) (fun j _ => hA (σ j) j)
  have hsum : ∑ j, (e j - c (σ j)) = ∑ j, e j - ∑ i, c i := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ c]
  rw [hsum] at h
  exact h

variable {k : Type w} [CommRing k] [Algebra k S] {n : ℕ}
  (b : Module.Basis (Fin n) S Ω[S⁄k]) (wt : Fin n → ℤ)

/-- If the differential of a homogeneous element of degree `e` has coordinates of degrees
`e - wt i` in the basis `b`, then the coefficient of the top form lowers the degree by `Σ wt`. -/
theorem topCoeff_mem_of_mem_piece (h1 : (1 : S) ∈ 𝒮 0)
    (hmul : ∀ (a c : ℤ) (x y : S), x ∈ 𝒮 a → y ∈ 𝒮 c → x * y ∈ 𝒮 (a + c))
    (hD : ∀ (e : ℤ), ∀ x ∈ 𝒮 e, ∀ i, b.repr (KaehlerDifferential.D k S x) i ∈ 𝒮 (e - wt i))
    (m : ℤ) {y : ⋀[S]^n Ω[S⁄k]} (hy : y ∈ kaehlerTopPiece k 𝒮 n m) :
    topCoeff b y ∈ 𝒮 (m - ∑ i, wt i) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => topCoeff b y ∈ 𝒮 (m - ∑ i, wt i)) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, a, e, x, ha, hx, hq, rfl⟩
    rw [map_smul, topCoeff_ιMulti, smul_eq_mul, Module.Basis.det_apply]
    have hd := det_mem_graded 𝒮 h1 hmul
      (b.toMatrix fun j => KaehlerDifferential.D k S (x j)) e wt
      (fun i j => by
        rw [Module.Basis.toMatrix_apply]
        exact hD (e j) (x j) (hx j) i)
    have h := hmul _ _ _ _ ha hd
    have hdeg : q + (∑ j, e j - ∑ i, wt i) = m - ∑ i, wt i := by rw [← hq]; ring
    rw [hdeg] at h
    exact h
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]; exact add_mem h h'
  · intro y _ h
    rw [map_neg]; exact neg_mem h

/-- Conversely `g · b_0 ∧ … ∧ b_{n-1}` has degree `deg g + Σ wt` when `b j = d(z j)` with `z j`
of degree `wt j`. -/
theorem smul_topForm_mem_piece (z : Fin n → S)
    (hb : ∀ j, b j = KaehlerDifferential.D k S (z j)) (hz : ∀ j, z j ∈ 𝒮 (wt j))
    (m : ℤ) {g : S} (hg : g ∈ 𝒮 (m - ∑ i, wt i)) :
    g • topForm b ∈ kaehlerTopPiece k 𝒮 n m := by
  refine AddSubgroup.subset_closure ⟨m - ∑ i, wt i, g, wt, z, hg, hz, by ring, ?_⟩
  rw [topForm]
  congr 2
  exact funext hb

end Graded

end QHKernels.RationalOmega3

end
