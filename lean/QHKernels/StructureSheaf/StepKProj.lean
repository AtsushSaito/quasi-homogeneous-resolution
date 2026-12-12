module

/-
StructureSheaf/StepKProj.lean — the "multidegree 0" projection on the fractions `a / s^n` of a
multigraded domain `A` inside a field `L` (`s` homogeneous, non-zero), and the transfer of
exactness of ambient Čech complexes along an injective additive map; for lemma K in ambient form
(docs/notes-ja/rationality-route-c-2026-12-10.md §4.3).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `ambCechExactOn_map_iff`: exactness of the complex of the `S σ` and of their images under an
  injective additive map are equivalent.
* `projTop ιL s`: the subgroup of the `z ∈ L` with `z · s^n ∈ A` for some `n`.
* `projFun 𝒜 ιL s δ z = (component of degree `n • δ` of `a`) / s^n` when `z · s^n = a`
  (`projFun_eq`), `0` outside `projTop`; additive on `projTop` (`projFun_add`, `projFun_neg`,
  `projFun_cechD`); `projFun_factor`: its effect on a fraction `a / u^n`, `s = u · v`.
-/
public import QHKernels.Spec.CechGeneral
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option linter.unusedSectionVars false

namespace QHKernels.RationalO

open DirectSum
open QHKernels.Spec

section Map

variable {K : Type*} [AddCommGroup K] {K' : Type*} [AddCommGroup K'] {J : Type} [LinearOrder J]

theorem map_ambCechD (ψ : K →+ K') (c : Finset J → K) (τ : Finset J) :
    ψ (ambCechD c τ) = ambCechD (fun σ => ψ (c σ)) τ := by
  simp only [ambCechD, map_sum, map_zsmul]

/-- Exactness is carried along an injective additive map of the ambient groups. -/
theorem ambCechExactOn_map_iff (ψ : K →+ K') (hψ : Function.Injective ψ) (U : Finset J)
    (S : Finset J → AddSubgroup K) (p : ℕ) :
    AmbCechExactOn U (fun σ => (S σ).map ψ) p ↔ AmbCechExactOn U S p := by
  constructor
  · intro hex c hcS hcp hdc
    obtain ⟨b', hb1, hb2, hb3⟩ := hex (fun σ => ψ (c σ))
      (fun σ => AddSubgroup.mem_map_of_mem ψ (hcS σ))
      (fun σ hσ => by rw [hcp σ hσ, map_zero])
      (fun τ hτ => by rw [← map_ambCechD, hdc τ hτ, map_zero])
    have hch : ∀ σ, ∃ z, z ∈ S σ ∧ ψ z = b' σ := fun σ => AddSubgroup.mem_map.mp (hb1 σ)
    choose b hbS hbψ using hch
    refine ⟨b, hbS, fun σ hσ => ?_, fun τ hτ => ?_⟩
    · apply hψ
      rw [hbψ, hb2 σ hσ, map_zero]
    · apply hψ
      rw [map_ambCechD, ← hb3 τ hτ]
      exact congrArg (fun f => ambCechD f τ) (funext hbψ)
  · intro hex c' hcS hcp hdc
    have hch : ∀ σ, ∃ z, z ∈ S σ ∧ ψ z = c' σ := fun σ => AddSubgroup.mem_map.mp (hcS σ)
    choose c hcS' hcψ using hch
    have hc' : (fun σ => ψ (c σ)) = c' := funext hcψ
    obtain ⟨b, hb1, hb2, hb3⟩ := hex c hcS'
      (fun σ hσ => by
        apply hψ
        rw [hcψ, hcp σ hσ, map_zero])
      (fun τ hτ => by
        apply hψ
        rw [map_ambCechD, hc', hdc τ hτ, map_zero])
    refine ⟨fun σ => ψ (b σ), fun σ => AddSubgroup.mem_map_of_mem ψ (hb1 σ), fun σ hσ => ?_,
      fun τ hτ => ?_⟩
    · change ψ (b σ) = 0
      rw [hb2 σ hσ, map_zero]
    · rw [← map_ambCechD, hb3 τ hτ, hcψ]

end Map

section Proj

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {L : Type*} [Field L] (ιL : A →+* L) (s : A) (δ : ι)

/-- The `z ∈ L` with `z · s^n ∈ A` for some `n`. -/
def projTop : AddSubgroup L where
  carrier := {z | ∃ (n : ℕ) (a : A), z * ιL (s ^ n) = ιL a}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro z z' ⟨n, a, e⟩ ⟨n', a', e'⟩
    refine ⟨n + n', a * s ^ n' + a' * s ^ n, ?_⟩
    simp only [map_add, map_mul, map_pow] at e e' ⊢
    rw [← e, ← e', pow_add]
    ring
  neg_mem' := by
    rintro z ⟨n, a, e⟩
    exact ⟨n, -a, by rw [neg_mul, e, map_neg]⟩

theorem mem_projTop {z : L} : z ∈ projTop ιL s ↔ ∃ (n : ℕ) (a : A), z * ιL (s ^ n) = ιL a :=
  Iff.rfl

open Classical in
/-- The projection to multidegree `0`: `a / s^n ↦ a_{n δ} / s^n`. -/
noncomputable def projFun (z : L) : L :=
  if hz : ∃ (n : ℕ) (a : A), z * ιL (s ^ n) = ιL a then
    ιL (decompose 𝒜 hz.choose_spec.choose (hz.choose • δ) : A) / ιL (s ^ hz.choose)
  else 0

variable {𝒜 ιL s δ}

theorem projFun_eq (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {z : L} {n : ℕ}
    {a : A} (e : z * ιL (s ^ n) = ιL a) :
    projFun 𝒜 ιL s δ z = ιL (decompose 𝒜 a (n • δ) : A) / ιL (s ^ n) := by
  have hsL : ιL s ≠ 0 := fun h0 => hs0 (hι (h0.trans (map_zero ιL).symm))
  have hL : ∀ m : ℕ, ιL (s ^ m) ≠ 0 := fun m => by
    rw [map_pow]
    exact pow_ne_zero m hsL
  rw [projFun]
  split
  next hz =>
    have e' := hz.choose_spec.choose_spec
    generalize hz.choose_spec.choose = a' at e'
    generalize hz.choose = n' at e'
    rw [div_eq_div_iff (hL n') (hL n), ← map_mul, ← map_mul]
    congr 1
    have hmul : a' * s ^ n = a * s ^ n' := by
      apply hι
      rw [map_mul, map_mul, ← e, ← e']
      ring
    have h1 := coe_decompose_mul_add_of_right_mem 𝒜 (a := a') (i := n' • δ)
      (SetLike.pow_mem_graded n hs)
    have h2 := coe_decompose_mul_add_of_right_mem 𝒜 (a := a) (i := n • δ)
      (SetLike.pow_mem_graded n' hs)
    rw [← h1, ← h2, hmul, add_comm]
  next hn => exact absurd ⟨n, a, e⟩ hn

theorem projFun_zero (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) :
    projFun 𝒜 ιL s δ 0 = 0 := by
  have e : (0 : L) * ιL (s ^ 0) = ιL 0 := by simp
  rw [projFun_eq hι hs hs0 e]
  simp

theorem projFun_add (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {z z' : L}
    (hz : z ∈ projTop ιL s) (hz' : z' ∈ projTop ιL s) :
    projFun 𝒜 ιL s δ (z + z') = projFun 𝒜 ιL s δ z + projFun 𝒜 ιL s δ z' := by
  obtain ⟨n, a, e⟩ := hz
  obtain ⟨n', a', e'⟩ := hz'
  have hsL : ιL s ≠ 0 := fun h0 => hs0 (hι (h0.trans (map_zero ιL).symm))
  have e2 : (z + z') * ιL (s ^ (n + n')) = ιL (a * s ^ n' + a' * s ^ n) := by
    simp only [map_add, map_mul, map_pow] at e e' ⊢
    rw [← e, ← e', pow_add]
    ring
  rw [projFun_eq hι hs hs0 e, projFun_eq hι hs hs0 e', projFun_eq hι hs hs0 e2]
  have h1 := coe_decompose_mul_add_of_right_mem 𝒜 (a := a) (i := n • δ)
    (SetLike.pow_mem_graded n' hs)
  have h2 := coe_decompose_mul_add_of_right_mem 𝒜 (a := a') (i := n' • δ)
    (SetLike.pow_mem_graded n hs)
  have h3 : (decompose 𝒜 (a * s ^ n' + a' * s ^ n) ((n + n') • δ) : A) =
      (decompose 𝒜 a (n • δ) : A) * s ^ n' + (decompose 𝒜 a' (n' • δ) : A) * s ^ n := by
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, ← h1, ← h2, add_smul,
      add_comm (n' • δ) (n • δ)]
  rw [h3]
  simp only [map_add, map_mul, map_pow]
  field_simp
  ring

theorem projFun_neg (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {z : L}
    (hz : z ∈ projTop ιL s) : projFun 𝒜 ιL s δ (-z) = -projFun 𝒜 ιL s δ z := by
  have h1 := projFun_add (𝒜 := 𝒜) (δ := δ) hι hs hs0 (neg_mem hz) hz
  rw [neg_add_cancel, projFun_zero hι hs hs0] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

theorem projFun_zsmul (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {z : L}
    (hz : z ∈ projTop ιL s) (m : ℤ) :
    projFun 𝒜 ιL s δ (m • z) = m • projFun 𝒜 ιL s δ z := by
  let f : projTop ιL s →+ L := AddMonoidHom.mk' (fun y => projFun 𝒜 ιL s δ y.1)
    (fun y y' => projFun_add hι hs hs0 y.2 y'.2)
  exact map_zsmul f m ⟨z, hz⟩

theorem projFun_sum (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {I : Type*}
    (t : Finset I) (f : I → L) (hf : ∀ i ∈ t, f i ∈ projTop ιL s) :
    projFun 𝒜 ιL s δ (∑ i ∈ t, f i) = ∑ i ∈ t, projFun 𝒜 ιL s δ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using projFun_zero (𝒜 := 𝒜) hι hs hs0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      projFun_add hι hs hs0 (hf j (Finset.mem_insert_self _ _))
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `projFun` commutes with the Čech differential on cochains with values in `projTop`. -/
theorem projFun_cechD (hι : Function.Injective ιL) (hs : s ∈ 𝒜 δ) (hs0 : s ≠ 0) {J : Type}
    [LinearOrder J] (b : Finset J → L) (τ : Finset J)
    (hb : ∀ i ∈ τ, b (τ.erase i) ∈ projTop ιL s) :
    projFun 𝒜 ιL s δ (ambCechD b τ) = ambCechD (fun σ => projFun 𝒜 ιL s δ (b σ)) τ := by
  simp only [ambCechD]
  rw [projFun_sum hι hs hs0 τ _ fun i hi => zsmul_mem (hb i hi) _]
  exact Finset.sum_congr rfl fun i hi => projFun_zsmul hι hs hs0 (hb i hi) _

/-- The projection of a fraction `a / u^n` when `s = u · v` with `u`, `v` homogeneous. -/
theorem projFun_factor (hι : Function.Injective ιL) (hs0 : s ≠ 0) {u v : A} {δu δv : ι}
    (hu : u ∈ 𝒜 δu) (hv : v ∈ 𝒜 δv) (hsuv : s = u * v) (hδ : δ = δu + δv) {z : L} {n : ℕ}
    {a : A} (e : z * ιL (u ^ n) = ιL a) :
    z ∈ projTop ιL s ∧
      projFun 𝒜 ιL s δ z * ιL (u ^ n) = ιL (decompose 𝒜 a (n • δu) : A) := by
  subst hsuv hδ
  have hs : u * v ∈ 𝒜 (δu + δv) := SetLike.mul_mem_graded hu hv
  have e2 : z * ιL ((u * v) ^ n) = ιL (a * v ^ n) := by
    simp only [map_mul, map_pow] at e ⊢
    rw [← e, mul_pow]
    ring
  refine ⟨⟨n, _, e2⟩, ?_⟩
  have hu0 : ιL u ≠ 0 := fun h0 => hs0 (by rw [hι (h0.trans (map_zero ιL).symm), zero_mul])
  have hv0 : ιL v ≠ 0 := fun h0 => hs0 (by rw [hι (h0.trans (map_zero ιL).symm), mul_zero])
  have h1 := coe_decompose_mul_add_of_right_mem 𝒜 (a := a) (i := n • δu)
    (SetLike.pow_mem_graded n hv)
  rw [projFun_eq hι hs hs0 e2, smul_add, h1]
  simp only [map_mul, map_pow]
  field_simp
  ring

end Proj

end QHKernels.RationalO

end
