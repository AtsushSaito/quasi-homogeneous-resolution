module

/-
TopForms/StepFine/FineKPsi.lean — Lemma K-ω of docs/notes-ja/rationality-route-c-2026-12-10.md
§5.3, the map `ψ = (·) ∧ dτ/τ`, in the degrees `(m, 0) ∈ ι × ℤ`: target `reesOmegaPsiFineZero`
(`Spec.ReesOmegaPsiFineZero` of Spec/RationalOmega5Step.lean, exactly as stated there).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  `ψτ` is the map of `RationalOmega4.reesOmegaPsiDegreeZero` for the `ZMod r`-grading
`stepCoarse 𝒜 ω`.  It maps the piece of degree `m` of `⋀^d Ω_{A/k}` into the piece of degree
`(m, -1)` of `⋀^{d+1} Ω_{A′/k}` (`psi_mem_fine`), so it intertwines the projections
(`psi_proj`).  (→): a form of degree `(m, 0)` has `t`-degree `0`, so `τ • y = ψτ η`; replace `η`
by its component of degree `m`.  (←): `τ • y = ψτ η = τ • P_{(m,0)} y`, and `τ` is a
non-zero-divisor on `⋀^{d+1} Ω_{A′/k}` (`A′` is smooth, `reesTau_pow_smul_eq_zero`).
-/
public import QHKernels.TopForms.StepFine.FineKCech
public import QHKernels.TopForms.StepRoot.StepKPsi
public import QHKernels.TopForms.StepRoot.StepRootRank

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

universe u v

section Fine

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
  {r : ℕ} (ω : ι →+ ZMod r)

attribute [local instance] reesFineGradedAlgebra

variable {τ : weightedReesAdjoin (stepCoarse 𝒜 ω) 1}
  {inc : A →+* weightedReesAdjoin (stepCoarse 𝒜 ω) 1}
  (hτ : (τ : A[T;T⁻¹]) = T (-1)) (hinc : ∀ a, (inc a : A[T;T⁻¹]) = C a) {d : ℕ}
  (ψτ : ⋀[A]^d Ω[A⁄k] →+ ⋀[weightedReesAdjoin (stepCoarse 𝒜 ω) 1]^(d + 1)
    Ω[weightedReesAdjoin (stepCoarse 𝒜 ω) 1⁄k])
  (hψ : ∀ (a : A) (b : Fin d → A),
    ψτ (a • exteriorPower.ιMulti A d (fun j => D k A (b j))) =
      inc a • exteriorPower.ιMulti (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) (d + 1)
        (fun j => D k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1)
          (Fin.lastCases τ (fun i => inc (b i)) j)))

include hτ in
/-- `τ = T⁻¹` has degree `(0, -1)`. -/
theorem tau_mem_fine : τ ∈ reesFinePiece 𝒜 ω 1 (0, -1) :=
  AddSubgroup.subset_closure ⟨1, SetLike.GradedOne.one_mem, by rw [hτ, map_one, one_mul]⟩

include hinc in
omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- `a ∈ 𝒜 q` has degree `(q, 0)` in `A′`. -/
theorem inc_mem_fine {q : ι} {a : A} (ha : a ∈ 𝒜 q) : inc a ∈ reesFinePiece 𝒜 ω 1 (q, 0) :=
  AddSubgroup.subset_closure ⟨a, ha, by rw [hinc, T_zero, mul_one]⟩

include hτ hinc hψ in
/-- `ψτ` maps the piece of degree `m` of `⋀^d Ω_{A/k}` into the piece of degree `(m, -1)` of
`⋀^{d+1} Ω_{A′/k}`. -/
theorem psi_mem_fine (m : ι) {η : ⋀[A]^d Ω[A⁄k]} (hη : η ∈ kaehlerTopPiece k 𝒜 d m) :
    ψτ η ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) (m, -1) := by
  refine AddSubgroup.closure_induction
    (p := fun η _ => ψτ η ∈ kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) (m, -1)) ?_ ?_ ?_ ?_ hη
  · rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
    rw [hψ]
    refine AddSubgroup.subset_closure ⟨(q, 0), inc a,
      Fin.lastCases (0, -1) (fun i => (e i, 0)), _, inc_mem_fine 𝒜 ω hinc ha, fun j => ?_, ?_, rfl⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.lastCases_last]
        exact tau_mem_fine 𝒜 ω hτ
      · simp only [Fin.lastCases_castSucc]
        exact inc_mem_fine 𝒜 ω hinc (hb i)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, hq]
      · simp [Prod.snd_sum]
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]; exact add_mem h h'
  · intro y _ h
    rw [map_neg]; exact neg_mem h

include hτ hinc hψ in
/-- `ψτ` intertwines the projections onto the pieces of degree `m` and `(m, -1)`. -/
theorem psi_proj (m : ι) (η : ⋀[A]^d Ω[A⁄k]) :
    kaehlerProj k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, -1) (ψτ η) =
      ψτ (kaehlerProj k 𝒜 d m η) := by
  obtain ⟨F, hF0, hF⟩ := kaehlerProj_sum k 𝒜 d η
  have e1 : ∀ m' : ι, kaehlerProj k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, -1)
      (ψτ (kaehlerProj k 𝒜 d m' η)) = if m' = m then ψτ (kaehlerProj k 𝒜 d m' η) else 0 := by
    intro m'
    rw [kaehlerProj_of_mem k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, -1) (m', -1)
      (psi_mem_fine 𝒜 ω hτ hinc ψτ hψ m' (kaehlerProj_mem k 𝒜 d m' η))]
    by_cases h : m' = m
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Prod.ext_iff.mp h').1)]
  conv_lhs => rw [hF]
  rw [map_sum, map_sum]
  simp only [e1]
  rw [Finset.sum_ite_eq' F m]
  split_ifs with hm
  · rfl
  · rw [hF0 m hm, map_zero]

end Fine

/-- The algebra behind `reesOmegaPsiFineZero`, for a module with projections: `P0`, `P1`
additive projections onto subgroups `G0`, `G1` of `N'` with `P1 (τ • y) = τ • P0 y`, `τ` a
non-zero-divisor on `N'`, `ψ : N → N'` additive with `P1 (ψ η) = ψ (P η)`, `P` a projection
onto `G`; `Tz` a subgroup containing `G0` with `τ • Tz ⊆ ψ(N)`.  Then `y ∈ G0` iff
`τ • y = ψ η` for some `η ∈ G`. -/
theorem psi_fine_iff {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] {N' : Type*}
    [AddCommGroup N'] [Module S N'] (τ : S) (ψ : N →+ N') (P : N →+ N) (P0 P1 : N' →+ N')
    (G : AddSubgroup N) (G0 Tz : AddSubgroup N')
    (hPG : ∀ η, P η ∈ G) (hPid : ∀ η ∈ G, P η = η)
    (hP0G : ∀ y, P0 y ∈ G0) (hP0id : ∀ y ∈ G0, P0 y = y)
    (hτP : ∀ y, P1 (τ • y) = τ • P0 y) (hψP : ∀ η, P1 (ψ η) = ψ (P η))
    (hreg : ∀ z : N', τ • z = 0 → z = 0) (hG0T : G0 ≤ Tz)
    (hT : ∀ y ∈ Tz, ∃ η, τ • y = ψ η) (y : N') :
    y ∈ G0 ↔ ∃ η ∈ G, τ • y = ψ η := by
  constructor
  · intro hy
    obtain ⟨η, e⟩ := hT y (hG0T hy)
    refine ⟨P η, hPG η, ?_⟩
    rw [← hψP, ← e, hτP, hP0id y hy]
  · rintro ⟨η, hη, e⟩
    have h1 : τ • (y - P0 y) = 0 := by
      rw [smul_sub, ← hτP, e, hψP, hPid η hη, sub_self]
    rw [sub_eq_zero.mp (hreg _ h1)]
    exact hP0G y

/-- Lemma K-ω, the map `ψ`, in the degrees `(m, 0)`. -/
theorem reesOmegaPsiFineZero : Spec.ReesOmegaPsiFineZero.{u, v} := by
  intro k _ A _ _ _ ι _ _ 𝒜 _ r _ ω hr hsm hfix τ inc hτ hinc d hd
  let := stepCoarseGradedAlgebra 𝒜 ω
  let := reesFineGradedAlgebra 𝒜 ω 1
  obtain ⟨ψτ, hψ, hinj, hiff⟩ := RationalOmega4.reesOmegaPsiDegreeZero.{u} k A r
    (stepCoarse 𝒜 ω) hr hsm hfix τ inc hτ hinc d hd
  have hB : Algebra.Smooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) :=
    extendedWeightedReesSmooth k A r (stepCoarse 𝒜 ω) hsm
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin (stepCoarse 𝒜 ω) 1) := hB.1
  obtain rfl : τ = reesTau (stepCoarse 𝒜 ω) := Subtype.ext (by
    rw [hτ]
    change (T (-1) : A[T;T⁻¹]) = T (-((1 : ℕ) : ℤ))
    rw [Nat.cast_one])
  refine ⟨ψτ, hψ, hinj, fun m y => ?_⟩
  exact psi_fine_iff (reesTau (stepCoarse 𝒜 ω)) ψτ (kaehlerProj k 𝒜 d m)
    (kaehlerProj k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, 0))
    (kaehlerProj k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, -1))
    (kaehlerTopPiece k 𝒜 d m)
    (kaehlerTopPiece k (reesFinePiece 𝒜 ω 1) (d + 1) (m, 0))
    (kaehlerTopPiece k (reesTPiece (stepCoarse 𝒜 ω) 1) (d + 1) 0)
    (kaehlerProj_mem k 𝒜 d m)
    (fun η hη => by rw [kaehlerProj_of_mem k 𝒜 d m m hη, ite_eq_left rfl])
    (kaehlerProj_mem k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, 0))
    (fun y hy => by
      rw [kaehlerProj_of_mem k (reesFineSubmodule 𝒜 ω 1) (d + 1) (m, 0) (m, 0) hy,
        ite_eq_left rfl])
    (fun y => by
      have h := kaehlerProj_smul k (reesFineSubmodule 𝒜 ω 1) (d + 1) (0, -1)
        (tau_mem_fine 𝒜 ω hτ) (m, 0) y
      have e : ((0, -1) + (m, 0) : ι × ℤ) = (m, -1) := by simp
      rwa [e] at h)
    (psi_proj 𝒜 ω hτ hinc ψτ hψ m)
    (fun z hz => reesTau_pow_smul_eq_zero (stepCoarse 𝒜 ω) (d + 1) 1 z (by rwa [pow_one]))
    (kaehlerTopPiece_fine_le_t k 𝒜 ω (d + 1) (m, 0))
    (fun y hy => (hiff y).mp hy) y

end QHKernels.RationalOmega5

end
