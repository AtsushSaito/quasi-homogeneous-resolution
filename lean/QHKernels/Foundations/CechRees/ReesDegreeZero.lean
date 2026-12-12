module

/-
Foundations/CechRees/ReesDegreeZero.lean — lemma K (K-O) = (S-K) of
docs/notes-ja/rationality-route-c-2026-12-10.md §4.3, §11: target `reesCechDegreeZero`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Method.  Everything is done inside the fraction field `F` of `A`: the `t`-degree-`0` part of
`A′[1/y_σ]` is the subgroup `reesAmb 𝒜 ι a e 0 σ = ⋃_m a_σ^{-m} I_{m e_σ} ⊆ F` (ReesEmbed.lean).
* `reesAmb_mono`, `reesAmb_mul`, `reesAmb_pole`, `reesAmb_swap`: the family is increasing and
  multiplicative, and adding to the family an element `a_{j₀} = Σ t_i a_i` with
  `t_i ∈ I_{e_{j₀} - e_i}` does not change exactness (`ambCechInsertIff`, T1-b).
* `amb_exact_of_local_model`: for an algebra `B` with a global local model, exactness for the
  coordinates `f_i` (`reesCechLocalModel`) is carried to any homogeneous generators of the ideal
  of the fixed locus: both families are put in one family indexed by `J ⊕ₗ {i // w i ≠ 0}`,
  the second is added to the first and then the first is removed, one element at a time.
* `algebraMap_mem_reesI_away`, `exists_pow_mul_of_mem_reesI_away`: `I_n(A_h) = I_n(A) A_h`.
* `fixed_prime_step`: at a prime containing `I`, with `h` from `linearisation`: a cocycle
  becomes a coboundary after multiplication by a power of `h`.
* `reesCechDegreeZero`: local-to-global over the primes of `A` (`ambCechExactOfLocal`); at a
  prime not containing `I` some `a_j` is outside it and `ambCechUnitHomotopy` applies (T1-a).
The generators `a_j = 0` are left out through the set `U` of `AmbCechExactOn`.
Not used: `2 ≤ r`, `c j ≠ 0`, and that `k` is a field (a commutative ring would do).
-/

public import QHKernels.Foundations.CechRees.ReesLocalModel
public import QHKernels.Foundations.CechRees.GeneralRadical
public import QHKernels.Resolution.ReesCoords

@[expose] public section

namespace QHKernels.CechRees

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC

universe u

/-! ### The family `reesAmb` is increasing and multiplicative -/

section Family

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) {K : Type*} [CommRing K] (ι : A →+* K) {J : Type}
  {y : J → weightedReesAdjoin 𝒜 1} {a : J → A} {e : J → ℤ}

theorem mem_reesI_of_coe (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (j : J) :
    a j ∈ reesI 𝒜 (e j) := by
  rw [mem_reesI, ← hy j]
  exact (y j).2

theorem reesAmb_mono (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (n : ℤ)
    {σ τ : Finset J} (h : σ ⊆ τ) : reesAmb 𝒜 ι a e n σ ≤ reesAmb 𝒜 ι a e n τ := by
  classical
  intro z hz
  obtain ⟨m, x, hx, e1⟩ := (mem_reesAmb 𝒜 ι hy).mp hz
  refine (mem_reesAmb 𝒜 ι hy).mpr ⟨m, (∏ i ∈ τ \ σ, a i) ^ m * x, ?_, ?_⟩
  · refine reesI_anti 𝒜 (le_of_eq ?_) (reesI_mul_mem 𝒜 (prod_pow_mem_reesI 𝒜 hy (τ \ σ) m) hx)
    rw [← Finset.sum_sdiff h]
    ring
  · rw [← Finset.prod_sdiff h, map_mul, map_mul, map_pow, mul_pow, ← e1]
    ring

theorem reesAmb_mul (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) {n n' : ℤ}
    {σ τ : Finset J} [DecidableEq J] {z z' : K} (hz : z ∈ reesAmb 𝒜 ι a e n σ)
    (hz' : z' ∈ reesAmb 𝒜 ι a e n' τ) : z * z' ∈ reesAmb 𝒜 ι a e (n + n') (σ ∪ τ) := by
  obtain ⟨m, x, hx, e1⟩ := (mem_reesAmb 𝒜 ι hy).mp
    (reesAmb_mono 𝒜 ι hy n Finset.subset_union_left hz)
  obtain ⟨m', x', hx', e1'⟩ := (mem_reesAmb 𝒜 ι hy).mp
    (reesAmb_mono 𝒜 ι hy n' (Finset.subset_union_right (s₁ := σ)) hz')
  refine (mem_reesAmb 𝒜 ι hy).mpr ⟨m + m', x * x', ?_, ?_⟩
  · refine reesI_anti 𝒜 (le_of_eq ?_) (reesI_mul_mem 𝒜 hx hx')
    push_cast
    ring
  · rw [map_mul, ← e1, ← e1', pow_add]
    ring

theorem one_mem_reesAmb (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) :
    (1 : K) ∈ reesAmb 𝒜 ι a e 0 ∅ :=
  (mem_reesAmb 𝒜 ι hy).mpr ⟨0, 1, by simpa using one_mem_reesI 𝒜, by simp⟩

theorem reesAmb_image {J' : Type} [DecidableEq J'] (g : J → J') (hg : Function.Injective g)
    (a' : J' → A) (e' : J' → ℤ) (n : ℤ) (σ : Finset J) :
    reesAmb 𝒜 ι a' e' n (σ.image g) = reesAmb 𝒜 ι (fun j => a' (g j)) (fun j => e' (g j)) n σ := by
  unfold reesAmb
  rw [Finset.prod_image fun i _ j _ h => hg h, Finset.sum_image fun i _ j _ h => hg h]

theorem ambCechReindex' {F : Type*} [AddCommGroup F] {J' : Type} [LinearOrder J]
    [LinearOrder J'] [dec : DecidableEq J'] (g : J → J') (hg : StrictMono g) (U : Finset J)
    (S : Finset J' → AddSubgroup F) (p : ℕ) :
    AmbCechExactOn (U.image g) S p ↔ AmbCechExactOn U (fun σ => S (σ.image g)) p := by
  have hdec : dec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  exact ambCechReindex F J J' g hg U S p

/-- The pole condition of `AmbCechInsertIff` for the family `reesAmb`. -/
theorem reesAmb_pole [DecidableEq J] (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j))
    {j₀ i : J} {ρ : Finset J} (hj₀ : j₀ ∉ insert i ρ) (hi : i ∉ ρ) {t : A}
    (ht : t ∈ reesI 𝒜 (e j₀ - e i)) {inv : K} (hinv : ι (a j₀) * inv = 1) {z : K}
    (hz : z ∈ reesAmb 𝒜 ι a e 0 (insert j₀ (insert i ρ))) :
    ∃ m : ℕ, (ι (t * a i) * inv) ^ m * z ∈ reesAmb 𝒜 ι a e 0 (insert j₀ ρ) := by
  have hj₀ρ : j₀ ∉ ρ := fun h => hj₀ (Finset.mem_insert_of_mem h)
  obtain ⟨m, x, hx, e1⟩ := (mem_reesAmb 𝒜 ι hy).mp hz
  rw [Finset.prod_insert hj₀, Finset.prod_insert hi, map_mul, map_mul] at e1
  rw [Finset.sum_insert hj₀, Finset.sum_insert hi] at hx
  refine ⟨m, (mem_reesAmb 𝒜 ι hy).mpr ⟨m + m, t ^ m * x * (∏ l ∈ ρ, a l) ^ m, ?_, ?_⟩⟩
  · refine reesI_anti 𝒜 (le_of_eq ?_) (reesI_mul_mem 𝒜 (reesI_mul_mem 𝒜 (pow_mem_reesI 𝒜 ht m) hx)
      (prod_pow_mem_reesI 𝒜 hy ρ m))
    rw [Finset.sum_insert hj₀ρ]
    push_cast
    ring
  · have hq : ι (a j₀) ^ m * inv ^ m = 1 := by rw [← mul_pow, hinv, one_pow]
    rw [Finset.prod_insert hj₀ρ]
    simp only [map_mul, map_pow]
    linear_combination (ι t ^ m * ι (∏ l ∈ ρ, a l) ^ m) * e1 +
      (ι t ^ m * ι (∏ l ∈ ρ, a l) ^ (m + m) * ι (a i) ^ m * ι (a j₀) ^ m * z) * hq

/-- (T1-b for the pieces of a weighted Rees algebra.)  If `a_{j₀} = Σ_{i ∈ U} t_i a_i` with
`t_i ∈ I_{e_{j₀} - e_i}` and `a_{j₀}` is a unit of `K`, the complexes in `t`-degree `0` on
`U ∪ {j₀}` and on `U` are exact at the same positions. -/
theorem reesAmb_swap [LinearOrder J] [Fintype J] [dec : DecidableEq J]
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (U : Finset J) {j₀ : J} (hj₀ : j₀ ∉ U)
    (hunit : IsUnit (ι (a j₀))) (t : J → A) (ht : ∀ i ∈ U, t i ∈ reesI 𝒜 (e j₀ - e i))
    (hsum : a j₀ = ∑ i ∈ U, t i * a i) (p : ℕ) :
    AmbCechExactOn (insert j₀ U) (reesAmb 𝒜 ι a e 0) p ↔
      AmbCechExactOn U (reesAmb 𝒜 ι a e 0) p := by
  have hdec : dec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  obtain ⟨inv, hinv⟩ := hunit.exists_right_inv
  refine ambCechInsertIff K J U _ j₀ (fun i => ι (t i * a i) * inv) hj₀
    (fun σ τ h => reesAmb_mono 𝒜 ι hy 0 h)
    (fun σ τ z hz z' hz' => by simpa using reesAmb_mul 𝒜 ι hy hz hz')
    (one_mem_reesAmb 𝒜 ι hy) ?_ ?_ ?_ p
  · intro i hi
    refine (mem_reesAmb 𝒜 ι hy).mpr ⟨1, t i * a i, ?_, ?_⟩
    · refine reesI_anti 𝒜 (le_of_eq ?_) (reesI_mul_mem 𝒜 (ht i hi) (mem_reesI_of_coe 𝒜 hy i))
      simp
    · rw [Finset.prod_singleton, pow_one]
      linear_combination ι (t i * a i) * hinv
  · rw [← Finset.sum_mul, ← map_sum, ← hsum, hinv]
  · intro i hi ρ hρ hiρ z hz
    have hj₀' : j₀ ∉ insert i ρ := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hj₀ hi
      · exact hj₀ (hρ h)
    exact reesAmb_pole 𝒜 ι hy hj₀' hiρ (ht i hi) hinv hz

end Family

/-! ### Homogeneous coefficients -/

section Homogeneous

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

theorem proj_mem_reesI_sub (c d : ZMod r) (t : A) :
    GradedAlgebra.proj 𝒜 (c - d) t ∈ reesI 𝒜 ((c.val : ℤ) - d.val) := by
  have ht' : GradedAlgebra.proj 𝒜 (c - d) t ∈ 𝒜 (c - d) := by
    rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _
  refine reesI_anti 𝒜 ?_ (C_mul_T_mem_rees 𝒜 1 ht')
  by_cases hle : d.val ≤ c.val
  · rw [ZMod.val_sub hle]
    omega
  · omega

omit [NeZero r] in
theorem eq_sum_proj_mul {L : Type*} (s : Finset L) (g : L → A) (d : L → ZMod r)
    (hg : ∀ l, g l ∈ 𝒜 (d l)) {x : A} {c : ZMod r} (hx : x ∈ 𝒜 c) (t : L → A)
    (hsum : ∑ l ∈ s, t l * g l = x) :
    x = ∑ l ∈ s, GradedAlgebra.proj 𝒜 (c - d l) (t l) * g l := by
  have hx' : x = GradedAlgebra.proj 𝒜 c x := by simp [proj_of_mem 𝒜 hx]
  rw [hx', ← hsum, map_sum]
  exact Finset.sum_congr rfl fun l _ => proj_mul_of_mem_right 𝒜 (hg l) c (t l)

omit [NeZero r] in
theorem rees_le_gradSub {z : A[T;T⁻¹]} (hz : z ∈ weightedReesAdjoin 𝒜 1) :
    z ∈ gradSub (reesI 𝒜) := by
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨c, a, ha, rfl⟩
    · exact AddSubgroup.subset_closure ⟨-1, 1,
        reesI_anti 𝒜 (by norm_num) (one_mem_reesI 𝒜), by simp⟩
    · exact AddSubgroup.subset_closure ⟨_, a, C_mul_T_mem_rees 𝒜 1 ha, rfl⟩
  | algebraMap c =>
    refine AddSubgroup.subset_closure ⟨0, algebraMap k A c, ?_, ?_⟩
    · simpa using reesI_smul_mem 𝒜 (algebraMap k A c) (one_mem_reesI 𝒜)
    · rw [T_zero, mul_one]
      rfl
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz =>
    exact gradSub_mul _ (fun m m' x x' hx hx' => reesI_mul_mem 𝒜 hx hx') hy hz

omit [NeZero r] in
theorem coeff_mem_reesI {z : A[T;T⁻¹]} (hz : z ∈ weightedReesAdjoin 𝒜 1) (m : ℤ) :
    z.coeff m ∈ reesI 𝒜 m :=
  coeff_mem_of_mem_gradSub _ (rees_le_gradSub 𝒜 hz) m

end Homogeneous

/-! ### Change of generators in the presence of a local model -/

section Change

variable (k : Type u) [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {r : ℕ} [NeZero r]
  (ℬ : ZMod r → Submodule k B) [GradedAlgebra ℬ] {N : ℕ} (w : Fin N → ZMod r)
  [Algebra (MvPolynomial (Fin N) k) B] [IsScalarTower k (MvPolynomial (Fin N) k) B]

attribute [local instance] lauAlgebra in
omit [Algebra k B] [NeZero r] [IsScalarTower k (MvPolynomial (Fin N) k) B] in
theorem algebraMap_X_ne_zero [Nontrivial B] [Module.Flat (MvPolynomial (Fin N) k) B] (i : Fin N) :
    algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ≠ 0 := by
  intro h0
  have hu : IsUnit (incB k B N (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i))) := by
    rw [incB_algebraMap, toL_X]
    exact isUnit_incL_single k _
  rw [h0, map_zero] at hu
  have h01 : incB k B N 1 = incB k B N 0 := by
    rw [map_zero, map_one]
    exact (isUnit_zero_iff.mp hu).symm
  exact one_ne_zero (incB_injective k h01)

/-- In a graded algebra with a (global) local model, mapping injectively to a field `F`: the
complex in `t`-degree `0` on any homogeneous generators `aB j` of the ideal of the fixed locus
is exact (the zero generators are left out). -/
theorem amb_exact_of_local_model {F : Type u} [Field F] (ιB : B →+* F)
    (hιB : Function.Injective ιB)
    (hf : ∀ i, algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i) ∈ ℬ (w i))
    (hI : fixedIdeal ℬ = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)))
    (hE : Algebra.Etale (MvPolynomial (Fin N) k) B) (hne : ∃ i, w i ≠ 0)
    {J : Type} [LinearOrder J] [Fintype J] (c : J → ZMod r) (aB : J → B)
    (ha : ∀ j, aB j ∈ ℬ (c j)) (hspan : Ideal.span (Set.range aB) = fixedIdeal ℬ)
    (U : Finset J) (hU : ∀ j, j ∈ U ↔ aB j ≠ 0) (p : ℕ) :
    AmbCechExactOn U (reesAmb ℬ ιB aB (fun j => ((c j).val : ℤ)) 0) p := by
  classical
  have hflat : Module.Flat (MvPolynomial (Fin N) k) B := inferInstance
  have hnt : Nontrivial B := ⟨⟨0, 1, fun h => by
    have := congrArg ιB h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  let aF : {i : Fin N // w i ≠ 0} → B :=
    fun i => algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i.1)
  let eF : {i : Fin N // w i ≠ 0} → ℤ := fun i => ((w i.1).val : ℤ)
  let e : J → ℤ := fun j => ((c j).val : ℤ)
  let yF : {i : Fin N // w i ≠ 0} → weightedReesAdjoin ℬ 1 :=
    fun i => ⟨C (aF i) * T (eF i), C_mul_T_mem_rees ℬ 1 (hf i.1)⟩
  let yB : J → weightedReesAdjoin ℬ 1 := fun j => ⟨C (aB j) * T (e j), C_mul_T_mem_rees ℬ 1 (ha j)⟩
  have hyF : ∀ i, (yF i : B[T;T⁻¹]) = C (aF i) * T (eF i) := fun _ => rfl
  have hsumpos : -(∑ i : {i : Fin N // w i ≠ 0}, ((w i.1).val : ℤ)) < 0 := by
    obtain ⟨i, hi⟩ := hne
    have : 0 < ∑ i : {i : Fin N // w i ≠ 0}, ((w i.1).val : ℤ) :=
      Finset.sum_pos' (fun i _ => Int.natCast_nonneg _)
        ⟨⟨i, hi⟩, Finset.mem_univ _, by exact_mod_cast ZMod.val_pos.mpr hi⟩
    omega
  have hunitF : ∀ i ∈ (Finset.univ : Finset {i : Fin N // w i ≠ 0}), IsUnit (ιB (aF i)) :=
    fun i _ => IsUnit.mk0 _ fun h =>
      algebraMap_X_ne_zero k i.1 (hιB (h.trans (map_zero ιB).symm))
  have hF : ∀ p, AmbCechExactOn Finset.univ (reesAmb ℬ ιB aF eF 0) p := by
    intro p
    obtain ⟨φ, h1, h2, h3⟩ := exists_rees_embedding ℬ ιB hιB hyF Finset.univ hunitF
    exact (locCechExactIffAmb.{u, u, u, u} _ _ yF _ _ F F[T;T⁻¹] Finset.univ φ (ambT 0) _ h1 h2
      (fun σ h => absurd (Finset.subset_univ σ) h) (ambT_injective 0)
      (fun σ hσ => h3 0 σ hσ) p).mp
      (reesCechLocalModel k B r ℬ N w hf hI hE yF hyF 0 hsumpos p)
  -- the union of the two families
  let inl' : J → J ⊕ₗ {i : Fin N // w i ≠ 0} := fun j => toLex (Sum.inl j)
  let inr' : {i : Fin N // w i ≠ 0} → J ⊕ₗ {i : Fin N // w i ≠ 0} := fun i => toLex (Sum.inr i)
  have hinl : StrictMono inl' := Sum.Lex.inl_strictMono
  have hinr : StrictMono inr' := Sum.Lex.inr_strictMono
  let ap : J ⊕ₗ {i : Fin N // w i ≠ 0} → B := fun x => Sum.elim aB aF (ofLex x)
  let ep : J ⊕ₗ {i : Fin N // w i ≠ 0} → ℤ := fun x => Sum.elim e eF (ofLex x)
  let yp : J ⊕ₗ {i : Fin N // w i ≠ 0} → weightedReesAdjoin ℬ 1 :=
    fun x => Sum.elim yB yF (ofLex x)
  have hyp : ∀ x, (yp x : B[T;T⁻¹]) = C (ap x) * T (ep x) := by
    intro x
    rcases x with j | i <;> rfl
  let V : Finset (J ⊕ₗ {i : Fin N // w i ≠ 0}) := Finset.univ.image inr'
  have h_i : ∀ p, AmbCechExactOn V (reesAmb ℬ ιB ap ep 0) p := fun p =>
    (ambCechReindex' inr' hinr Finset.univ (reesAmb ℬ ιB ap ep 0) p).mpr (by
      have hfam : (fun σ : Finset {i : Fin N // w i ≠ 0} =>
          reesAmb ℬ ιB ap ep 0 (σ.image inr')) = reesAmb ℬ ιB aF eF 0 :=
        funext fun σ => reesAmb_image ℬ ιB inr' hinr.injective ap ep 0 σ
      rw [hfam]
      exact hF p)
  have h_ii : ∀ T : Finset J, T ⊆ U → ∀ p,
      AmbCechExactOn (T.image inl' ∪ V) (reesAmb ℬ ιB ap ep 0) p := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ p
      rw [Finset.image_empty, Finset.empty_union]
      exact h_i p
    | insert j T hjT ih =>
      intro hT p
      have hjU : j ∈ U := hT (Finset.mem_insert_self _ _)
      have hTU : T ⊆ U := (Finset.subset_insert _ _).trans hT
      rw [Finset.image_insert, Finset.insert_union]
      have hmem : aB j ∈ Ideal.span (Set.range aF) := by
        rw [← hI, ← hspan]
        exact Ideal.subset_span ⟨j, rfl⟩
      obtain ⟨s, hs⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
      have hs' := eq_sum_proj_mul ℬ Finset.univ aF (fun i : {i : Fin N // w i ≠ 0} => w i.1)
        (fun i => hf i.1) (ha j) s hs
      let t : J ⊕ₗ {i : Fin N // w i ≠ 0} → B := fun x => Sum.elim (fun _ => 0)
        (fun i : {i : Fin N // w i ≠ 0} => GradedAlgebra.proj ℬ (c j - w i.1) (s i)) (ofLex x)
      refine (reesAmb_swap ℬ ιB hyp (T.image inl' ∪ V) (j₀ := inl' j) ?_ ?_ t ?_ ?_ p).mpr (ih hTU p)
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨j', hj', e'⟩ := Finset.mem_image.mp h
          exact hjT (hinl.injective e' ▸ hj')
        · obtain ⟨i, _, e'⟩ := Finset.mem_image.mp h
          exact Sum.inr_ne_inl (toLex.injective e')
      · exact IsUnit.mk0 _ fun h => (hU j).mp hjU (hιB (h.trans (map_zero ιB).symm))
      · intro x _
        rcases x with j' | i
        · exact zero_mem _
        · exact proj_mem_reesI_sub ℬ (c j) (w i.1) (s i)
      · rw [← Finset.sum_subset (Finset.subset_union_right : V ⊆ T.image inl' ∪ V) ?_]
        · rw [Finset.sum_image fun i _ i' _ h => hinr.injective h]
          exact hs'
        · intro x _ hxV
          rcases x with j' | i
          · exact zero_mul _
          · exact absurd (Finset.mem_image_of_mem inr' (Finset.mem_univ i)) hxV
  have h_iii : ∀ T₂ : Finset {i : Fin N // w i ≠ 0}, ∀ p,
      AmbCechExactOn (U.image inl' ∪ T₂.image inr') (reesAmb ℬ ιB ap ep 0) p ↔
        AmbCechExactOn (U.image inl') (reesAmb ℬ ιB ap ep 0) p := by
    intro T₂
    induction T₂ using Finset.induction_on with
    | empty =>
      intro p
      rw [Finset.image_empty, Finset.union_empty]
    | insert i T₂ hiT ih =>
      intro p
      rw [Finset.image_insert, Finset.union_insert]
      have hmem : aF i ∈ Ideal.span (Set.range aB) := by
        rw [hspan]
        exact mem_fixedIdeal_of_mem ℬ i.2 (hf i.1)
      obtain ⟨s, hs⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
      have hs' := eq_sum_proj_mul ℬ Finset.univ aB c ha (hf i.1) s hs
      let t : J ⊕ₗ {i : Fin N // w i ≠ 0} → B := fun x => Sum.elim
        (fun j' : J => GradedAlgebra.proj ℬ (w i.1 - c j') (s j')) (fun _ => 0) (ofLex x)
      refine (reesAmb_swap ℬ ιB hyp (U.image inl' ∪ T₂.image inr') (j₀ := inr' i) ?_
        (hunitF i (Finset.mem_univ _)) t ?_ ?_ p).trans (ih p)
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨j', _, e'⟩ := Finset.mem_image.mp h
          exact Sum.inl_ne_inr (toLex.injective e')
        · obtain ⟨i', hi', e'⟩ := Finset.mem_image.mp h
          exact hiT (hinr.injective e' ▸ hi')
      · intro x _
        rcases x with j' | i'
        · exact proj_mem_reesI_sub ℬ (w i.1) (c j') (s j')
        · exact zero_mem _
      · have hz : ∀ j', j' ∉ U → aB j' = 0 := fun j' hj' => by
          by_contra h
          exact hj' ((hU j').mpr h)
        rw [← Finset.sum_subset (Finset.subset_union_left :
          U.image inl' ⊆ U.image inl' ∪ T₂.image inr') ?_]
        · rw [Finset.sum_image fun j _ j' _ h => hinl.injective h,
            Finset.sum_subset (Finset.subset_univ U) ?_]
          · exact hs'
          · intro j' _ hj'
            change _ * aB j' = 0
            rw [hz j' hj', mul_zero]
        · intro x _ hx
          rcases x with j' | i'
          · change _ * aB j' = 0
            rw [hz j' fun hj' => hx (Finset.mem_image_of_mem inl' hj'), mul_zero]
          · exact zero_mul _
  have h_iv := (h_iii Finset.univ p).mp (h_ii U (Finset.Subset.refl U) p)
  have h_v := (ambCechReindex' inl' hinl U (reesAmb ℬ ιB ap ep 0) p).mp h_iv
  have hfam : (fun σ : Finset J => reesAmb ℬ ιB ap ep 0 (σ.image inl')) = reesAmb ℬ ιB aB e 0 :=
    funext fun σ => reesAmb_image ℬ ιB inl' hinl.injective ap ep 0 σ
  rw [hfam] at h_v
  exact h_v

end Change

/-! ### Localisation at an element of degree `0` -/

section Away

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜] {h : A} (hh : h ∈ 𝒜 0)

theorem algebraMap_mem_reesI_away {m : ℤ} {x : A} (hx : x ∈ reesI 𝒜 m) :
    algebraMap A (Localization.Away h) x ∈ reesI (awayPiece 𝒜 hh) m := by
  rw [mem_reesI, ← laurentAway_C_mul_T (k := k)]
  exact laurentAway_mem 𝒜 hh hx

theorem exists_pow_mul_of_mem_reesI_away {m : ℤ} {x' : Localization.Away h}
    (hx : x' ∈ reesI (awayPiece 𝒜 hh) m) :
    ∃ (n : ℕ) (x : A), x ∈ reesI 𝒜 m ∧
      x' * algebraMap A (Localization.Away h) h ^ n = algebraMap A (Localization.Away h) x := by
  obtain ⟨n, x₀, hx₀, e⟩ := rees_away_le_awayZ (k := k) 𝒜 hh hx
  refine ⟨n, x₀.coeff m, coeff_mem_reesI 𝒜 hx₀ m, ?_⟩
  have hl : C x' * T m * C (algebraMap A (Localization.Away h) h) ^ n =
      C (x' * algebraMap A (Localization.Away h) h ^ n) * T m := by
    rw [map_mul, map_pow]
    ring
  rw [hl, ← single_eq_C_mul_T] at e
  have e' : (AddMonoidAlgebra.single m (x' * algebraMap A (Localization.Away h) h ^ n) :
      (Localization.Away h)[T;T⁻¹]).coeff m = (laurentAway k h x₀).coeff m :=
    congrArg (fun z : (Localization.Away h)[T;T⁻¹] => z.coeff m) e
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at e'
  have hr : (laurentAway k h x₀).coeff m = algebraMap A (Localization.Away h) (x₀.coeff m) := by
    simp [laurentAway, AddMonoidAlgebra.coeff_mapAlgHom]
  exact e'.trans hr

end Away

/-! ### The step at a prime containing the ideal of the fixed locus -/

theorem fixed_prime_step {k : Type u} [CommRing k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    (hI : fixedIdeal 𝒜 ≠ ⊥) {h : A} (hh : h ∈ 𝒜 0) (hh0 : h ≠ 0) (N : ℕ) (w : Fin N → ZMod r)
    (f : Fin N → A) (hf : ∀ i, f i ∈ 𝒜 (w i))
    (hét : ((algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom).Etale)
    (hIh : Ideal.map (algebraMap A (Localization.Away h)) (fixedIdeal 𝒜) =
      Ideal.span (Set.range fun i : {i // w i ≠ 0} => algebraMap A (Localization.Away h) (f i)))
    {J : Type} [LinearOrder J] [Fintype J] (c : J → ZMod r) (a : J → A)
    (ha : ∀ j, a j ∈ 𝒜 (c j)) (hspan : Ideal.span (Set.range a) = fixedIdeal 𝒜)
    (y : J → weightedReesAdjoin 𝒜 1)
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T ((c j).val : ℤ))
    (U : Finset J) (hU : ∀ j, j ∈ U ↔ a j ≠ 0) (p : ℕ)
    (c' : Finset J → FractionRing A)
    (hc'S : ∀ σ, c' σ ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a
      (fun j => ((c j).val : ℤ)) 0 σ)
    (hc'p : ∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c' σ = 0)
    (hdc' : ∀ τ, τ ⊆ U → ambCechD c' τ = 0) :
    ∃ (m : ℕ) (b : Finset J → FractionRing A),
      (∀ σ, b σ ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a (fun j => ((c j).val : ℤ)) 0 σ) ∧
      (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
      ∀ τ, τ ⊆ U → ambCechD b τ = h ^ m • c' τ := by
  classical
  have hιA : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  let ρ : MvPolynomial (Fin N) k →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp
      (MvPolynomial.aeval f : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom
  let : Algebra (MvPolynomial (Fin N) k) (Localization.Away h) := ρ.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin N) k) (Localization.Away h) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap k (Localization.Away h) x =
        algebraMap A (Localization.Away h) (MvPolynomial.aeval f (algebraMap k _ x))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hX : ∀ i, algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i) =
      algebraMap A (Localization.Away h) (f i) := fun i => by
    change algebraMap A (Localization.Away h) (MvPolynomial.aeval f (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  have hE : Algebra.Etale (MvPolynomial (Fin N) k) (Localization.Away h) := hét
  have hf' : ∀ i, algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i) ∈
      awayPiece 𝒜 hh (w i) := fun i => by
    rw [hX]
    exact algebraMap_mem_awayPiece 𝒜 hh (hf i)
  have hI' : fixedIdeal (awayPiece 𝒜 hh) = Ideal.span (Set.range fun i : {i // w i ≠ 0} =>
      algebraMap (MvPolynomial (Fin N) k) (Localization.Away h) (MvPolynomial.X i)) := by
    rw [fixedIdeal_awayPiece, hIh]
    simp only [hX]
  have hhu : IsUnit (algebraMap A (FractionRing A) h) :=
    IsUnit.mk0 _ fun e => hh0 (hιA (e.trans (map_zero _).symm))
  let ιB : Localization.Away h →+* FractionRing A := IsLocalization.Away.lift h hhu
  have hιBA : ∀ x, ιB (algebraMap A (Localization.Away h) x) = algebraMap A (FractionRing A) x :=
    fun x => IsLocalization.Away.lift_eq h hhu x
  have hιB : Function.Injective ιB := by
    refine (injective_iff_map_eq_zero ιB).mpr fun z hz => ?_
    obtain ⟨n, x, e⟩ := IsLocalization.Away.surj h z
    have e' := congrArg ιB e
    rw [map_mul, hz, zero_mul, hιBA] at e'
    have hx0 : x = 0 := hιA (e'.symm.trans (map_zero _).symm)
    rw [hx0, map_zero] at e
    have hu : IsUnit (algebraMap A (Localization.Away h) h ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit h).pow n
    exact (hu.mul_left_eq_zero).mp e
  have hinjAB : Function.Injective (algebraMap A (Localization.Away h)) := fun x x' e =>
    hιA (by rw [← hιBA, ← hιBA, e])
  have hne : ∃ i, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hI ((Ideal.map_eq_bot_iff_of_injective hinjAB).mp ?_)
    rw [hIh, Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact absurd (hall i.1) i.2
  let e : J → ℤ := fun j => ((c j).val : ℤ)
  let aB : J → Localization.Away h := fun j => algebraMap A (Localization.Away h) (a j)
  have ha' : ∀ j, aB j ∈ awayPiece 𝒜 hh (c j) := fun j => algebraMap_mem_awayPiece 𝒜 hh (ha j)
  have hspan' : Ideal.span (Set.range aB) = fixedIdeal (awayPiece 𝒜 hh) := by
    rw [fixedIdeal_awayPiece, ← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  have hU' : ∀ j, j ∈ U ↔ aB j ≠ 0 := fun j =>
    (hU j).trans (not_congr (map_eq_zero_iff _ hinjAB).symm)
  have hex := amb_exact_of_local_model k (awayPiece 𝒜 hh) w ιB hιB hf' hI' hE hne c aB ha' hspan'
    U hU' p
  let yB : J → weightedReesAdjoin (awayPiece 𝒜 hh) 1 :=
    fun j => ⟨C (aB j) * T (e j), C_mul_T_mem_rees (awayPiece 𝒜 hh) 1 (ha' j)⟩
  have hyB : ∀ j, (yB j : (Localization.Away h)[T;T⁻¹]) = C (aB j) * T (e j) := fun _ => rfl
  have hprod : ∀ σ : Finset J, ιB (∏ i ∈ σ, aB i) =
      algebraMap A (FractionRing A) (∏ i ∈ σ, a i) := fun σ => by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => hιBA (a i)
  have hstab : ∀ (b : A) (σ : Finset J),
      ∀ z ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a e 0 σ,
        b • z ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a e 0 σ := fun b σ z hz => by
    rw [Algebra.smul_def]
    exact reesAmb_mul_mem 𝒜 _ hy b hz
  have hsub : ∀ σ, reesAmb 𝒜 (algebraMap A (FractionRing A)) a e 0 σ ≤
      reesAmb (awayPiece 𝒜 hh) ιB aB e 0 σ := by
    intro σ z hz
    obtain ⟨m, x, hx, e1⟩ := (mem_reesAmb 𝒜 _ hy).mp hz
    refine (mem_reesAmb (awayPiece 𝒜 hh) ιB hyB).mpr
      ⟨m, algebraMap A (Localization.Away h) x, algebraMap_mem_reesI_away (k := k) 𝒜 hh hx, ?_⟩
    rw [hprod, hιBA]
    exact e1
  obtain ⟨b, hb1, hb2, hb3⟩ := hex c' (fun σ => hsub σ (hc'S σ)) hc'p hdc'
  have hn : ∀ σ, ∃ n : ℕ, algebraMap A (FractionRing A) h ^ n * b σ ∈
      reesAmb 𝒜 (algebraMap A (FractionRing A)) a e 0 σ := by
    intro σ
    obtain ⟨m, x', hx', e1⟩ := (mem_reesAmb (awayPiece 𝒜 hh) ιB hyB).mp (hb1 σ)
    obtain ⟨n, x, hx, e2⟩ := exists_pow_mul_of_mem_reesI_away (k := k) 𝒜 hh hx'
    refine ⟨n, (mem_reesAmb 𝒜 _ hy).mpr ⟨m, x, hx, ?_⟩⟩
    have e2' := congrArg ιB e2
    rw [map_mul, map_pow, hιBA, hιBA] at e2'
    rw [hprod] at e1
    linear_combination (algebraMap A (FractionRing A) h ^ n) * e1 + e2'
  choose nf hnf using hn
  refine ⟨∑ σ ∈ U.powerset, nf σ, h ^ (∑ σ ∈ U.powerset, nf σ) • b, fun σ => ?_, fun σ hσ => ?_,
    fun τ hτ => ?_⟩
  · by_cases hσ : σ ⊆ U
    · have hle : nf σ ≤ ∑ σ ∈ U.powerset, nf σ :=
        Finset.single_le_sum (f := nf) (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr hσ)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [Pi.smul_apply, hd, pow_add, mul_comm, mul_smul]
      refine hstab _ σ _ ?_
      rw [Algebra.smul_def, map_pow]
      exact hnf σ
    · rw [Pi.smul_apply, hb2 σ fun h' => hσ h'.1, smul_zero]
      exact zero_mem _
  · rw [Pi.smul_apply, hb2 σ hσ, smul_zero]
  · rw [ambCechD_smul, hb3 τ hτ]

/-! ### Target -/

theorem reesCechDegreeZero : ReesCechDegreeZero.{u} := by
  intro k _ A _ _ _ r _ 𝒜 _ _ hsm hI J _ _ c a _ ha hspan y hy p
  classical
  have hιA : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  let U : Finset J := Finset.univ.filter fun j => a j ≠ 0
  have hU : ∀ j, j ∈ U ↔ a j ≠ 0 := fun j => by simp [U]
  have hunit : ∀ j ∈ U, IsUnit (algebraMap A (FractionRing A) (a j)) := fun j hj =>
    IsUnit.mk0 _ fun h => (hU j).mp hj (hιA (h.trans (map_zero _).symm))
  obtain ⟨φ, h1, h2, h3⟩ := exists_rees_embedding 𝒜 (algebraMap A (FractionRing A)) hιA hy U hunit
  refine (locCechExactIffAmb.{u, u, u, u} _ _ y _ _ (FractionRing A) (FractionRing A)[T;T⁻¹] U φ
    (ambT 0) _ h1 h2 ?_ (ambT_injective 0) (fun σ hσ => h3 0 σ hσ) p).mpr ?_
  · intro σ hσ z
    obtain ⟨j, hjσ, hjU⟩ := Finset.not_subset.mp hσ
    exact locCechObj_eq_zero_of_zero 𝒜 hy hjσ (by
      by_contra h
      exact hjU ((hU j).mpr h)) z
  have hstab : ∀ (b : A) (σ : Finset J),
      ∀ z ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a (fun j => ((c j).val : ℤ)) 0 σ,
        b • z ∈ reesAmb 𝒜 (algebraMap A (FractionRing A)) a (fun j => ((c j).val : ℤ)) 0 σ :=
    fun b σ z hz => by
      rw [Algebra.smul_def]
      exact reesAmb_mul_mem 𝒜 _ hy b hz
  refine ambCechExactOfLocal.{u, u} A (FractionRing A) J U _ p hstab fun q hq => ?_
  by_cases hIq : fixedIdeal 𝒜 ≤ q
  · obtain ⟨h, hh, hhq, N, w, f, hf, hét, hIh⟩ := linearisation.{u} k A r 𝒜 hsm q hq hIq
    have hh0 : h ≠ 0 := fun h0 => hhq (h0 ▸ q.zero_mem)
    exact ⟨h, hhq, fixed_prime_step 𝒜 hI hh hh0 N w f hf hét hIh c a ha hspan y hy U hU p⟩
  · have hex : ∃ j, a j ∉ q := by
      by_contra hall
      push Not at hall
      refine hIq (hspan ▸ Ideal.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact hall j
    obtain ⟨j, hj⟩ := hex
    have hjU : j ∈ U := (hU j).mpr fun h0 => hj (h0 ▸ q.zero_mem)
    refine ⟨a j, hj, ambCechUnitHomotopy.{u, u} A (FractionRing A) J U _ p j (a j) hjU hstab ?_⟩
    intro σ _ hjσ z hz
    obtain ⟨m, x, hx, e1⟩ := (mem_reesAmb 𝒜 _ hy).mp hz
    refine ⟨m, (mem_reesAmb 𝒜 _ hy).mpr ⟨m, x, ?_, ?_⟩⟩
    · refine reesI_anti 𝒜 ?_ hx
      rw [Finset.sum_insert hjσ]
      have h0 : (0 : ℤ) ≤ m * ((c j).val : ℤ) :=
        mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      linarith
    · rw [Finset.prod_insert hjσ, map_mul] at e1
      rw [Algebra.smul_def, map_pow, ← e1]
      ring

end QHKernels.CechRees

end
