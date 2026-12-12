module

/-
Foundations/CechRees/ReesEmbed.lean — the localisations `A′[1/y_σ]` of a weighted Rees algebra
`A′ = weightedReesAdjoin 𝒜 1 ⊆ A[T;T⁻¹]` embedded in one Laurent ring `K[T;T⁻¹]` (`ι : A → K`
injective, the `ι (a j)` units), and the image of the `t`-degree pieces
(docs/notes-ja/rationality-route-c-2026-12-10.md §4.3; the analogue of `phi`, `phi_injective`,
`phi_res`, `map_phi_piece` of Foundations/CechRees/Monomial.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `ambT_injective`: `z ↦ z · T^n` is injective.
* `reesI_mul_mem`, `reesI_smul_mem`, `reesI_anti`, `prod_mem_reesI`: the ideals `I_n`.
* `mem_reesAmb`: the generating set of `reesAmb` is already a subgroup.
* `locCechObj_eq_zero_of_zero`: `A′[1/y_σ] = 0` if some `a j = 0`, `j ∈ σ`.
* `exists_rees_embedding`: the embeddings `φ σ : A′[1/y_σ] → K[T;T⁻¹]` for `σ ⊆ U`, compatible
  with the restriction maps, with `φ σ (piece n σ) = reesAmb n σ · T^n`.
-/
public import QHKernels.Foundations.CechRees.ReesAmb
public import QHKernels.Foundations.CechRees.Complex

@[expose] public section

namespace QHKernels.CechRees

open LaurentPolynomial
open QHKernels.Spec QHKernels.RouteC

/-! ### Localisation at the powers of one element, mapped to an algebra -/

section Generic

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S] (p : R)

theorem locPow_isUnit (hu : IsUnit (algebraMap R S p)) (s : Submonoid.powers p) :
    IsUnit (algebraMap R (Module.End R S) s) := by
  obtain ⟨s, m, rfl⟩ := s
  have h : IsUnit (algebraMap R S (p ^ m)) := by
    rw [map_pow]
    exact hu.pow m
  have := h.map (Algebra.lmul R S)
  rwa [AlgHom.commutes] at this

/-- `R[1/p] → S` when `p` is a unit of the `R`-algebra `S`. -/
noncomputable def locPowLift (hu : IsUnit (algebraMap R S p)) :
    LocalizedModule (Submonoid.powers p) R →ₗ[R] S :=
  LocalizedModule.lift (Submonoid.powers p) (Algebra.linearMap R S) (locPow_isUnit p hu)

theorem locPowLift_mk (hu : IsUnit (algebraMap R S p)) (m : R) :
    locPowLift p hu (LocalizedModule.mkLinearMap (Submonoid.powers p) R m) = algebraMap R S m :=
  LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers p)
    (Algebra.linearMap R S) (locPow_isUnit p hu)) m

theorem locPow_smul_mk (j : ℕ) (m : R) :
    p ^ j • (LocalizedModule.mk m (⟨p ^ j, ⟨j, rfl⟩⟩ : Submonoid.powers p) :
        LocalizedModule (Submonoid.powers p) R) =
      LocalizedModule.mkLinearMap (Submonoid.powers p) R m := by
  rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
  exact LocalizedModule.mk_cancel (⟨p ^ j, ⟨j, rfl⟩⟩ : Submonoid.powers p) m

theorem locPow_exists (z : LocalizedModule (Submonoid.powers p) R) :
    ∃ (j : ℕ) (m : R), p ^ j • z = LocalizedModule.mkLinearMap (Submonoid.powers p) R m := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨s, j, rfl⟩ := s
    exact ⟨j, m, locPow_smul_mk p j m⟩

end Generic

/-! ### `z ↦ z · T^n` -/

theorem ambT_injective {K : Type*} [CommRing K] (n : ℤ) :
    Function.Injective (ambT (K := K) n) := by
  intro z z' h
  rw [ambT_apply, ambT_apply] at h
  have h1 : (C z : K[T;T⁻¹]) = C z' := by
    have h0 := congrArg (fun q : K[T;T⁻¹] => q * T (-n)) h
    simp only [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] at h0
    exact h0
  have h2 := congrArg (fun q : K[T;T⁻¹] => q.coeff 0) h1
  simpa using h2

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {r : ℕ} (𝒜 : ZMod r → Submodule k A)

/-! ### The ideals `I_n` -/

theorem reesI_mul_mem {m n : ℤ} {x x' : A} (hx : x ∈ reesI 𝒜 m) (hx' : x' ∈ reesI 𝒜 n) :
    x * x' ∈ reesI 𝒜 (m + n) := by
  rw [mem_reesI] at hx hx' ⊢
  have e : (C (x * x') * T (m + n) : A[T;T⁻¹]) = (C x * T m) * (C x' * T n) := by
    rw [map_mul, T_add]
    ring
  rw [e]
  exact mul_mem hx hx'

theorem reesI_smul_mem [GradedAlgebra 𝒜] {n : ℤ} {x : A} (b : A) (hx : x ∈ reesI 𝒜 n) :
    b * x ∈ reesI 𝒜 n := by
  rw [mem_reesI] at hx ⊢
  rw [map_mul, mul_assoc]
  exact mul_mem (C_mem_rees_one 𝒜 b) hx

theorem reesI_anti {m n : ℤ} (h : m ≤ n) : reesI 𝒜 n ≤ reesI 𝒜 m := by
  intro x hx
  obtain ⟨d, rfl⟩ := Int.le.dest h
  rw [mem_reesI] at hx ⊢
  have e : (C x * T m : A[T;T⁻¹]) = (C x * T (m + d)) * T (-(d : ℤ)) := by
    rw [mul_assoc, ← T_add]
    congr 2
    ring
  rw [e]
  exact mul_mem hx (T_neg_nat_mem 𝒜 d)

section Family

variable {J : Type} (y : J → weightedReesAdjoin 𝒜 1) (a : J → A) (e : J → ℤ)

theorem coe_prod_rees (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (σ : Finset J) :
    ((∏ i ∈ σ, y i : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) =
      C (∏ i ∈ σ, a i) * T (∑ i ∈ σ, e i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, MulMemClass.coe_mul,
      ih, hy, map_mul, T_add]
    ring

theorem coe_prod_pow_rees (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (σ : Finset J)
    (m : ℕ) :
    (((∏ i ∈ σ, y i) ^ m : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) =
      C ((∏ i ∈ σ, a i) ^ m) * T (m * ∑ i ∈ σ, e i) := by
  rw [SubmonoidClass.coe_pow, coe_prod_rees 𝒜 y a e hy, mul_pow, ← map_pow, T_pow]

variable {y a e}

theorem prod_mem_reesI (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) {σ : Finset J} :
    ∏ i ∈ σ, a i ∈ reesI 𝒜 (∑ i ∈ σ, e i) := by
  rw [mem_reesI, ← coe_prod_rees 𝒜 y a e hy σ]
  exact SetLike.coe_mem _

theorem prod_pow_mem_reesI (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (σ : Finset J)
    (m : ℕ) : (∏ i ∈ σ, a i) ^ m ∈ reesI 𝒜 (m * ∑ i ∈ σ, e i) := by
  rw [mem_reesI, ← coe_prod_pow_rees 𝒜 y a e hy σ m]
  exact SetLike.coe_mem _

/-! ### `reesAmb` -/

theorem mem_reesAmb {K : Type*} [CommRing K] (ι : A →+* K)
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) {n : ℤ} {σ : Finset J} {z : K} :
    z ∈ reesAmb 𝒜 ι a e n σ ↔ ∃ (m : ℕ) (x : A), x ∈ reesI 𝒜 (n + m * ∑ i ∈ σ, e i) ∧
      ι (∏ i ∈ σ, a i) ^ m * z = ι x := by
  constructor
  · intro hz
    have raise : ∀ (z : K) (m d : ℕ) (x : A), x ∈ reesI 𝒜 (n + m * ∑ i ∈ σ, e i) →
        ι (∏ i ∈ σ, a i) ^ m * z = ι x →
        ∃ x' : A, x' ∈ reesI 𝒜 (n + (m + d : ℕ) * ∑ i ∈ σ, e i) ∧
          ι (∏ i ∈ σ, a i) ^ (m + d) * z = ι x' := by
      intro z m d x hx hz
      refine ⟨(∏ i ∈ σ, a i) ^ d * x, ?_, ?_⟩
      · have h1 := reesI_mul_mem 𝒜 (prod_pow_mem_reesI 𝒜 hy σ d) hx
        have e' : (d : ℤ) * ∑ i ∈ σ, e i + (n + m * ∑ i ∈ σ, e i) =
            n + ((m + d : ℕ) : ℤ) * ∑ i ∈ σ, e i := by
          push_cast
          ring
        rwa [e'] at h1
      · rw [map_mul, map_pow, ← hz, pow_add]
        ring
    refine AddSubgroup.closure_induction
      (p := fun z _ => ∃ (m : ℕ) (x : A), x ∈ reesI 𝒜 (n + m * ∑ i ∈ σ, e i) ∧
        ι (∏ i ∈ σ, a i) ^ m * z = ι x) ?_ ?_ ?_ ?_ hz
    · intro z hz
      exact hz
    · exact ⟨0, 0, zero_mem _, by simp⟩
    · rintro z₁ z₂ _ _ ⟨m₁, x₁, hx₁, h₁⟩ ⟨m₂, x₂, hx₂, h₂⟩
      obtain ⟨x₁', hx₁', h₁'⟩ := raise z₁ m₁ m₂ x₁ hx₁ h₁
      obtain ⟨x₂', hx₂', h₂'⟩ := raise z₂ m₂ m₁ x₂ hx₂ h₂
      rw [add_comm m₂ m₁] at hx₂' h₂'
      exact ⟨m₁ + m₂, x₁' + x₂', add_mem hx₁' hx₂', by rw [mul_add, h₁', h₂', map_add]⟩
    · rintro z _ ⟨m, x, hx, h⟩
      exact ⟨m, -x, neg_mem hx, by rw [mul_neg, h, map_neg]⟩
  · rintro ⟨m, x, hx, h⟩
    exact AddSubgroup.subset_closure ⟨m, x, hx, h⟩

end Family

/-! ### The zero localisation -/

theorem locCechObj_eq_zero_of_zero {J : Type} [LinearOrder J] {y : J → weightedReesAdjoin 𝒜 1}
    {a : J → A} {e : J → ℤ} (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) {σ : Finset J}
    {j : J} (hj : j ∈ σ) (ha : a j = 0) (z : LocCechObj y (weightedReesAdjoin 𝒜 1) σ) :
    z = 0 := by
  have hyj : y j = 0 := Subtype.ext (by simp [hy, ha])
  have hp : ∏ i ∈ σ, y i = 0 := Finset.prod_eq_zero hj hyj
  have h1 : IsUnit (algebraMap (weightedReesAdjoin 𝒜 1)
      (Module.End (weightedReesAdjoin 𝒜 1) (LocCechObj y (weightedReesAdjoin 𝒜 1) σ))
      (∏ i ∈ σ, y i)) :=
    IsLocalizedModule.map_units (S := Submonoid.powers (∏ i ∈ σ, y i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, y i)) (weightedReesAdjoin 𝒜 1))
      ⟨∏ i ∈ σ, y i, Submonoid.mem_powers _⟩
  have h0 : algebraMap (weightedReesAdjoin 𝒜 1)
      (Module.End (weightedReesAdjoin 𝒜 1) (LocCechObj y (weightedReesAdjoin 𝒜 1) σ))
      (∏ i ∈ σ, y i) = 0 := (congrArg _ hp).trans (map_zero _)
  have h2 := isUnit_zero_iff.mp ((congrArg IsUnit h0).mp h1)
  have h3 := LinearMap.congr_fun h2 z
  exact h3.symm

/-! ### The embedding in `K[T;T⁻¹]` -/

section Embed

variable {K : Type*} [CommRing K] (ι : A →+* K)

/-- `A′ → K[T;T⁻¹]`, the restriction of the coefficientwise map `A[T;T⁻¹] → K[T;T⁻¹]`. -/
noncomputable def reesToK : weightedReesAdjoin 𝒜 1 →+* K[T;T⁻¹] :=
  (AddMonoidAlgebra.mapRingHom ℤ ι).comp (weightedReesAdjoin 𝒜 1).val.toRingHom

theorem reesToK_of_coe {x : weightedReesAdjoin 𝒜 1} {b : A} {n : ℤ}
    (h : (x : A[T;T⁻¹]) = C b * T n) : reesToK 𝒜 ι x = C (ι b) * T n := by
  change AddMonoidAlgebra.mapRingHom ℤ ι (x : A[T;T⁻¹]) = _
  rw [h, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

theorem reesToK_injective (hι : Function.Injective ι) : Function.Injective (reesToK 𝒜 ι) := by
  intro x x' h
  exact Subtype.ext (AddMonoidAlgebra.map_injective ι.toAddMonoidHom hι h)

variable {J : Type} [LinearOrder J] (y : J → weightedReesAdjoin 𝒜 1)

/-- The map `A′[1/y_σ] → K[T;T⁻¹]` when the image of `y_σ` is a unit. -/
noncomputable def reesPhi (σ : Finset J) (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i))) :
    LocCechObj y (weightedReesAdjoin 𝒜 1) σ →+ K[T;T⁻¹] :=
  (@locPowLift (weightedReesAdjoin 𝒜 1) _ K[T;T⁻¹] _ (reesToK 𝒜 ι).toAlgebra
    (∏ i ∈ σ, y i) hu).toAddMonoidHom

omit [LinearOrder J] in
theorem reesPhi_mk (σ : Finset J) (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i)))
    (m : weightedReesAdjoin 𝒜 1) :
    reesPhi 𝒜 ι y σ hu (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, y i))
      (weightedReesAdjoin 𝒜 1) m) = reesToK 𝒜 ι m :=
  @locPowLift_mk (weightedReesAdjoin 𝒜 1) _ K[T;T⁻¹] _ (reesToK 𝒜 ι).toAlgebra
    (∏ i ∈ σ, y i) hu m

omit [LinearOrder J] in
theorem reesPhi_smul (σ : Finset J) (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i)))
    (q : weightedReesAdjoin 𝒜 1) (z : LocCechObj y (weightedReesAdjoin 𝒜 1) σ) :
    reesPhi 𝒜 ι y σ hu (q • z) = reesToK 𝒜 ι q * reesPhi 𝒜 ι y σ hu z := by
  let := (reesToK 𝒜 ι).toAlgebra
  exact ((locPowLift (S := K[T;T⁻¹]) (∏ i ∈ σ, y i) hu).map_smul q z).trans
    (Algebra.smul_def _ _)

omit [LinearOrder J] in
theorem reesPhi_mul (σ : Finset J) (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i))) (j : ℕ)
    (z : LocCechObj y (weightedReesAdjoin 𝒜 1) σ) (m : weightedReesAdjoin 𝒜 1)
    (h : (∏ i ∈ σ, y i) ^ j • z =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, y i))
        (weightedReesAdjoin 𝒜 1) m) :
    reesToK 𝒜 ι (∏ i ∈ σ, y i) ^ j * reesPhi 𝒜 ι y σ hu z = reesToK 𝒜 ι m := by
  have h1 := congrArg (reesPhi 𝒜 ι y σ hu) h
  rw [reesPhi_smul, reesPhi_mk, map_pow] at h1
  exact h1

omit [LinearOrder J] in
theorem reesPhi_injective (hι : Function.Injective ι) (σ : Finset J)
    (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i))) :
    Function.Injective (reesPhi 𝒜 ι y σ hu) := by
  refine (injective_iff_map_eq_zero (reesPhi 𝒜 ι y σ hu)).mpr fun z hz => ?_
  induction z using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨s, j, rfl⟩ := s
    have h1 := reesPhi_mul 𝒜 ι y σ hu j _ m (locPow_smul_mk (∏ i ∈ σ, y i) j m)
    rw [hz, mul_zero] at h1
    have hm : m = 0 := reesToK_injective 𝒜 ι hι (by rw [← h1, map_zero])
    rw [hm, LocalizedModule.zero_mk]

theorem reesPhi_res {σ τ : Finset J} (h : σ ⊆ τ)
    (huσ : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i))) (huτ : IsUnit (reesToK 𝒜 ι (∏ i ∈ τ, y i)))
    (z : LocCechObj y (weightedReesAdjoin 𝒜 1) σ) :
    reesPhi 𝒜 ι y τ huτ (locCechRes y (weightedReesAdjoin 𝒜 1) σ τ z) =
      reesPhi 𝒜 ι y σ huσ z := by
  obtain ⟨j, m, hz⟩ := locPow_exists (∏ i ∈ σ, y i) z
  have h1 := reesPhi_mul 𝒜 ι y σ huσ j z m hz
  have h2 : reesToK 𝒜 ι (∏ i ∈ σ, y i) ^ j *
      reesPhi 𝒜 ι y τ huτ (locCechRes y (weightedReesAdjoin 𝒜 1) σ τ z) = reesToK 𝒜 ι m := by
    rw [← map_pow, ← reesPhi_smul, ← LinearMap.map_smul, hz, locCechRes_mk y _ h, reesPhi_mk]
  exact (huσ.pow j).mul_left_cancel (h2.trans h1.symm)

variable {y} {a : J → A} {e : J → ℤ}

omit [LinearOrder J] in
theorem reesToK_prod_isUnit (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) {σ : Finset J}
    (hP : IsUnit (ι (∏ i ∈ σ, a i))) : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i)) := by
  rw [reesToK_of_coe 𝒜 ι (coe_prod_rees 𝒜 y a e hy σ)]
  exact (hP.map C).mul (isUnit_T _)

omit [LinearOrder J] in
theorem map_reesPhi_piece (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (n : ℤ)
    (σ : Finset J) (hP : IsUnit (ι (∏ i ∈ σ, a i)))
    (hu : IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i))) :
    (locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ).map (reesPhi 𝒜 ι y σ hu) =
      (reesAmb 𝒜 ι a e n σ).map (ambT n) := by
  have hpow : ∀ m : ℕ, reesToK 𝒜 ι (∏ i ∈ σ, y i) ^ m =
      C (ι (∏ i ∈ σ, a i) ^ m) * T (m * ∑ i ∈ σ, e i) := fun m => by
    rw [← map_pow, reesToK_of_coe 𝒜 ι (coe_prod_pow_rees 𝒜 y a e hy σ m), map_pow]
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨m, x', hx', hz⟩
    change reesPhi 𝒜 ι y σ hu z ∈ (reesAmb 𝒜 ι a e n σ).map (ambT n)
    have h1 := reesPhi_mul 𝒜 ι y σ hu m z x' hz
    have h2 : reesPhi 𝒜 ι y σ hu z = ((hu.pow m).unit⁻¹ : (K[T;T⁻¹])ˣ) * reesToK 𝒜 ι x' := by
      rw [← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [h2]
    have hb : ι (∏ i ∈ σ, a i) ^ m * ((hP.unit⁻¹ : Kˣ) : K) ^ m = 1 := by
      rw [← mul_pow, IsUnit.mul_val_inv, one_pow]
    refine AddSubgroup.closure_induction
      (p := fun x' _ => (((hu.pow m).unit⁻¹ : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) * reesToK 𝒜 ι x' ∈
        (reesAmb 𝒜 ι a e n σ).map (ambT n)) ?_ ?_ ?_ ?_ hx'
    · rintro w ⟨x, hxe⟩
      have hx : x ∈ reesI 𝒜 (n + m * ∑ i ∈ σ, e i) := by
        rw [mem_reesI, ← hxe]
        exact SetLike.coe_mem _
      refine ⟨((hP.unit⁻¹ : Kˣ) : K) ^ m * ι x,
        AddSubgroup.subset_closure ⟨m, x, hx, by rw [← mul_assoc, hb, one_mul]⟩, ?_⟩
      refine (hu.pow m).mul_left_cancel ?_
      rw [← mul_assoc _ _ (reesToK 𝒜 ι w), IsUnit.mul_val_inv, one_mul,
        reesToK_of_coe 𝒜 ι hxe, hpow, ambT_apply]
      rw [show (C (ι (∏ i ∈ σ, a i) ^ m) * T (m * ∑ i ∈ σ, e i) *
            (C (((hP.unit⁻¹ : Kˣ) : K) ^ m * ι x) * T n) : K[T;T⁻¹]) =
          C (ι (∏ i ∈ σ, a i) ^ m * ((hP.unit⁻¹ : Kˣ) : K) ^ m * ι x) *
            (T (m * ∑ i ∈ σ, e i) * T n) from by
        simp only [map_mul]
        ring, hb, one_mul, ← T_add, add_comm]
    · rw [map_zero, mul_zero]
      exact zero_mem _
    · intro _ _ _ _ h3 h4
      rw [map_add, mul_add]
      exact add_mem h3 h4
    · intro _ _ h3
      rw [map_neg, mul_neg]
      exact neg_mem h3
  · rw [AddSubgroup.map_le_iff_le_comap]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨m, x, hx, hz⟩
    change ambT n z ∈ (locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ).map
      (reesPhi 𝒜 ι y σ hu)
    refine ⟨LocalizedModule.mk (⟨C x * T (n + m * ∑ i ∈ σ, e i), hx⟩ : weightedReesAdjoin 𝒜 1)
      (⟨(∏ i ∈ σ, y i) ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers (∏ i ∈ σ, y i)),
      AddSubgroup.subset_closure ⟨m, _, AddSubgroup.subset_closure ⟨x, rfl⟩,
        locPow_smul_mk (∏ i ∈ σ, y i) m _⟩, ?_⟩
    have h1 := reesPhi_mul 𝒜 ι y σ hu m _ _ (locPow_smul_mk (∏ i ∈ σ, y i) m
      (⟨C x * T (n + m * ∑ i ∈ σ, e i), hx⟩ : weightedReesAdjoin 𝒜 1))
    refine (hu.pow m).mul_left_cancel (h1.trans ?_)
    rw [reesToK_of_coe 𝒜 ι (x := ⟨C x * T (n + m * ∑ i ∈ σ, e i), hx⟩) rfl, hpow, ambT_apply,
      ← hz, map_mul, T_add]
    ring

/-- The embeddings of the localisations `A′[1/y_σ]`, `σ ⊆ U`, in `K[T;T⁻¹]`. -/
theorem exists_rees_embedding (hι : Function.Injective ι)
    (hy : ∀ j, (y j : A[T;T⁻¹]) = C (a j) * T (e j)) (U : Finset J)
    (hU : ∀ j ∈ U, IsUnit (ι (a j))) :
    ∃ φ : ∀ σ : Finset J, LocCechObj y (weightedReesAdjoin 𝒜 1) σ →+ K[T;T⁻¹],
      (∀ σ, σ ⊆ U → Function.Injective (φ σ)) ∧
      (∀ σ τ : Finset J, σ ⊆ τ → τ ⊆ U → ∀ z,
        φ τ (locCechRes y (weightedReesAdjoin 𝒜 1) σ τ z) = φ σ z) ∧
      (∀ (n : ℤ) (σ : Finset J), σ ⊆ U →
        (locCechPiece y (weightedReesAdjoin 𝒜 1) (reesTPiece 𝒜 1) e n σ).map (φ σ) =
          (reesAmb 𝒜 ι a e n σ).map (ambT n)) := by
  classical
  have hP : ∀ σ : Finset J, σ ⊆ U → IsUnit (ι (∏ i ∈ σ, a i)) := fun σ h => by
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun j hj => hU j (h hj)
  have hu : ∀ σ : Finset J, σ ⊆ U → IsUnit (reesToK 𝒜 ι (∏ i ∈ σ, y i)) := fun σ h =>
    reesToK_prod_isUnit 𝒜 ι hy (hP σ h)
  refine ⟨fun σ => if h : σ ⊆ U then reesPhi 𝒜 ι y σ (hu σ h) else 0, ?_, ?_, ?_⟩
  · intro σ h
    simp only [h, ↓reduceDIte]
    exact reesPhi_injective 𝒜 ι y hι σ (hu σ h)
  · intro σ τ hστ hτ z
    have hσ := hστ.trans hτ
    simp only [hσ, hτ, ↓reduceDIte]
    exact reesPhi_res 𝒜 ι y hστ (hu σ (hστ.trans hτ)) (hu τ hτ) z
  · intro n σ h
    simp only [h, ↓reduceDIte]
    exact map_reesPhi_piece 𝒜 ι hy n σ (hP σ h) (hu σ h)

end Embed

end QHKernels.CechRees

end
