module

/-
Foundations/CechRees/Monomial.lean — the monomial model of lemma K: the augmented Čech complex of a
polynomial ring `B[X_k : k ∈ κ]` on finitely many variables, in all positions, with integer
weights (docs/notes-ja/rationality-route-c-2026-12-10.md, T4 and (K-局所)).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Method.  The localisations `P[1/X_σ]` are embedded into the Laurent polynomial ring
`Lau B κ = B[ℤ^(κ)]` (`phi`), the degree-`n` pieces become the subgroups of Laurent polynomials
with exponents `≥ 0` outside `ι σ` and of degree `n` (`map_phi_piece`), and the complex of
these subgroups is contracted by the cone homotopy of Ambient.lean with
`π j` = "keep the monomials whose first non-negative exponent among the `ι j` is at `j`".
-/
public import QHKernels.Foundations.CechRees.Ambient
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QHKernels.CechRees

open QHKernels.Spec

universe u

variable {B : Type u} [CommRing B] {κ : Type}

/-- Laurent polynomials in the variables `κ` over `B`. -/
abbrev Lau (B : Type u) [CommRing B] (κ : Type) : Type u := AddMonoidAlgebra B (κ →₀ ℤ)

/-- Laurent polynomials all of whose exponent vectors satisfy `Q`. -/
def lsupp (B : Type u) [CommRing B] {κ : Type} (Q : (κ →₀ ℤ) → Prop) : AddSubgroup (Lau B κ) where
  carrier := {u | ∀ a, u.coeff a ≠ 0 → Q a}
  zero_mem' := fun a h => absurd rfl h
  add_mem' := fun {u v} hu hv a h => by
    by_contra hQ
    have h1 : u.coeff a = 0 := by_contra fun h1 => hQ (hu a h1)
    have h2 : v.coeff a = 0 := by_contra fun h2 => hQ (hv a h2)
    exact h (by simp [h1, h2])
  neg_mem' := fun {u} hu a h => hu a (by simpa using h)

theorem mem_lsupp {Q : (κ →₀ ℤ) → Prop} {u : Lau B κ} :
    u ∈ lsupp B Q ↔ ∀ a, u.coeff a ≠ 0 → Q a := Iff.rfl

theorem single_mem_lsupp {Q : (κ →₀ ℤ) → Prop} {a : κ →₀ ℤ} (c : B) (ha : Q a) :
    AddMonoidAlgebra.single a c ∈ lsupp B Q := by
  classical
  intro b hb
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hb
  by_cases hab : a = b
  · exact hab ▸ ha
  · simp [hab] at hb

theorem mul_mem_lsupp {Q₁ Q₂ Q₃ : (κ →₀ ℤ) → Prop} (h : ∀ a b, Q₁ a → Q₂ b → Q₃ (a + b))
    {u v : Lau B κ} (hu : u ∈ lsupp B Q₁) (hv : v ∈ lsupp B Q₂) : u * v ∈ lsupp B Q₃ := by
  classical
  intro m hm
  have := AddMonoidAlgebra.support_coeff_mul_subset u v (Finsupp.mem_support_iff.mpr hm)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp this
  exact h a b (hu a (Finsupp.mem_support_iff.mp ha)) (hv b (Finsupp.mem_support_iff.mp hb))

open Classical in
/-- The part of a Laurent polynomial with exponents satisfying `Q`. -/
noncomputable def lfilt (Q : (κ →₀ ℤ) → Prop) : Lau B κ →+ Lau B κ where
  toFun u := .ofCoeff (u.coeff.filter Q)
  map_zero' := by simp [Finsupp.filter_zero]
  map_add' u v := by simp [Finsupp.filter_add]

open Classical in
theorem lfilt_coeff (Q : (κ →₀ ℤ) → Prop) (u : Lau B κ) (a : κ →₀ ℤ) :
    (lfilt Q u).coeff a = if Q a then u.coeff a else 0 := by
  simp [lfilt, Finsupp.filter_apply]

/-! ### Polynomials inside Laurent polynomials -/

/-- Exponent vectors of polynomials as exponent vectors of Laurent polynomials. -/
noncomputable def castZ : (κ →₀ ℕ) →+ (κ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp] theorem castZ_apply (b : κ →₀ ℕ) (i : κ) : castZ b i = (b i : ℤ) := rfl

theorem castZ_injective : Function.Injective (castZ : (κ →₀ ℕ) → (κ →₀ ℤ)) := by
  intro a b h
  ext i
  have := DFunLike.congr_fun h i
  simpa using this

/-- The inclusion of the polynomial ring into the Laurent polynomial ring. -/
noncomputable def toL : MvPolynomial κ B →ₐ[B] Lau B κ :=
  AddMonoidAlgebra.mapDomainAlgHom B B (castZ : (κ →₀ ℕ) →+ (κ →₀ ℤ))

theorem toL_monomial (b : κ →₀ ℕ) (c : B) :
    toL (MvPolynomial.monomial b c) = AddMonoidAlgebra.single (castZ b) c := by
  rw [toL, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]

theorem toL_coeff_castZ (p : MvPolynomial κ B) (b : κ →₀ ℕ) :
    (toL p).coeff (castZ b) = p.coeff b := by
  rw [toL, AddMonoidAlgebra.mapDomainAlgHom_apply]
  exact Finsupp.mapDomain_apply_of_injective castZ_injective _ _

theorem toL_injective : Function.Injective (toL : MvPolynomial κ B → Lau B κ) := by
  intro p q h
  apply MvPolynomial.ext
  intro a
  rw [← toL_coeff_castZ, ← toL_coeff_castZ, h]

theorem toL_mem_lsupp {Q : (κ →₀ ℤ) → Prop} (g : MvPolynomial κ B)
    (h : ∀ b, g.coeff b ≠ 0 → Q (castZ b)) : toL g ∈ lsupp B Q := by
  rw [← g.support_sum_monomial_coeff, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [toL_monomial]
  exact single_mem_lsupp _ (h b (MvPolynomial.mem_support_iff.mp hb))

theorem toL_X (i : κ) :
    toL (MvPolynomial.X i : MvPolynomial κ B) = AddMonoidAlgebra.single (Finsupp.single i 1) 1 := by
  rw [MvPolynomial.X, toL_monomial]
  congr 1
  ext j
  classical
  rw [castZ_apply]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp

theorem lau_prod_single_one {ι : Type*} (s : Finset ι) (g : ι → κ →₀ ℤ) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : B) : Lau B κ) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

theorem lau_single_neg_mul_single (a : κ →₀ ℤ) :
    (AddMonoidAlgebra.single (-a) (1 : B) : Lau B κ) * AddMonoidAlgebra.single a 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]

/-! ### Degrees -/

/-- The weighted degree `Σ_k a k · wt k` of an exponent vector, as an additive map. -/
noncomputable def ldeg (wt : κ → ℤ) : (κ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun k => AddMonoidHom.mulRight (wt k)

theorem ldeg_apply (wt : κ → ℤ) (a : κ →₀ ℤ) : ldeg wt a = a.sum fun k m => m * wt k := rfl

theorem ldeg_single (wt : κ → ℤ) (k : κ) (m : ℤ) : ldeg wt (Finsupp.single k m) = m * wt k := by
  simp [ldeg]

theorem ldeg_castZ (wt : κ → ℤ) (b : κ →₀ ℕ) : ldeg wt (castZ b) = Finsupp.weight wt b := by
  have h : castZ b = Finsupp.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) b := rfl
  rw [ldeg_apply, Finsupp.weight_apply, h, Finsupp.sum_mapRange_index (fun k => by simp)]
  simp [Finsupp.sum]

/-! ### The embedding of the localisations into the Laurent polynomials -/

section Expo

variable {J : Type} (ι : J → κ)

/-- The exponent vector of `∏_{i ∈ σ} X_{ι i}`. -/
noncomputable def expo (σ : Finset J) : κ →₀ ℤ := ∑ i ∈ σ, Finsupp.single (ι i) 1

open Classical in
theorem expo_apply (σ : Finset J) (k : κ) :
    expo ι σ k = ∑ i ∈ σ, if ι i = k then (1 : ℤ) else 0 := by
  simp [expo, Finsupp.single_apply]

theorem expo_nonneg (σ : Finset J) (k : κ) : 0 ≤ expo ι σ k := by
  classical
  rw [expo_apply]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp

theorem expo_eq_zero {σ : Finset J} {k : κ} (hk : ∀ i ∈ σ, ι i ≠ k) : expo ι σ k = 0 := by
  classical
  rw [expo_apply]
  exact Finset.sum_eq_zero fun i hi => by simp [hk i hi]

theorem one_le_expo {σ : Finset J} {i : J} (hi : i ∈ σ) : 1 ≤ expo ι σ (ι i) := by
  classical
  rw [expo_apply]
  calc (1 : ℤ) = if ι i = ι i then 1 else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i' => if ι i' = ι i then (1 : ℤ) else 0)
        (fun i' _ => by split_ifs <;> simp) hi

theorem ldeg_expo (wt : κ → ℤ) (σ : Finset J) : ldeg wt (expo ι σ) = ∑ i ∈ σ, wt (ι i) := by
  rw [expo, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ldeg_single, one_mul]

/-- The family of variables `X_{ι j}`. -/
noncomputable abbrev xs (B : Type u) [CommRing B] (ι : J → κ) : J → MvPolynomial κ B :=
  fun j => MvPolynomial.X (ι j)

theorem toL_prod_pow (σ : Finset J) (m : ℕ) :
    toL ((∏ i ∈ σ, xs B ι i) ^ m) = AddMonoidAlgebra.single (m • expo ι σ) 1 := by
  rw [map_pow, map_prod]
  simp only [toL_X]
  rw [lau_prod_single_one, AddMonoidAlgebra.single_pow, one_pow, expo]

/-- The Laurent polynomial ring as an algebra over the polynomial ring (used locally). -/
@[reducible] noncomputable def lauAlgebra (B : Type u) [CommRing B] (κ : Type) :
    Algebra (MvPolynomial κ B) (Lau B κ) :=
  (toL : MvPolynomial κ B →ₐ[B] Lau B κ).toRingHom.toAlgebra

attribute [local instance] lauAlgebra

theorem lau_algebraMap (p : MvPolynomial κ B) :
    algebraMap (MvPolynomial κ B) (Lau B κ) p = toL p := rfl

theorem lau_smul_def (p : MvPolynomial κ B) (z : Lau B κ) : p • z = toL p * z := by
  rw [Algebra.smul_def, lau_algebraMap]

theorem phi_units (σ : Finset J) (s : Submonoid.powers (∏ i ∈ σ, xs B ι i)) :
    IsUnit (algebraMap (MvPolynomial κ B) (Module.End (MvPolynomial κ B) (Lau B κ)) s) := by
  obtain ⟨s, m, rfl⟩ := s
  have h : IsUnit (algebraMap (MvPolynomial κ B) (Lau B κ) ((∏ i ∈ σ, xs B ι i) ^ m)) := by
    rw [lau_algebraMap, toL_prod_pow]
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact lau_single_neg_mul_single _)
  have := h.map (Algebra.lmul (MvPolynomial κ B) (Lau B κ))
  rwa [AlgHom.commutes] at this

/-- The embedding `P[1/X_σ] → Lau B κ`. -/
noncomputable def phi (σ : Finset J) :
    LocCechObj (xs B ι) (MvPolynomial κ B) σ →ₗ[MvPolynomial κ B] Lau B κ :=
  LocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, xs B ι i))
    (Algebra.linearMap (MvPolynomial κ B) (Lau B κ)) (phi_units ι σ)

theorem phi_mk (σ : Finset J) (m : MvPolynomial κ B) :
    phi ι σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, xs B ι i))
      (MvPolynomial κ B) m) = toL m :=
  LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers (∏ i ∈ σ, xs B ι i))
    (Algebra.linearMap (MvPolynomial κ B) (Lau B κ)) (phi_units ι σ)) m

theorem phi_mul (σ : Finset J) (k : ℕ) (z : LocCechObj (xs B ι) (MvPolynomial κ B) σ)
    (m : MvPolynomial κ B)
    (h : (∏ i ∈ σ, xs B ι i) ^ k • z =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, xs B ι i)) (MvPolynomial κ B) m) :
    AddMonoidAlgebra.single (k • expo ι σ) 1 * phi ι σ z = toL m := by
  have h1 := congrArg (phi ι σ) h
  rw [map_smul, phi_mk, lau_smul_def, toL_prod_pow] at h1
  exact h1

theorem phi_eq_of_smul (σ : Finset J) (k : ℕ) (z : LocCechObj (xs B ι) (MvPolynomial κ B) σ)
    (m : MvPolynomial κ B)
    (h : (∏ i ∈ σ, xs B ι i) ^ k • z =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, xs B ι i)) (MvPolynomial κ B) m) :
    phi ι σ z = AddMonoidAlgebra.single (-(k • expo ι σ)) 1 * toL m := by
  rw [← phi_mul ι σ k z m h, ← mul_assoc, lau_single_neg_mul_single, one_mul]

theorem pow_smul_mk (σ : Finset J) (k : ℕ) (m : MvPolynomial κ B) :
    (∏ i ∈ σ, xs B ι i) ^ k • (LocalizedModule.mk m
        (⟨(∏ i ∈ σ, xs B ι i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (∏ i ∈ σ, xs B ι i)) :
        LocCechObj (xs B ι) (MvPolynomial κ B) σ) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, xs B ι i)) (MvPolynomial κ B) m := by
  rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
  exact LocalizedModule.mk_cancel
    (⟨(∏ i ∈ σ, xs B ι i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (∏ i ∈ σ, xs B ι i)) m

theorem phi_injective (σ : Finset J) :
    Function.Injective (phi (B := B) ι σ) := by
  refine (injective_iff_map_eq_zero (phi ι σ)).mpr fun z hz => ?_
  induction z using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨s, k, rfl⟩ := s
    have h1 := phi_mul ι σ k _ m (pow_smul_mk ι σ k m)
    rw [hz, mul_zero] at h1
    have hm : m = 0 := toL_injective (by rw [← h1, map_zero])
    rw [hm, LocalizedModule.zero_mk]

end Expo

section Model

variable {J : Type} [LinearOrder J] (ι : J → κ)

attribute [local instance] lauAlgebra

theorem phi_res {σ τ : Finset J} (h : σ ⊆ τ) (z : LocCechObj (xs B ι) (MvPolynomial κ B) σ) :
    phi ι τ (locCechRes (xs B ι) (MvPolynomial κ B) σ τ z) = phi ι σ z := by
  have key : (phi ι τ).comp (locCechRes (xs B ι) (MvPolynomial κ B) σ τ) = phi ι σ := by
    refine IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, xs B ι i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, xs B ι i)) (MvPolynomial κ B))
      (phi_units ι σ) ?_
    rw [LinearMap.comp_assoc, locCechRes_comp_mk _ _ h]
    exact LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, phi_mk, phi_mk]
  exact LinearMap.congr_fun key z

/-! ### The pieces -/

/-- Exponents of the degree-`n` part of `P[1/X_σ]`: non-negative outside `ι σ`, degree `n`. -/
def QQ (wt : κ → ℤ) (n : ℤ) (σ : Finset J) (a : κ →₀ ℤ) : Prop :=
  (∀ k, (∀ i ∈ σ, ι i ≠ k) → 0 ≤ a k) ∧ ldeg wt a = n

/-- The degree-`n` part of `P[1/X_σ]` for the grading of `P` by the weights `wt`. -/
noncomputable abbrev wpiece (B : Type u) [CommRing B] (wt : κ → ℤ) (ι : J → κ) (n : ℤ) (σ : Finset J) :
    AddSubgroup (LocCechObj (xs B ι) (MvPolynomial κ B) σ) :=
  locCechPiece (xs B ι) (MvPolynomial κ B)
    (fun m => (MvPolynomial.weightedHomogeneousSubmodule B wt m).toAddSubgroup)
    (fun j => wt (ι j)) n σ

omit [LinearOrder J] in
theorem single_mem_map_phi (wt : κ → ℤ) (n : ℤ) (σ : Finset J) {a : κ →₀ ℤ}
    (hQ : QQ ι wt n σ a) (r : B) :
    (AddMonoidAlgebra.single a r : Lau B κ) ∈
      (wpiece B wt ι n σ).map (phi ι σ).toAddMonoidHom := by
  classical
  set N : ℕ := ∑ k ∈ a.support, (a k).natAbs with hN
  have habs : ∀ k, -(N : ℤ) ≤ a k := by
    intro k
    by_cases hk : k ∈ a.support
    · have h2 : (a k).natAbs ≤ N :=
        Finset.single_le_sum (f := fun k => (a k).natAbs) (fun _ _ => Nat.zero_le _) hk
      omega
    · rw [Finsupp.notMem_support_iff.mp hk]
      omega
  have hnn : ∀ k, 0 ≤ (a + N • expo ι σ) k := by
    intro k
    have hval : (a + N • expo ι σ) k = a k + N * expo ι σ k := by simp
    rw [hval]
    by_cases hk : ∀ i ∈ σ, ι i ≠ k
    · have h1 := hQ.1 k hk
      have h2 : 0 ≤ (N : ℤ) * expo ι σ k := mul_nonneg (by positivity) (expo_nonneg ι σ k)
      omega
    · obtain ⟨i, hi, rfl⟩ : ∃ i ∈ σ, ι i = k := by
        by_contra h
        exact hk fun i hi e => h ⟨i, hi, e⟩
      have h4 := one_le_expo ι hi
      have h5 : (N : ℤ) ≤ N * expo ι σ (ι i) := le_mul_of_one_le_right (by positivity) h4
      have := habs (ι i)
      omega
  set b : κ →₀ ℕ := (a + N • expo ι σ).mapRange Int.toNat rfl with hb
  have hcast : castZ b = a + N • expo ι σ := by
    ext k
    have h0 := hnn k
    rw [castZ_apply, hb, Finsupp.mapRange_apply, Int.toNat_of_nonneg h0]
  have hm : MvPolynomial.monomial b r ∈
      (MvPolynomial.weightedHomogeneousSubmodule B wt (n + N * ∑ i ∈ σ, wt (ι i))).toAddSubgroup :=
    MvPolynomial.isWeightedHomogeneous_monomial wt b r (by
      rw [← ldeg_castZ, hcast, map_add, map_nsmul, ldeg_expo, hQ.2, nsmul_eq_mul])
  refine ⟨LocalizedModule.mk (MvPolynomial.monomial b r)
    (⟨(∏ i ∈ σ, xs B ι i) ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers (∏ i ∈ σ, xs B ι i)),
    AddSubgroup.subset_closure ⟨N, _, hm, pow_smul_mk ι σ N _⟩, ?_⟩
  rw [LinearMap.toAddMonoidHom_coe, phi_eq_of_smul ι σ N _ _ (pow_smul_mk ι σ N _), toL_monomial, hcast,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  abel

omit [LinearOrder J] in
theorem map_phi_piece (wt : κ → ℤ) (n : ℤ) (σ : Finset J) :
    (wpiece B wt ι n σ).map (phi ι σ).toAddMonoidHom = lsupp B (QQ ι wt n σ) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨k, m, hm, hz⟩
    change phi ι σ z ∈ lsupp B _
    rw [phi_eq_of_smul ι σ k z m hz]
    refine mul_mem_lsupp (Q₁ := fun a => a = -(k • expo ι σ))
      (Q₂ := fun b => (∀ k', 0 ≤ b k') ∧ ldeg wt b = n + k * ∑ i ∈ σ, wt (ι i)) ?_
      (single_mem_lsupp 1 rfl)
      (toL_mem_lsupp m fun b hb => ⟨fun k' => by simp, by rw [ldeg_castZ]; exact hm hb⟩)
    rintro _ b rfl ⟨hb1, hb2⟩
    refine ⟨fun k' hk' => ?_, ?_⟩
    · have hval : (-(k • expo ι σ) + b) k' = -(k * expo ι σ k') + b k' := by simp
      rw [hval, expo_eq_zero ι hk']
      have := hb1 k'
      omega
    · rw [map_add, map_neg, map_nsmul, ldeg_expo, hb2, nsmul_eq_mul]
      ring
  · intro z hz
    rw [← AddMonoidAlgebra.sum_coeff_single z, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun a ha => ?_
    exact single_mem_map_phi ι wt n σ (hz a (Finsupp.mem_support_iff.mp ha)) _

/-! ### The pivot and the homotopy -/

/-- `j` is the first index with a non-negative exponent at `ι j`. -/
def IsPiv (a : κ →₀ ℤ) (j : J) : Prop := 0 ≤ a (ι j) ∧ ∀ l, l < j → a (ι l) < 0

theorem IsPiv.unique {a : κ →₀ ℤ} {i j : J} (hi : IsPiv ι a i) (hj : IsPiv ι a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (not_le.mpr (hj.2 i h))
  · exact h
  · exact absurd hj.1 (not_le.mpr (hi.2 j h))

theorem exists_isPiv [Fintype J] {a : κ →₀ ℤ} (h : ∃ j, 0 ≤ a (ι j)) : ∃ j, IsPiv ι a j := by
  classical
  obtain ⟨j0, hj0⟩ := h
  have hS : (Finset.univ.filter fun j => 0 ≤ a (ι j)).Nonempty :=
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  refine ⟨Finset.min' _ hS, (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2, fun l hl => ?_⟩
  by_contra hneg
  have hmem : l ∈ Finset.univ.filter fun j => 0 ≤ a (ι j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hneg⟩
  exact absurd (Finset.min'_le _ l hmem) (not_le.mpr hl)

/-- The Čech complex of the polynomial ring on the variables `X_{ι j}` is exact in degree `n` at
the position `p` as soon as every exponent vector of degree `n` that occurs in `P[1/X_σ]`,
`#σ = p`, has a non-negative entry at some `ι j`. -/
theorem polyCech_exactAt [Fintype J] (wt : κ → ℤ) (n : ℤ) (p : ℕ)
    (hno : ∀ σ : Finset J, σ.card = p → ∀ a, QQ ι wt n σ a → ∃ j, 0 ≤ a (ι j)) :
    LocCechExactAt (xs B ι) (MvPolynomial κ B) (wpiece B wt ι n) p := by
  classical
  refine locCechExactAt_of_embedding (xs B ι) (MvPolynomial κ B)
    (fun σ => (phi ι σ).toAddMonoidHom) (fun σ => phi_injective ι σ)
    (fun σ τ h z => phi_res ι h z) _ p ?_
  have hA : (fun σ => (wpiece B wt ι n σ).map (phi ι σ).toAddMonoidHom) =
      fun σ => lsupp B (QQ ι wt n σ) := funext fun σ => map_phi_piece ι wt n σ
  rw [hA]
  refine ambExactAt_of_homotopy (fun j => lfilt fun a => IsPiv ι a j) ?_ ?_
  · intro σ j _ z hz a ha
    rw [lfilt_coeff] at ha
    by_cases hp : IsPiv ι a j
    · rw [ite_eq_left hp] at ha
      obtain ⟨h1, h2⟩ := hz a ha
      refine ⟨fun k hk => ?_, h2⟩
      by_cases hkj : ι j = k
      · exact hkj ▸ hp.1
      · refine h1 k fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hkj
        · exact hk i hi
    · rw [ite_eq_right hp] at ha
      exact absurd rfl ha
  · intro σ hσ z hz
    ext a
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [lfilt_coeff]
    by_cases hza : z.coeff a = 0
    · simp [hza]
    · obtain ⟨j, hj⟩ := exists_isPiv ι (hno σ hσ a (hz a hza))
      rw [Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun hpl => hl (hpl.unique ι hj))
        (fun h => absurd (Finset.mem_univ j) h), ite_eq_left hj]

end Model

/-! ### Targets -/

theorem polyCechExactBelowTop : PolyCechExactBelowTop.{u} := by
  intro B _ κ wt J _ _ ι hι n p hp
  refine polyCech_exactAt ι wt n p fun σ hσ a ha => ?_
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have huniv : σ = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j => ?_
    by_contra hj
    have h0 := ha.1 (ι j) (fun i hi e => hj (hι e ▸ hi))
    exact absurd h0 (not_le.mpr (hneg j))
  exact hp (by rw [← hσ, huniv, Finset.card_univ])

theorem polyCechExactTop : PolyCechExactTop.{u} := by
  intro B _ κ wt J _ _ ι _ n hn
  refine polyCech_exactAt ι wt n _ fun σ _ a ha => ?_
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  exact hn a (fun j => by have := hneg j; omega) (fun k hk => ha.1 k fun i _ e => hk ⟨i, e⟩) ha.2

theorem kMonoExact : KMonoExact.{u} := by
  intro B _ κ wt J _ _ ι hι hpos hnp n hn p
  classical
  refine polyCech_exactAt ι wt n p fun σ _ a ha => ?_
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hoff : ∀ k, k ∉ Set.range ι → 0 ≤ a k := fun k hk => ha.1 k fun i _ e => hk ⟨i, e⟩
  have hle : ldeg wt a ≤ -∑ j, wt (ι j) := by
    rw [ldeg_apply, Finsupp.sum]
    have hsub : Finset.univ.image ι ⊆ a.support := by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
      exact Finsupp.mem_support_iff.mpr (ne_of_lt (hneg j))
    rw [← Finset.sum_sdiff hsub, Finset.sum_image (fun i _ j _ e => hι e)]
    have h1 : ∑ k ∈ a.support \ Finset.univ.image ι, a k * wt k ≤ 0 :=
      Finset.sum_nonpos fun k hk => by
        have hk' : k ∉ Set.range ι := fun ⟨j, e⟩ =>
          (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (hoff k hk') (hnp k hk')
    have h2 : ∑ j, a (ι j) * wt (ι j) ≤ ∑ j, -wt (ι j) := Finset.sum_le_sum fun j _ => by
      have h3 := hneg j
      have h4 := hpos j
      nlinarith
    rw [Finset.sum_neg_distrib] at h2
    linarith
  rw [ha.2] at hle
  linarith

theorem kMonoDegreeZero : KMonoDegreeZero.{u} := by
  intro B _ κ wt J _ _ _ ι hι hpos hnp p
  have hsum : 0 < ∑ j, wt (ι j) := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  exact kMonoExact B κ wt J ι hι hpos hnp 0 (by linarith) p

theorem polyCechTopNotExact : PolyCechTopNotExact.{u} := by
  intro B _ _ κ wt J _ _ ι hι hex
  classical
  let z₀ : LocCechObj (xs B ι) (MvPolynomial κ B) Finset.univ :=
    LocalizedModule.mk 1
      (⟨(∏ i ∈ Finset.univ, xs B ι i) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (∏ i ∈ Finset.univ, xs B ι i))
  have hz₀ : z₀ ∈ wpiece B wt ι (-(∑ j, wt (ι j))) Finset.univ :=
    AddSubgroup.subset_closure ⟨1, 1, by
      have h0 : -(∑ j, wt (ι j)) + ((1 : ℕ) : ℤ) * ∑ i ∈ Finset.univ, wt (ι i) = 0 := by
        push_cast; ring
      rw [h0]
      exact MvPolynomial.isWeightedHomogeneous_one B wt, pow_smul_mk ι Finset.univ 1 1⟩
  have hphi : phi ι Finset.univ z₀ = AddMonoidAlgebra.single (-(1 • expo ι Finset.univ)) 1 := by
    rw [phi_eq_of_smul ι _ 1 z₀ 1 (pow_smul_mk ι _ 1 1), map_one, mul_one]
  have hc1 : ∀ σ, (Pi.single Finset.univ z₀ : LocCechCochain (xs B ι) (MvPolynomial κ B)) σ ∈
      wpiece B wt ι (-(∑ j, wt (ι j))) σ := by
    intro σ
    by_cases h : σ = Finset.univ
    · subst h
      rw [Pi.single_eq_same]
      exact hz₀
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  have hc2 : ∀ σ : Finset J, σ.card ≠ Fintype.card J →
      (Pi.single Finset.univ z₀ : LocCechCochain (xs B ι) (MvPolynomial κ B)) σ = 0 := by
    intro σ hσ
    exact Pi.single_eq_of_ne (fun h => hσ (by rw [h, Finset.card_univ])) _
  have hc3 : locCechD (xs B ι) (MvPolynomial κ B) (Pi.single Finset.univ z₀) = 0 := by
    funext τ
    rw [locCechD_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : τ.erase i ≠ Finset.univ := fun h =>
      Finset.notMem_erase i τ (by rw [h]; exact Finset.mem_univ i)
    rw [Pi.single_eq_of_ne hne, map_zero]
    exact zsmul_zero _
  obtain ⟨b, hbG, -, hdb⟩ := hex (Pi.single Finset.univ z₀) hc1 hc2 hc3
  have h1 := congrArg (phi ι Finset.univ) (congrFun hdb Finset.univ)
  rw [Pi.single_eq_same, hphi] at h1
  have h2 : phi ι Finset.univ (locCechD (xs B ι) (MvPolynomial κ B) b Finset.univ) ∈
      lsupp B (fun a => ∃ i, 0 ≤ a (ι i)) := by
    have h3 := map_locCechD (xs B ι) (MvPolynomial κ B) (fun σ => (phi ι σ).toAddMonoidHom)
      (fun σ τ h z => phi_res ι h z) b Finset.univ
    rw [LinearMap.toAddMonoidHom_coe] at h3
    rw [h3]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    have h4 : (phi ι (Finset.univ.erase i)).toAddMonoidHom (b (Finset.univ.erase i)) ∈
        lsupp B (QQ ι wt (-(∑ j, wt (ι j))) (Finset.univ.erase i)) := by
      rw [← map_phi_piece]
      exact AddSubgroup.mem_map_of_mem _ (hbG _)
    intro a ha
    exact ⟨i, (h4 a ha).1 (ι i) fun i' hi' e => (Finset.mem_erase.mp hi').1 (hι e)⟩
  rw [h1] at h2
  obtain ⟨i, hi⟩ := h2 (-(1 • expo ι Finset.univ)) (by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero)
  have h5 := one_le_expo ι (Finset.mem_univ i)
  have h6 : (-(1 • expo ι Finset.univ)) (ι i) = -(expo ι Finset.univ (ι i)) := by simp
  rw [h6] at hi
  omega

end QHKernels.CechRees

end
