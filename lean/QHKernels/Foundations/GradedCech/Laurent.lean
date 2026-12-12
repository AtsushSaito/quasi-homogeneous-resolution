module

/-
Foundations/GradedCech/Laurent.lean — package G3 of PLAN-rationality.md, the model: Laurent polynomials
`k[ℤ^N]`, in which every localisation `k[x][1/∏ x (s i)]` is spanned by monomials.

STATUS: drafted by an AI assistant; compiles locally (draft).

* `suppSub k Q`: Laurent polynomials with exponent vectors satisfying `Q`; `mul_mem_suppSub`.
* `filt Q`: the part with exponents satisfying `Q`.
* `toL`: polynomials into Laurent polynomials; `exists_clear`: clearing denominators.
* `monPiece k w n p s`: the degree-`n` part of `k[x][1/∏ x (s i)]`.
* `evalL`: evaluation at non-zero elements of a field.
-/
public import QHKernels.Foundations.GradedCech.Abstract
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

variable {k : Type*} [Field k] {N : ℕ}

/-- Laurent polynomials in `N` variables: the group algebra of `ℤ^N`. -/
abbrev Laurent (k : Type*) [Field k] (N : ℕ) : Type _ := AddMonoidAlgebra k (Fin N →₀ ℤ)

/-- The weighted degree of an exponent vector. -/
def wdeg (w : Fin N → ℕ) (a : Fin N →₀ ℤ) : ℤ := ∑ i, (w i : ℤ) * a i

theorem wdeg_add (w : Fin N → ℕ) (a b : Fin N →₀ ℤ) : wdeg w (a + b) = wdeg w a + wdeg w b := by
  simp [wdeg, mul_add, Finset.sum_add_distrib]

theorem wdeg_neg (w : Fin N → ℕ) (a : Fin N →₀ ℤ) : wdeg w (-a) = -wdeg w a := by
  simp [wdeg]

theorem wdeg_nsmul (w : Fin N → ℕ) (m : ℕ) (a : Fin N →₀ ℤ) :
    wdeg w (m • a) = m * wdeg w a := by
  simp [wdeg, Finset.mul_sum, mul_left_comm]

/-- Laurent polynomials all of whose exponent vectors satisfy `Q`. -/
def suppSub (k : Type*) [Field k] {N : ℕ} (Q : (Fin N →₀ ℤ) → Prop) :
    AddSubgroup (Laurent k N) where
  carrier := {u | ∀ a, u.coeff a ≠ 0 → Q a}
  zero_mem' := fun a h => absurd rfl h
  add_mem' := fun {u v} hu hv a h => by
    by_contra hQ
    have h1 : u.coeff a = 0 := by_contra fun h1 => hQ (hu a h1)
    have h2 : v.coeff a = 0 := by_contra fun h2 => hQ (hv a h2)
    exact h (by simp [h1, h2])
  neg_mem' := fun {u} hu a h => hu a (by simpa using h)

theorem mem_suppSub {Q : (Fin N →₀ ℤ) → Prop} {u : Laurent k N} :
    u ∈ suppSub k Q ↔ ∀ a, u.coeff a ≠ 0 → Q a := Iff.rfl

theorem suppSub_mono {Q Q' : (Fin N →₀ ℤ) → Prop} (h : ∀ a, Q a → Q' a) :
    suppSub k Q ≤ suppSub k Q' := fun _ hu a ha => h a (hu a ha)

theorem single_mem_suppSub {Q : (Fin N →₀ ℤ) → Prop} {a : Fin N →₀ ℤ} (c : k) (ha : Q a) :
    AddMonoidAlgebra.single a c ∈ suppSub k Q := by
  classical
  intro b hb
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hb
  by_cases hab : a = b
  · exact hab ▸ ha
  · simp [hab] at hb

theorem mul_mem_suppSub {Q₁ Q₂ Q₃ : (Fin N →₀ ℤ) → Prop} (h : ∀ a b, Q₁ a → Q₂ b → Q₃ (a + b))
    {u v : Laurent k N} (hu : u ∈ suppSub k Q₁) (hv : v ∈ suppSub k Q₂) :
    u * v ∈ suppSub k Q₃ := by
  classical
  intro m hm
  have := AddMonoidAlgebra.support_coeff_mul_subset u v (Finsupp.mem_support_iff.mpr hm)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp this
  exact h a b (hu a (Finsupp.mem_support_iff.mp ha)) (hv b (Finsupp.mem_support_iff.mp hb))

theorem eq_zero_of_mem_suppSub_not {Q : (Fin N →₀ ℤ) → Prop} {u : Laurent k N}
    (h₁ : u ∈ suppSub k Q) (h₂ : u ∈ suppSub k fun a => ¬ Q a) : u = 0 := by
  ext a
  by_contra h
  exact h₂ a h (h₁ a h)

open Classical in
/-- The part of a Laurent polynomial with exponents satisfying `Q`. -/
noncomputable def filt (Q : (Fin N →₀ ℤ) → Prop) : Laurent k N →+ Laurent k N where
  toFun u := .ofCoeff (u.coeff.filter Q)
  map_zero' := by simp [Finsupp.filter_zero]
  map_add' u v := by simp [Finsupp.filter_add]

open Classical in
theorem filt_coeff (Q : (Fin N →₀ ℤ) → Prop) (u : Laurent k N) (a : Fin N →₀ ℤ) :
    (filt Q u).coeff a = if Q a then u.coeff a else 0 := by
  simp [filt, Finsupp.filter_apply]

theorem filt_add_filt_not (Q : (Fin N →₀ ℤ) → Prop) (u : Laurent k N) :
    filt Q u + filt (fun a => ¬ Q a) u = u := by
  ext a
  by_cases h : Q a <;> simp [filt_coeff, h]

theorem filt_mem (Q : (Fin N →₀ ℤ) → Prop) (u : Laurent k N) : filt Q u ∈ suppSub k Q := by
  intro a ha
  by_contra h
  exact ha (by simp [filt_coeff, h])

theorem filt_mem_of_mem (Q : (Fin N →₀ ℤ) → Prop) {Q' : (Fin N →₀ ℤ) → Prop} {u : Laurent k N}
    (hu : u ∈ suppSub k Q') : filt Q u ∈ suppSub k Q' := by
  intro a ha
  refine hu a fun h => ha ?_
  simp [filt_coeff, h]

/-! ### Polynomials inside Laurent polynomials -/

/-- Exponent vectors of polynomials as exponent vectors of Laurent polynomials. -/
noncomputable def castZ : (Fin N →₀ ℕ) →+ (Fin N →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp] theorem castZ_apply (b : Fin N →₀ ℕ) (i : Fin N) : castZ b i = (b i : ℤ) := rfl

theorem wdeg_castZ (w : Fin N → ℕ) (b : Fin N →₀ ℕ) :
    wdeg w (castZ b) = ((Finsupp.weight w b : ℕ) : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
  simp [wdeg, mul_comm]

/-- The inclusion of the polynomial ring into the Laurent polynomial ring. -/
noncomputable def toL : MvPolynomial (Fin N) k →+* Laurent k N :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun i => AddMonoidAlgebra.single (Finsupp.single i 1) 1)

theorem prod_single_one {ι : Type*} (s : Finset ι) (g : ι → Fin N →₀ ℤ) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : k) : Laurent k N) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

theorem toL_X (i : Fin N) :
    toL (MvPolynomial.X i : MvPolynomial (Fin N) k) =
      AddMonoidAlgebra.single (Finsupp.single i 1) 1 := by
  simp [toL]

theorem toL_monomial (b : Fin N →₀ ℕ) (c : k) :
    toL (MvPolynomial.monomial b c) = AddMonoidAlgebra.single (castZ b) c := by
  rw [toL, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single_one]
  have : ∑ i, b i • Finsupp.single i (1 : ℤ) = castZ b := by
    ext j
    simp [Finsupp.single_apply]
  rw [this]
  simp [AddMonoidAlgebra.singleZeroRingHom, AddMonoidAlgebra.single_mul_single]

theorem toL_mem_suppSub {Q : (Fin N →₀ ℤ) → Prop} (g : MvPolynomial (Fin N) k)
    (h : ∀ b, g.coeff b ≠ 0 → Q (castZ b)) : toL g ∈ suppSub k Q := by
  rw [← g.support_sum_monomial_coeff, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [toL_monomial]
  exact single_mem_suppSub _ (h b (MvPolynomial.mem_support_iff.mp hb))

theorem exists_toL_eq_of_nonneg (u : Laurent k N) (h : ∀ a, u.coeff a ≠ 0 → ∀ i, 0 ≤ a i) :
    ∃ g : MvPolynomial (Fin N) k, toL g = u := by
  refine ⟨∑ a ∈ u.coeff.support,
    MvPolynomial.monomial (a.mapRange Int.toNat rfl) (u.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single u]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [toL_monomial]
  congr 1
  ext i
  simp [Int.toNat_of_nonneg (h a (Finsupp.mem_support_iff.mp ha) i)]

theorem single_neg_mul_single (a : Fin N →₀ ℤ) :
    (AddMonoidAlgebra.single (-a) (1 : k) : Laurent k N) * AddMonoidAlgebra.single a 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]

/-! ### Multiplicities of a tuple -/

/-- The exponent vector of `∏ i, x (s i)`. -/
noncomputable def tupleMult {p : ℕ} (s : Fin p → Fin N) : Fin N →₀ ℤ := ∑ i, Finsupp.single (s i) 1

theorem tupleMult_apply {p : ℕ} (s : Fin p → Fin N) (j : Fin N) :
    tupleMult s j = ∑ i, if s i = j then (1 : ℤ) else 0 := by
  simp [tupleMult, Finsupp.single_apply]

theorem tupleMult_nonneg {p : ℕ} (s : Fin p → Fin N) (j : Fin N) : 0 ≤ tupleMult s j := by
  rw [tupleMult_apply]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp

theorem tupleMult_eq_zero {p : ℕ} {s : Fin p → Fin N} {j : Fin N} (hj : j ∉ Set.range s) :
    tupleMult s j = 0 := by
  rw [tupleMult_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : s i ≠ j := fun h => hj ⟨i, h⟩
  simp [this]

theorem one_le_tupleMult {p : ℕ} {s : Fin p → Fin N} {j : Fin N} (hj : j ∈ Set.range s) :
    1 ≤ tupleMult s j := by
  obtain ⟨i, rfl⟩ := hj
  rw [tupleMult_apply]
  calc (1 : ℤ) = if s i = s i then 1 else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i' => if s i' = s i then (1 : ℤ) else 0)
        (fun i' _ => by split_ifs <;> simp) (Finset.mem_univ i)

theorem wdeg_single (w : Fin N → ℕ) (j : Fin N) : wdeg w (Finsupp.single j 1) = w j := by
  simp [wdeg, Finsupp.single_apply]

theorem wdeg_tupleMult (w : Fin N → ℕ) {p : ℕ} (s : Fin p → Fin N) :
    wdeg w (tupleMult s) = ∑ i, (w (s i) : ℤ) := by
  have h : ∀ (t : Finset (Fin p)), wdeg w (∑ i ∈ t, Finsupp.single (s i) 1) =
      ∑ i ∈ t, (w (s i) : ℤ) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp [wdeg]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wdeg_add, ih, wdeg_single]
  exact h _

theorem single_nsmul_tupleMult {p : ℕ} (s : Fin p → Fin N) (m : ℕ) :
    (AddMonoidAlgebra.single (m • tupleMult s) (1 : k) : Laurent k N) =
      toL ((∏ i, MvPolynomial.X (s i)) ^ m) := by
  rw [map_pow, map_prod]
  simp only [toL_X]
  rw [prod_single_one, AddMonoidAlgebra.single_pow, one_pow, tupleMult]

theorem exists_clear {p : ℕ} (s : Fin p → Fin N) (u : Laurent k N)
    (h : ∀ a, u.coeff a ≠ 0 → ∀ i, i ∉ Set.range s → 0 ≤ a i) :
    ∃ (m : ℕ) (g : MvPolynomial (Fin N) k),
      toL g = AddMonoidAlgebra.single (m • tupleMult s) 1 * u := by
  refine ⟨∑ a ∈ u.coeff.support, ∑ i, (a i).natAbs, ?_⟩
  set m := ∑ a ∈ u.coeff.support, ∑ i, (a i).natAbs with hm
  refine exists_toL_eq_of_nonneg _ ?_
  have hmem : u ∈ suppSub k fun a => u.coeff a ≠ 0 := fun a ha => ha
  have := mul_mem_suppSub (Q₁ := fun a => a = m • tupleMult s) (Q₂ := fun a => u.coeff a ≠ 0)
    (Q₃ := fun b => ∀ i, 0 ≤ b i) ?_ (single_mem_suppSub (1 : k) rfl) hmem
  · exact this
  · rintro _ a rfl ha i
    have h1 : ((a i).natAbs : ℤ) ≤ m := by
      have h2 : (a i).natAbs ≤ ∑ i, (a i).natAbs :=
        Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h3 : ∑ i, (a i).natAbs ≤ m :=
        Finset.single_le_sum (f := fun a : Fin N →₀ ℤ => ∑ i, (a i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
      exact_mod_cast h2.trans h3
    have hval : (m • tupleMult s + a) i = m * tupleMult s i + a i := by simp
    rw [hval]
    by_cases hi : i ∈ Set.range s
    · have h4 := one_le_tupleMult hi
      have h5 : (m : ℤ) ≤ m * tupleMult s i := le_mul_of_one_le_right (by positivity) h4
      omega
    · have := h a ha i hi
      rw [tupleMult_eq_zero hi]
      omega

/-! ### The pieces -/

/-- The degree-`n` part of `k[x][1/∏ x (s i)]` inside the Laurent polynomials: exponents
non-negative outside the range of `s`, weighted degree `n`. -/
def monPiece (k : Type*) [Field k] {N : ℕ} (w : Fin N → ℕ) (n : ℤ) :
    ∀ p : ℕ, (Fin p → Fin N) → AddSubgroup (Laurent k N) :=
  fun _ s => suppSub k fun a => (∀ i, i ∉ Set.range s → 0 ≤ a i) ∧ wdeg w a = n

theorem faceMono_monPiece (w : Fin N → ℕ) (n : ℤ) : FaceMono (monPiece k w n) := by
  intro p t i
  refine suppSub_mono fun a ha => ⟨fun j hj => ha.1 j fun ⟨l, hl⟩ => hj ⟨i.succAbove l, hl⟩, ha.2⟩

/-! ### Evaluation of Laurent polynomials at non-zero elements of a field -/

section Eval

variable {K : Type*} [Field K]

/-- Laurent monomials evaluated at non-zero elements. -/
noncomputable def monoHom (y : Fin N → K) (hy : ∀ i, y i ≠ 0) :
    Multiplicative (Fin N →₀ ℤ) →* K where
  toFun a := ∏ i, y i ^ (a.toAdd i)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add₀ (hy _), Finset.prod_mul_distrib]

/-- Evaluation of Laurent polynomials at non-zero elements of a field. -/
noncomputable def evalL (ψ : k →+* K) (y : Fin N → K) (hy : ∀ i, y i ≠ 0) : Laurent k N →+* K :=
  AddMonoidAlgebra.liftNCRingHom ψ (monoHom y hy) (fun _ _ => Commute.all _ _)

theorem evalL_single (ψ : k →+* K) (y : Fin N → K) (hy : ∀ i, y i ≠ 0) (a : Fin N →₀ ℤ) (c : k) :
    evalL ψ y hy (AddMonoidAlgebra.single a c) = ψ c * ∏ i, y i ^ a i := by
  rw [evalL, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem evalL_toL (ψ : k →+* K) (y : Fin N → K) (hy : ∀ i, y i ≠ 0)
    (g : MvPolynomial (Fin N) k) : evalL ψ y hy (toL g) = MvPolynomial.eval₂ ψ y g := by
  have h : (evalL ψ y hy).comp toL = MvPolynomial.eval₂Hom ψ y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [toL, AddMonoidAlgebra.singleZeroRingHom, evalL_single]
    · intro i
      classical
      simp [toL_X, evalL_single, Finsupp.single_apply, Finset.prod_eq_single i]
  exact RingHom.congr_fun h g

end Eval

end QHKernels.GradedCech
