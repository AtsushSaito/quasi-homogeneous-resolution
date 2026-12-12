module

/-
StructureSheaf/HypTop.lean — the hypersurface `R = k[x_1..x_N]/(f)` (weighted homogeneous `f ≠ 0`,
positive weights, `R` a domain in which no `x_i` is zero), Čech complex of `R` on the classes of
the `x_i` inside the fraction field of `R`:
* `hypAmbCechExactTop` — the degree-`n` part is exact at the top position `N` (every `n : ℤ`),
  from `hypersurfaceTopCechVanishes` through the ring map `laurentEval` from the Laurent
  polynomial ring to the fraction field;
* `irrelevant_le_span_classes` — the irrelevant ideal is contained in the ideal of the classes
  of the variables;
* `locCechExactAt_of_card_lt` — the positions above the number of elements are trivially exact.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.StructureSheaf.AmbPiece
public import QHKernels.Spec.ProjCohAlg
public import QHKernels.Foundations.GradedDuality.Hyp
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.GradedDuality

universe u v

section Eval

variable {k : Type u} [Field k] {N : ℕ} {F : Type v} [Field F]
  (g : MvPolynomial (Fin N) k →+* F) (hg : ∀ i, g (MvPolynomial.X i) ≠ 0)

/-- The value of a monomial under a ring map. -/
theorem map_monomial_eq {S : Type*} [CommSemiring S] (g : MvPolynomial (Fin N) k →+* S)
    (b : Fin N →₀ ℕ) (c : k) :
    g (MvPolynomial.monomial b c) = g (MvPolynomial.C c) * ∏ i, g (MvPolynomial.X i) ^ b i := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp

/-- The Laurent monomials evaluated at the non-zero elements `g (X i)` of a field. -/
noncomputable def laurentMonoHom : Multiplicative (Fin N → ℤ) →* F where
  toFun a := ∏ i, g (MvPolynomial.X i) ^ (Multiplicative.toAdd a i)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hg i) _ _

/-- The ring map from the Laurent polynomial ring to a field `F` extending a ring map
`g : k[x] → F` for which no `g (x_i)` is zero. -/
noncomputable def laurentEval : Laurent k N →+* F :=
  AddMonoidAlgebra.liftNCRingHom (g.comp MvPolynomial.C) (laurentMonoHom g hg)
    fun _ _ => Commute.all _ _

theorem laurentEval_single (a : Fin N → ℤ) (c : k) :
    laurentEval g hg (AddMonoidAlgebra.single a c) =
      g (MvPolynomial.C c) * ∏ i, g (MvPolynomial.X i) ^ a i := by
  rw [laurentEval, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem laurentEval_polyToLaurent (p : MvPolynomial (Fin N) k) :
    laurentEval g hg (polyToLaurent k N p) = g p := by
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [polyToLaurent_monomial, laurentEval_single, map_monomial_eq]
    simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]

end Eval

section Graded

variable {k : Type u} [Field k] {N : ℕ} (w : Fin N → ℕ) {R : Type v} [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (π : MvPolynomial (Fin N) k →ₐ[k] R)
  (hx : ∀ i, π (MvPolynomial.X i) ∈ 𝒜 (w i))

include hx in
/-- The class of a monomial of weight `e` lies in `𝒜 e`. -/
theorem map_monomial_mem (b : Fin N →₀ ℕ) (c : k) :
    π (MvPolynomial.monomial b c) ∈ 𝒜 (Finsupp.weight w b) := by
  have h1 : (MvPolynomial.monomial b c : MvPolynomial (Fin N) k) =
      c • MvPolynomial.monomial b (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h2 := map_monomial_eq (π : MvPolynomial (Fin N) k →+* R) b (1 : k)
  simp only [RingHom.coe_coe, map_one, one_mul] at h2
  rw [h2, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact SetLike.prod_pow_mem_graded 𝒜 _ _ _ fun i _ => hx i

include hx in
/-- The component of degree `e` of the class of a polynomial is the class of the sum of its
monomials of weight `e`. -/
theorem proj_map_eq (p : MvPolynomial (Fin N) k) (e : ℕ) :
    GradedRing.proj 𝒜 e (π p) =
      π (∑ b ∈ p.support with Finsupp.weight w b = e,
        MvPolynomial.monomial b (p.coeff b)) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := map_monomial_mem w 𝒜 π hx b (p.coeff b)
  split_ifs with h
  · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same]
    exact h ▸ hb
  · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hb h]

omit [GradedAlgebra 𝒜] in
theorem mem_natPieceInt_of {e : ℕ} {d : ℤ} (h : d = e) {r : R} (hr : r ∈ 𝒜 e) :
    r ∈ natPieceInt 𝒜 d := by
  subst h
  simp only [natPieceInt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact hr

variable {F : Type*} [Field F] (ι : R →+* F) (g : MvPolynomial (Fin N) k →+* F)
  (hg : ∀ i, g (MvPolynomial.X i) ≠ 0) (hgι : ∀ p, g p = ι (π p))

include hx hgι in
/-- A Laurent monomial of degree `n` with non-negative exponents off `σ` is sent into the
degree-`n` part of `R[1/x_σ]`. -/
theorem laurentEval_single_mem (σ : Finset (Fin N)) (n : ℤ) (a : Fin N → ℤ)
    (h1 : ∀ i, i ∉ σ → 0 ≤ a i) (h2 : laurentDeg w a = n) (c : k) :
    laurentEval g hg (AddMonoidAlgebra.single a c) ∈
      ambPiece ι (fun i => π (MvPolynomial.X i)) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n σ := by
  classical
  set m : ℕ := ∑ i, (a i).natAbs with hm
  have hnn : ∀ i, 0 ≤ a i + if i ∈ σ then (m : ℤ) else 0 := by
    intro i
    by_cases hi : i ∈ σ
    · simp only [hi, ↓reduceIte]
      have : (a i).natAbs ≤ m :=
        Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · simpa [hi] using h1 i hi
  set b : Fin N →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (a i + if i ∈ σ then (m : ℤ) else 0).toNat with hb
  have hbi : ∀ i, (b i : ℤ) = a i + if i ∈ σ then (m : ℤ) else 0 := by
    intro i
    rw [hb, Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (hnn i)]
  have hdeg : n + (m : ℤ) * ∑ i ∈ σ, (w i : ℤ) = (Finsupp.weight w b : ℕ) := by
    rw [← laurentDeg_up, ← h2, laurentDeg, laurentDeg, Finset.mul_sum]
    simp only [up_apply, hbi, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine AddSubgroup.subset_closure ⟨m, π (MvPolynomial.monomial b c),
    mem_natPieceInt_of 𝒜 hdeg (map_monomial_mem w 𝒜 π hx b c), ?_⟩
  rw [← hgι, map_monomial_eq, laurentEval_single, map_prod, ← Finset.prod_pow]
  simp only [← hgι]
  rw [mul_left_comm]
  congr 1
  rw [← Finset.univ_inter σ, ← Finset.prod_ite_mem, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast _ (b i), hbi, zpow_add₀ (hg i)]
  split_ifs <;> simp [mul_comm]

include hx hgι in
/-- The degree-`n` part of `P[x_i⁻¹ : i ∈ S]` is sent into the degree-`n` part of `R[1/x_σ]`
when `S ⊆ σ`. -/
theorem laurentEval_mem (σ : Finset (Fin N)) (S : Set (Fin N)) (hS : ∀ i, i ∉ σ → i ∉ S)
    (n : ℤ) {z : Laurent k N} (hz : z ∈ laurentPiece k w S n) :
    laurentEval g hg z ∈
      ambPiece ι (fun i => π (MvPolynomial.X i)) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n σ := by
  rw [← AddMonoidAlgebra.sum_coeff_single z, Finsupp.sum, map_sum]
  refine sum_mem fun a ha => ?_
  have h := (mem_laurentPiece.1 hz) a (Finsupp.mem_support_iff.1 ha)
  exact laurentEval_single_mem w 𝒜 π hx ι g hg hgι σ n a (fun i hi => h.1 i (hS i hi)) h.2 _

include hx hgι in
/-- Every element of the degree-`n` part of `R[1/(x_1⋯x_N)]` is the value of a Laurent polynomial
of degree `n`. -/
theorem exists_laurentEval_eq (hπ : Function.Surjective π) (n : ℤ) {z : F}
    (hz : z ∈ ambPiece ι (fun i => π (MvPolynomial.X i)) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n
      Finset.univ) :
    ∃ z₀ ∈ laurentPiece k w Set.univ n, laurentEval g hg z₀ = z := by
  classical
  have hle : ambPiece ι (fun i => π (MvPolynomial.X i)) (natPieceInt 𝒜) (fun i => (w i : ℤ)) n
      Finset.univ ≤ (laurentPiece k w Set.univ n).toAddSubgroup.map
        (laurentEval g hg).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨m, a, ha, hz⟩
    have hD : ι (∏ i, π (MvPolynomial.X i)) = ∏ i, g (MvPolynomial.X i) := by
      rw [map_prod]; simp only [← hgι]
    have hD0 : (∏ i, g (MvPolynomial.X i)) ^ m ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hg i)
    rw [hD] at hz
    by_cases hd : 0 ≤ n + (m : ℤ) * ∑ i, (w i : ℤ)
    · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hd
      simp only [he, natPieceInt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
      replace ha : a ∈ 𝒜 e := ha
      obtain ⟨p, rfl⟩ := hπ a
      have hq := proj_map_eq w 𝒜 π hx p e
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha] at hq
      refine ⟨∑ b ∈ p.support with Finsupp.weight w b = e,
        AddMonoidAlgebra.single (up b - fun _ => (m : ℤ)) (p.coeff b), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun b hb => ?_
        refine single_mem_laurentPiece (fun i hi => absurd trivial hi) ?_ _
        rw [laurentDeg_sub, laurentDeg_up, (Finset.mem_filter.1 hb).2, ← he]
        simp only [laurentDeg, Finset.mul_sum]
        have : ∑ i, (w i : ℤ) * (m : ℤ) = ∑ i, (m : ℤ) * (w i : ℤ) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        omega
      · apply mul_left_cancel₀ hD0
        rw [hz, hq, map_sum, ← hgι, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [laurentEval_single, map_monomial_eq, mul_left_comm, ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, up_apply, zpow_sub₀ (hg i), zpow_natCast, zpow_natCast,
          mul_div_cancel₀ _ (pow_ne_zero _ (hg i))]
    · simp only [natPieceInt, hd, ↓reduceIte] at ha
      have ha0 : a = 0 := by simpa using ha
      rw [ha0, map_zero] at hz
      have hz0 : z = 0 := (mul_eq_zero.1 hz).resolve_left hD0
      exact ⟨0, zero_mem _, by rw [hz0]; exact map_zero _⟩
  obtain ⟨z₀, hz₀, h⟩ := hle hz
  exact ⟨z₀, hz₀, h⟩

end Graded

/-- (Top position.)  `f ≠ 0` weighted homogeneous of degree `d` in `N` variables of positive
weights, `R = k[x]/(f)` a domain in which no `x_i` is zero, graded by `𝒜` with `x_i ∈ 𝒜 (w i)`.
For every `n : ℤ` the degree-`n` part of the Čech complex of `R` on the classes of the `x_i`,
written inside the fraction field of `R`, is exact at the position `N`. -/
theorem hypAmbCechExactTop (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ)
    (f : MvPolynomial (Fin N) k) (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0)
    (hw : ∀ i, 0 < w i) [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i))
    (hx0 : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ≠ 0) (n : ℤ) :
    AmbCechExactOn (Finset.univ : Finset (Fin N))
      (ambPiece
        (algebraMap (MvPolynomial (Fin N) k ⧸ Ideal.span {f})
          (FractionRing (MvPolynomial (Fin N) k ⧸ Ideal.span {f})))
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i))
        (natPieceInt 𝒜) (fun i => (w i : ℤ)) n) N := by
  classical
  set ι := algebraMap (MvPolynomial (Fin N) k ⧸ Ideal.span {f})
    (FractionRing (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) with hι
  set π : MvPolynomial (Fin N) k →ₐ[k] (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
    Ideal.Quotient.mkₐ k (Ideal.span {f}) with hπdef
  set g : MvPolynomial (Fin N) k →+* FractionRing (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
    ι.comp (Ideal.Quotient.mk (Ideal.span {f})) with hgdef
  have hgι : ∀ p, g p = ι (π p) := fun p => rfl
  have hg : ∀ i, g (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff ι (IsFractionRing.injective _ _)).2 (hx0 i)
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k _
  have hxπ : ∀ i, π (MvPolynomial.X i) ∈ 𝒜 (w i) := hx
  have hgf : g f = 0 := by
    rw [hgdef, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), map_zero]
  intro c hc hsupp _
  obtain ⟨z₀, hz₀, hz₀e⟩ := exists_laurentEval_eq w 𝒜 π hxπ ι g hg hgι hπ n (hc Finset.univ)
  obtain ⟨u, _, ht⟩ := hypersurfaceTopCechVanishes k N w hw d f hf hf0 n z₀ hz₀
  obtain ⟨t, htm, hte⟩ := exists_cechTopD_eq ht
  have hcu : c Finset.univ = ∑ i : Fin N, ((-1 : ℤ) ^ (i : ℕ)) • laurentEval g hg (t i) := by
    have h1 := congrArg (laurentEval g hg) hte
    rw [map_sub, map_mul, laurentEval_polyToLaurent, hgf, zero_mul, sub_zero, hz₀e,
      cechTopD_apply, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
  have hinj : ∀ i j : Fin N, (Finset.univ : Finset (Fin N)).erase i = Finset.univ.erase j →
      i = j := by
    intro i j h
    by_contra hij
    have : i ∈ (Finset.univ : Finset (Fin N)).erase j :=
      Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
    rw [← h] at this
    exact Finset.notMem_erase i _ this
  have hsq : ∀ i : Fin N, locCechSign i Finset.univ * locCechSign i Finset.univ = 1 := by
    intro i
    rw [locCechSign, ← mul_pow]
    simp
  set b : Finset (Fin N) → FractionRing (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
    fun σ => ∑ i : Fin N, if σ = Finset.univ.erase i then
      (locCechSign i Finset.univ * (-1 : ℤ) ^ (i : ℕ)) • laurentEval g hg (t i) else 0 with hb
  have hbi : ∀ i : Fin N, b (Finset.univ.erase i) =
      (locCechSign i Finset.univ * (-1 : ℤ) ^ (i : ℕ)) • laurentEval g hg (t i) := by
    intro i
    rw [hb]
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)).trans
      (by simp)
    exact ite_eq_right_iff.2 fun h => (hj (hinj i j h).symm).elim
  have hcard : ∀ (σ : Finset (Fin N)) (i : Fin N), σ = Finset.univ.erase i → σ.card + 1 = N := by
    intro σ i h
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 0 < N := i.pos
    omega
  refine ⟨b, fun σ => ?_, fun σ hσ => ?_, fun τ _ => ?_⟩
  · refine sum_mem fun i _ => ?_
    split_ifs with h
    · subst h
      refine zsmul_mem ?_ _
      exact laurentEval_mem w 𝒜 π hxπ ι g hg hgι (Finset.univ.erase i) {i}ᶜ
        (fun j hj => by simpa using hj) n (htm i)
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun i _ => ?_
    exact ite_eq_right_iff.2 fun h => (hσ ⟨Finset.subset_univ _, hcard σ i h⟩).elim
  · by_cases hτ : τ = Finset.univ
    · subst hτ
      rw [hcu, ambCechD]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbi, smul_smul, ← mul_assoc, hsq, one_mul]
    · have hτc : τ.card ≠ N := by
        intro h
        apply hτ
        rw [← Finset.card_eq_iff_eq_univ, h, Fintype.card_fin]
      rw [hsupp τ fun h => hτc h.2, ambCechD]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : b (τ.erase i) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        refine ite_eq_right_iff.2 fun h => (hτc ?_).elim
        have h1 := hcard _ j h
        rw [Finset.card_erase_of_mem hi] at h1
        have : 0 < τ.card := Finset.card_pos.2 ⟨i, hi⟩
        omega
      rw [this]
      exact zsmul_zero _

/-- The irrelevant ideal of `R = k[x]/(f)` (graded by `𝒜` with `x_i ∈ 𝒜 (w i)`) is contained in
the ideal generated by the classes of the variables. -/
theorem irrelevant_le_span_classes (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k)
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      Ideal.span (Set.range fun i : Fin N =>
        Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) := by
  classical
  set π : MvPolynomial (Fin N) k →ₐ[k] (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
    Ideal.Quotient.mkₐ k (Ideal.span {f}) with hπdef
  have hxπ : ∀ i, π (MvPolynomial.X i) ∈ 𝒜 (w i) := hx
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {f}) a
  have h0 : GradedRing.proj 𝒜 0 (π p) = 0 := ha
  rw [proj_map_eq w 𝒜 π hxπ p 0] at h0
  have hp : π p = π (∑ b ∈ p.support with Finsupp.weight w b = 0,
        MvPolynomial.monomial b (p.coeff b)) +
      π (∑ b ∈ p.support with ¬ Finsupp.weight w b = 0,
        MvPolynomial.monomial b (p.coeff b)) := by
    rw [← map_add, Finset.sum_filter_add_sum_filter_not]
    exact congrArg π p.as_sum
  change π p ∈ _
  rw [hp, h0, zero_add, map_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (Finset.mem_filter.1 hb).2 (map_zero _)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    exact hb0 (Finsupp.ext fun i => by simpa using not_exists.1 h i)
  have hmon : (MvPolynomial.monomial b (p.coeff b) : MvPolynomial (Fin N) k) =
      MvPolynomial.monomial (b - Finsupp.single i 1) (p.coeff b) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      Finsupp.sub_add_single_one_cancel hi]
  rw [hmon, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- (Trivial positions.)  For a finite index type `J` the complex of Spec/CechRees.lean is exact
at every position `p > #J`: there is no finite subset of `J` with `p` elements. -/
theorem locCechExactAt_of_card_lt {R : Type u} [CommRing R] {J : Type} [LinearOrder J]
    [Fintype J] (x : J → R) (M : Type v) [AddCommGroup M] [Module R M]
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)) (p : ℕ) (hp : Fintype.card J < p) :
    LocCechExactAt x M G p := by
  intro c _ hs _
  have hc : c = 0 := by
    funext σ
    exact hs σ (by have := Finset.card_le_univ σ; omega)
  exact ⟨0, fun σ => zero_mem _, fun _ _ => rfl, by rw [hc, map_zero]⟩

end QHKernels.RationalO

end
