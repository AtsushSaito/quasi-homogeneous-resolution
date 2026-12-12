module

/-
CompleteIntersection/Poly.lean — the complete intersection computation: the induction on the
length of the regular sequence, for the `P`-modules `P/(f_1..f_j)`, `P = k[x_1..x_N]`, graded by
the images of the weighted homogeneous polynomials (integer degrees).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `ciI f j = (f_1..f_j)` (as `Ideal.ofList` of the first `j` elements), `ciG f j i` the image of
  the polynomials of weighted degree `i` in `P/ciI f j`.
* `FourProps`: the four properties of `CechRegularElementStep`.
* `ci_sat`: `g • m ∈ 𝒢 i ⇒ m ∈ 𝒢 (i - d)` for a homogeneous ideal and a regular `g`.
* `fourProps_base` (the polynomial ring, Spec/CechRees.lean) and `fourProps_ci` (induction with
  `step_general`).
* `ciPiece_eq_natPieceInt`: the image pieces are the pieces `natPieceInt 𝒜` of the grading.
-/
public import QHKernels.CompleteIntersection.Restrict
public import QHKernels.Foundations.CechRees.Monomial
public import QHKernels.StructureSheaf.HypTop

@[expose] public section

namespace QHKernels.CompleteIntersection

open QHKernels.Spec QHKernels.CechRees MvPolynomial
open scoped Pointwise

universe u v

section Props

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
  (M : Type v) [AddCommGroup M] [Module R M] (𝒢 : ℤ → AddSubgroup M) (e : J → ℤ)

/-- The four properties: exact below `D`, exact at `D` above `a`, not exact at `D` in degree
`a`, exact above `D` from `a` on. -/
def FourProps (D : ℕ) (a : ℤ) : Prop :=
  (∀ p : ℕ, p < D → ∀ n : ℤ, LocCechExactAt x M (locCechPiece x M 𝒢 e n) p) ∧
  (∀ n : ℤ, a < n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) D) ∧
  ¬ LocCechExactAt x M (locCechPiece x M 𝒢 e a) D ∧
  (∀ p : ℕ, D < p → ∀ n : ℤ, a ≤ n → LocCechExactAt x M (locCechPiece x M 𝒢 e n) p)

/-- `FourProps` only depends on the exactness, position by position and degree by degree. -/
theorem fourProps_congr {M' : Type v} [AddCommGroup M'] [Module R M'] {R' : Type u} [CommRing R']
    [Module R' M'] (x' : J → R') (𝒢' : ℤ → AddSubgroup M') {D : ℕ} {a : ℤ}
    (h : ∀ (n : ℤ) (p : ℕ), LocCechExactAt x M (locCechPiece x M 𝒢 e n) p ↔
      LocCechExactAt x' M' (locCechPiece x' M' 𝒢' e n) p) :
    FourProps x M 𝒢 e D a → FourProps x' M' 𝒢' e D a := by
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨fun p hp n => (h n p).mp (h1 p hp n), fun n hn => (h n D).mp (h2 n hn),
    fun h' => h3 ((h a D).mpr h'), fun p hp n hn => (h n p).mp (h4 p hp n hn)⟩

end Props

variable {k : Type u} [Field k] {N : ℕ}

/-- Integer weights from natural weights. -/
def wz (w : Fin N → ℕ) : Fin N → ℤ := fun i => (w i : ℤ)

theorem weight_wz (w : Fin N → ℕ) (b : Fin N →₀ ℕ) :
    Finsupp.weight (wz w) b = ((Finsupp.weight w b : ℕ) : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, wz]

theorem isWeightedHomogeneous_wz {w : Fin N → ℕ} {φ : MvPolynomial (Fin N) k} {n : ℕ}
    (h : IsWeightedHomogeneous w φ n) : IsWeightedHomogeneous (wz w) φ (n : ℤ) := by
  intro b hb
  rw [weight_wz, h hb]

/-- The polynomials of integer weighted degree `i`. -/
abbrev wpiece (w : Fin N → ℕ) (i : ℤ) : Submodule k (MvPolynomial (Fin N) k) :=
  weightedHomogeneousSubmodule k (wz w) i

/-- The image of the pieces in a quotient. -/
noncomputable def qPiece (w : Fin N → ℕ) (I : Ideal (MvPolynomial (Fin N) k)) (i : ℤ) :
    AddSubgroup (MvPolynomial (Fin N) k ⧸ I) :=
  (wpiece (k := k) w i).toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom

section Quot

variable (w : Fin N → ℕ) (I : Ideal (MvPolynomial (Fin N) k))

theorem mk_mem_qPiece {i : ℤ} {p : MvPolynomial (Fin N) k} (hp : p ∈ wpiece (k := k) w i) :
    Ideal.Quotient.mk I p ∈ qPiece w I i :=
  ⟨p, hp, rfl⟩

theorem qPiece_smul {q : MvPolynomial (Fin N) k} {e : ℤ} (hq : q ∈ wpiece (k := k) w e) (i : ℤ)
    (m : MvPolynomial (Fin N) k ⧸ I) (hm : m ∈ qPiece w I i) : q • m ∈ qPiece w I (i + e) := by
  obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.mp hm
  have h : q * p ∈ wpiece (k := k) w (i + e) := by
    rw [add_comm]; exact IsWeightedHomogeneous.mul hq hp
  exact ⟨q * p, h, rfl⟩

theorem qPiece_X (i : ℤ) (j : Fin N) (m : MvPolynomial (Fin N) k ⧸ I) (hm : m ∈ qPiece w I i) :
    (X j : MvPolynomial (Fin N) k) • m ∈ qPiece w I (i + wz w j) :=
  qPiece_smul w I (isWeightedHomogeneous_X k (wz w) j) i m hm

/-- Saturation: for a homogeneous ideal and a regular homogeneous `g`. -/
theorem ci_sat (hI : ∀ (i : ℤ) (r : MvPolynomial (Fin N) k), r ∈ I →
      ((weightedDecomposition k (wz w)).decompose' r i :
        MvPolynomial (Fin N) k) ∈ I)
    {g : MvPolynomial (Fin N) k} {d : ℤ} (hg : g ∈ wpiece (k := k) w d)
    (hreg : IsSMulRegular (MvPolynomial (Fin N) k ⧸ I) g)
    (i : ℤ) (m : MvPolynomial (Fin N) k ⧸ I) (hm : g • m ∈ qPiece w I i) :
    m ∈ qPiece w I (i - d) := by
  let _ := weightedGradedAlgebra k (wz w)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
  obtain ⟨p, hp, hpq⟩ := AddSubgroup.mem_map.mp hm
  change Ideal.Quotient.mk I p = Ideal.Quotient.mk I (g * q) at hpq
  obtain ⟨t, rfl⟩ : ∃ t, i = d + t := ⟨i - d, by ring⟩
  set q' : MvPolynomial (Fin N) k :=
    ((DirectSum.decompose (wpiece (k := k) w) q t : wpiece (k := k) w t) : MvPolynomial (Fin N) k)
    with hq'
  have hmem : g * q - p ∈ I := Ideal.Quotient.eq.mp hpq.symm
  have h1 : (DirectSum.decompose (wpiece (k := k) w) (g * q - p) (d + t) :
      MvPolynomial (Fin N) k) ∈ I := hI (d + t) _ hmem
  have h2 : (DirectSum.decompose (wpiece (k := k) w) (g * q - p) (d + t) :
      MvPolynomial (Fin N) k) = g * q' - p := by
    rw [DirectSum.decompose_sub (wpiece (k := k) w), DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      DirectSum.coe_decompose_mul_add_of_left_mem (wpiece (k := k) w) hg,
      DirectSum.decompose_of_mem_same (wpiece (k := k) w) hp]
  have h3 : Ideal.Quotient.mk I (g * q') = Ideal.Quotient.mk I (g * q) := by
    rw [← hpq]
    rw [h2] at h1
    exact Ideal.Quotient.eq.mpr h1
  have h4 : Ideal.Quotient.mk I q = Ideal.Quotient.mk I q' := hreg h3.symm
  rw [h4, show d + t - d = t by ring]
  exact mk_mem_qPiece w I (DirectSum.decompose (wpiece (k := k) w) q t).2

/-- An ideal generated by weighted homogeneous elements is homogeneous. -/
theorem span_homogeneous (s : Set (MvPolynomial (Fin N) k))
    (hs : ∀ r ∈ s, ∃ n : ℕ, IsWeightedHomogeneous w r n) (i : ℤ) (r : MvPolynomial (Fin N) k)
    (hr : r ∈ Ideal.span s) :
    ((weightedDecomposition k (wz w)).decompose' r i :
      MvPolynomial (Fin N) k) ∈ Ideal.span s := by
  let _ := weightedGradedAlgebra k (wz w)
  have := Ideal.homogeneous_span (wpiece (k := k) w) s fun r hr => by
    obtain ⟨n, hn⟩ := hs r hr
    exact ⟨(n : ℤ), isWeightedHomogeneous_wz hn⟩
  exact this i hr

end Quot

section CI

variable (w : Fin N → ℕ) {c : ℕ} (f : Fin c → MvPolynomial (Fin N) k)

/-- `(f_1..f_j)`. -/
noncomputable abbrev ciI (j : ℕ) : Ideal (MvPolynomial (Fin N) k) := Ideal.ofList ((List.ofFn f).take j)

theorem ciI_homogeneous (d : Fin c → ℕ) (hf : ∀ j, IsWeightedHomogeneous w (f j) (d j)) (j : ℕ)
    (i : ℤ) (r : MvPolynomial (Fin N) k) (hr : r ∈ ciI f j) :
    ((weightedDecomposition k (wz w)).decompose' r i :
      MvPolynomial (Fin N) k) ∈ ciI f j :=
  span_homogeneous w _ (fun r hr => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
    exact ⟨d l, hf l⟩) i r hr

theorem ciI_zero : ciI f 0 = ⊥ := by simp [ciI]

theorem ciI_succ {j : ℕ} (hj : j < c) : ciI f (j + 1) = ciI f j ⊔ Ideal.span {f ⟨j, hj⟩} := by
  simp only [ciI, List.take_add_one, Ideal.ofList_append]
  rw [List.getElem?_ofFn]
  simp [hj]

theorem ciI_le_succ {j : ℕ} (hj : j < c) : ciI f j ≤ ciI f (j + 1) := by
  rw [ciI_succ f hj]; exact le_sup_left

theorem ciI_full (I : Ideal (MvPolynomial (Fin N) k)) (hI : I = Ideal.span (Set.range f)) :
    ciI f c = I := by
  rw [hI, ciI, List.take_of_length_le (by simp)]
  exact congrArg Ideal.span (Set.ext fun r => by simp [List.mem_ofFn])

theorem ciI_regular (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k)
    (List.ofFn f)) {j : ℕ} (hj : j < c) :
    IsSMulRegular (MvPolynomial (Fin N) k ⧸ ciI f j) (f ⟨j, hj⟩) := by
  have h := hreg.regular_mod_prev j (by simp [hj])
  rw [Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_ofFn] at h
  exact h

/-- `a_j = Σ_{l < j} d_l - Σ w`. -/
def aInv (d : Fin c → ℕ) (j : ℕ) : ℤ :=
  (∑ l ∈ Finset.range j, if h : l < c then (d ⟨l, h⟩ : ℤ) else 0) - ∑ i, (w i : ℤ)

/-- The polynomial ring: Spec/CechRees.lean. -/
theorem fourProps_poly :
    FourProps (fun i => (X i : MvPolynomial (Fin N) k)) (MvPolynomial (Fin N) k)
      (fun m => (wpiece (k := k) w m).toAddSubgroup) (wz w) N (-∑ i, (w i : ℤ)) := by
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  refine ⟨fun p hp n => ?_, fun n hn => ?_, ?_, fun p hp n _ => ?_⟩
  · exact polyCechExactBelowTop k (Fin N) (wz w) (Fin N) id Function.injective_id n p
      (by omega)
  · have := polyCechExactTop k (Fin N) (wz w) (Fin N) id Function.injective_id n (by
      intro a ha _ heq
      rw [Finsupp.sum_fintype _ _ (by simp)] at heq
      have : ∑ i, a i * wz w i ≤ -∑ i, (w i : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := ha i
        have h2 : (0 : ℤ) ≤ w i := Int.natCast_nonneg _
        simp only [id, wz] at h1 ⊢
        nlinarith
      omega)
    rwa [hcard] at this
  · have := polyCechTopNotExact k (Fin N) (wz w) (Fin N) id Function.injective_id
    rw [hcard] at this
    exact this
  · exact QHKernels.RationalO.locCechExactAt_of_card_lt _ _ _ p (by rw [hcard]; exact hp)

/-- `P ≅ P/(0)` matches the pieces. -/
theorem fourProps_base :
    FourProps (fun i => (X i : MvPolynomial (Fin N) k)) (MvPolynomial (Fin N) k ⧸ ciI f 0)
      (qPiece w (ciI f 0)) (wz w) N (aInv (c := c) w (fun _ => 0) 0) := by
  have hb : aInv (c := c) w (fun _ : Fin c => (0 : ℕ)) 0 = -∑ i, (w i : ℤ) := by simp [aInv]
  refine fourProps_congr _ _ _ _ _ _ (fun n p => ?_) (hb ▸ fourProps_poly (k := k) w)
  refine QHKernels.RationalOmega2.locCechExactOfLinearEquiv _ _ _ _ _
    (Submodule.quotEquivOfEqBot (ciI f 0) (ciI_zero f)).symm _ _ _ (fun n y hy => ?_)
    (fun n z hz => ?_) n p
  · exact ⟨y, hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact hy

theorem qPiece_succ {j : ℕ} (hj : j < c) (i : ℤ) :
    (qPiece w (ciI f j) i).map
        (Ideal.Quotient.factorₐ (MvPolynomial (Fin N) k) (ciI_le_succ f hj)).toLinearMap.toAddMonoidHom =
      qPiece w (ciI f (j + 1)) i := by
  rw [qPiece, qPiece, AddSubgroup.map_map]
  rfl

theorem aInv_succ (d : Fin c → ℕ) {j : ℕ} (hj : j < c) :
    aInv w d j + (d ⟨j, hj⟩ : ℤ) = aInv w d (j + 1) := by
  simp only [aInv, Finset.sum_range_succ, hj, ↓reduceDIte]
  ring

/-- The induction on the length of the regular sequence. -/
theorem fourProps_ci (d : Fin c → ℕ) (hf : ∀ j, IsWeightedHomogeneous w (f j) (d j))
    (hd : ∀ j, 0 < d j)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin N) k) (List.ofFn f))
    (hcN : c ≤ N) : ∀ j : ℕ, j ≤ c →
    FourProps (fun i => (X i : MvPolynomial (Fin N) k)) (MvPolynomial (Fin N) k ⧸ ciI f j)
      (qPiece w (ciI f j)) (wz w) (N - j) (aInv w d j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : aInv w d 0 = aInv (c := c) w (fun _ => 0) 0 := by simp [aInv]
    rw [h0]
    exact fourProps_base w f
  | succ j ih =>
    intro hj
    have hj' : j < c := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hfz : f ⟨j, hj'⟩ ∈ wpiece (k := k) w (d ⟨j, hj'⟩ : ℤ) := isWeightedHomogeneous_wz (hf _)
    have hmemf : f ⟨j, hj'⟩ ∈ ciI f (j + 1) := by
      rw [ciI_succ f hj']; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hS := step_general
      (Ideal.Quotient.factorₐ (MvPolynomial (Fin N) k) (ciI_le_succ f hj')).toLinearMap
      (fun l i m hm => qPiece_X w _ i l m hm) (fun i m hm => qPiece_smul w _ hfz i m hm)
      (ci_sat w _ (ciI_homogeneous w f d hf j) hfz (ciI_regular f hreg hj'))
      (ciI_regular f hreg hj') (fun m => ?_) (fun m hm => ?_) (by exact_mod_cast hd ⟨j, hj'⟩)
      (by omega : 1 ≤ N - j) h1 h2 h3 h4
    · obtain ⟨c1, c2, c3, c4⟩ := hS
      have hfun : (fun i => (qPiece w (ciI f j) i).map
          (Ideal.Quotient.factorₐ (MvPolynomial (Fin N) k)
            (ciI_le_succ f hj')).toLinearMap.toAddMonoidHom) = qPiece w (ciI f (j + 1)) :=
        funext (qPiece_succ w f hj')
      have hD : N - j - 1 = N - (j + 1) := by omega
      rw [hfun] at c1 c2 c3 c4
      rw [hD, aInv_succ w d hj'] at c2 c3 c4
      exact ⟨fun p hp n => c1 p (by omega) n, c2, c3, c4⟩
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
      change Ideal.Quotient.mk (ciI f (j + 1)) (f ⟨j, hj'⟩ * q) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hmemf)
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
      change Ideal.Quotient.mk (ciI f (j + 1)) q = 0 at hm
      rw [Ideal.Quotient.eq_zero_iff_mem, ciI_succ f hj', Submodule.mem_sup] at hm
      obtain ⟨y, hy, z, hz, hyz⟩ := hm
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      refine ⟨Ideal.Quotient.mk (ciI f j) a, ?_⟩
      change Ideal.Quotient.mk (ciI f j) (f ⟨j, hj'⟩ * a) = Ideal.Quotient.mk (ciI f j) q
      refine Ideal.Quotient.eq.mpr ?_
      have : f ⟨j, hj'⟩ * a - q = -y := by rw [← hyz]; ring
      rw [this]
      exact neg_mem hy

end CI

section Pieces

variable (w : Fin N → ℕ)

/-- The image pieces are the pieces of the grading `𝒜` (with `x̄_i ∈ 𝒜 (w i)`). -/
theorem qPiece_eq_natPieceInt (I : Ideal (MvPolynomial (Fin N) k))
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (X i) ∈ 𝒜 (w i)) (n : ℤ) :
    qPiece w I n = natPieceInt 𝒜 n := by
  have hx' : ∀ i, Ideal.Quotient.mkₐ k I (X i) ∈ 𝒜 (w i) := hx
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : natPieceInt 𝒜 n = ⊥ := by simp [natPieceInt, not_le.mpr hn]
    rw [h0, eq_bot_iff]
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p = 0 := by
      refine MvPolynomial.ext _ _ fun b => ?_
      by_contra hb
      rw [AddMonoidAlgebra.coeff_zero] at hb
      have h1 := hp hb
      rw [weight_wz] at h1
      omega
    rw [AddSubgroup.mem_bot]
    simp [hp0]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h0 : natPieceInt 𝒜 (m : ℤ) = AddSubgroup.ofClass (𝒜 m) := by simp [natPieceInt]
    rw [h0]
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      change Ideal.Quotient.mkₐ k I p ∈ 𝒜 m
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun b hb => ?_
      have hw : Finsupp.weight w b = m := by
        have h1 := hp (MvPolynomial.mem_support_iff.mp hb)
        rw [weight_wz] at h1
        exact_mod_cast h1
      have h2 := QHKernels.RationalO.map_monomial_mem w 𝒜 (Ideal.Quotient.mkₐ k I) hx' b
        (p.coeff b)
      rwa [hw] at h2
    · intro hr
      change r ∈ 𝒜 m at hr
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h1 := QHKernels.RationalO.proj_map_eq w 𝒜 (Ideal.Quotient.mkₐ k I) hx' p m
      have h2 : GradedRing.proj 𝒜 m (Ideal.Quotient.mkₐ k I p) = Ideal.Quotient.mkₐ k I p := by
        have hr' : Ideal.Quotient.mkₐ k I p ∈ 𝒜 m := hr
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hr']
      refine ⟨_, ?_, (h2.symm.trans h1).symm⟩
      refine Submodule.sum_mem _ fun b hb => ?_
      exact isWeightedHomogeneous_monomial _ _ _
        (by rw [weight_wz, (Finset.mem_filter.mp hb).2])

end Pieces

end QHKernels.CompleteIntersection

end
