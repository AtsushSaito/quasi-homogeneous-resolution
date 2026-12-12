module

/-
Foundations/GradedCech/Abstract.lean — package G1 of PLAN-rationality.md, the part without rings: the Čech
differential `Spec.cechD` on functions of tuples with values in an abelian group.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

* `cechD_cechD`: `d ∘ d = 0` (involution `(i, j) ↦ (i.succAbove j, j.predAbove i)`).
* `CechExact A p`, `FaceMono A`: exactness of the complex of cochains with values in a family of
  subgroups `A p s ≤ K` that grows along faces.
* `cechD_hC_add`: the contracting homotopy `d h + h d = 1` for `(h c) s = ∑ j, F j (c (j, s))`,
  `∑ j, F j = 1`.
* `cechExact_of_shortExact`, `coboundary_of_cechExact_quot`: the two fragments of the long exact
  sequence of `0 → A₁ → A → B → 0` that are used (diagram chases, no homology objects).
* `cechExact_map_iff`: transport along an injective map.
* `tupleDet`, `cechD_tupleDet_smul`: the alternating cocycle on `N`-tuples of `Fin N`.
-/
public import QHKernels.Spec.GradedCech
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace QHKernels.GradedCech

open QHKernels.Spec

variable {K : Type*} [AddCommGroup K] {J : Type*}

theorem cechD_apply {p : ℕ} (c : (Fin p → J) → K) (t : Fin (p + 1) → J) :
    cechD c t = ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • c (t ∘ i.succAbove) := rfl

theorem cechD_zero {p : ℕ} : cechD (0 : (Fin p → J) → K) = 0 := by
  funext t; simp [cechD_apply]

theorem cechD_add {p : ℕ} (c c' : (Fin p → J) → K) : cechD (c + c') = cechD c + cechD c' := by
  funext t; simp [cechD_apply, Finset.sum_add_distrib]

theorem cechD_sub {p : ℕ} (c c' : (Fin p → J) → K) : cechD (c - c') = cechD c - cechD c' := by
  funext t; simp [cechD_apply, smul_sub]

theorem cechD_map {K' : Type*} [AddCommGroup K'] (φ : K →+ K') {p : ℕ} (c : (Fin p → J) → K) :
    cechD (fun s => φ (c s)) = fun t => φ (cechD c t) := by
  funext t; simp [cechD_apply, map_sum, map_zsmul]

theorem sign_flip {p : ℕ} (i : Fin (p + 2)) (j : Fin (p + 1)) :
    (-1 : ℤ) ^ ((i.succAbove j : ℕ)) * (-1 : ℤ) ^ ((j.predAbove i : ℕ)) =
      -((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ)) := by
  have h : ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) + 1 = i + j ∨
      ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) = i + j + 1 := by
    by_cases hij : j.castSucc < i
    · left
      rw [Fin.succAbove_of_castSucc_lt _ _ hij, Fin.predAbove_of_castSucc_lt _ _ hij]
      have : 0 < (i : ℕ) := by
        have := Fin.lt_def.mp hij
        omega
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    · right
      have hij' : i ≤ j.castSucc := not_lt.mp hij
      rw [Fin.succAbove_of_le_castSucc _ _ hij', Fin.predAbove_of_le_castSucc _ _ hij']
      simp only [Fin.val_succ, Fin.coe_castPred]
      omega
  rw [← pow_add, ← pow_add]
  rcases h with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

theorem cechD_cechD {p : ℕ} (c : (Fin p → J) → K) : cechD (cechD c) = 0 := by
  funext t
  simp only [cechD_apply, Pi.zero_apply, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun ij _ => (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    have hfun : (t ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (t ∘ i.succAbove) ∘ j.succAbove := by
      funext k
      simp only [Function.comp_apply]
      rw [Fin.succAbove_succAbove_succAbove_predAbove]
    simp only [hfun, sign_flip, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ -
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

/-- Exactness of the complex of cochains with values in a family of subgroups `A`: every
cocycle on `(p+1)`-tuples is the differential of a cochain on `p`-tuples. -/
def CechExact (A : ∀ p : ℕ, (Fin p → J) → AddSubgroup K) (p : ℕ) : Prop :=
  ∀ c : (Fin (p + 1) → J) → K, (∀ s, c s ∈ A (p + 1) s) → cechD c = 0 →
    ∃ b : (Fin p → J) → K, (∀ s, b s ∈ A p s) ∧ cechD b = c

/-- The family grows along faces. -/
def FaceMono (A : ∀ p : ℕ, (Fin p → J) → AddSubgroup K) : Prop :=
  ∀ (p : ℕ) (t : Fin (p + 1) → J) (i : Fin (p + 1)), A p (t ∘ i.succAbove) ≤ A (p + 1) t

theorem cechD_mem {A : ∀ p : ℕ, (Fin p → J) → AddSubgroup K} (hA : FaceMono A) {p : ℕ}
    {c : (Fin p → J) → K} (hc : ∀ s, c s ∈ A p s) (t : Fin (p + 1) → J) :
    cechD c t ∈ A (p + 1) t :=
  AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hA p t i (hc _)) _

section Homotopy

variable [Fintype J] (F : J → K →+ K)

/-- The contracting homotopy attached to a family of endomorphisms `F j` with sum the identity:
`(hC F c) s = ∑ j, F j (c (j, s))`. -/
def hC {p : ℕ} (c : (Fin (p + 1) → J) → K) : (Fin p → J) → K :=
  fun s => ∑ j, F j (c (Fin.cons j s))

theorem hC_zero {p : ℕ} : hC F (0 : (Fin (p + 1) → J) → K) = 0 := by
  funext s; simp [hC]

theorem cechD_hC_add (hF : ∀ u, ∑ j, F j u = u) {p : ℕ} (c : (Fin (p + 1) → J) → K) :
    cechD (hC F c) + hC F (cechD c) = c := by
  funext s
  have h0 : ∀ j : J, (Fin.cons j s : Fin (p + 2) → J) ∘ (0 : Fin (p + 2)).succAbove = s := by
    intro j; funext k; simp
  have h1 : ∀ (j : J) (i : Fin (p + 1)),
      (Fin.cons j s : Fin (p + 2) → J) ∘ i.succ.succAbove = Fin.cons j (s ∘ i.succAbove) := by
    intro j i; funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · simp
  simp only [Pi.add_apply, hC, cechD_apply, Fin.sum_univ_succ (n := p + 1), h0, h1, map_add,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, hF]
  simp only [map_neg, map_sum, map_zsmul, Finset.sum_neg_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  abel

end Homotopy

section Chase

variable {K' : Type*} [AddCommGroup K']
  {A₁ A : ∀ p : ℕ, (Fin p → J) → AddSubgroup K} {B : ∀ p : ℕ, (Fin p → J) → AddSubgroup K'}
  {Fm : K →+ K} {π : K →+ K'}

/-- The fragment `H^{p+1}(A₁) → H^{p+1}(A) → H^{p+1}(B) → H^{p+2}(A₁)` of the long exact sequence
of `0 → A₁ → A → B → 0` (`Fm` injective, `B = π(A)`, `ker π ∩ A = Fm(A₁)`), in the form: if the
complexes of `A₁` and `A` are exact at the relevant places, so is that of `B`. -/
theorem cechExact_of_shortExact (hF : Function.Injective Fm)
    (hFA : ∀ (p : ℕ) (s : Fin p → J) (u : K), u ∈ A₁ p s → Fm u ∈ A p s)
    (hπF : ∀ u, π (Fm u) = 0)
    (hB : ∀ (p : ℕ) (s : Fin p → J), B p s = (A p s).map π)
    (hker : ∀ (p : ℕ) (s : Fin p → J) (u : K), u ∈ A p s → π u = 0 → ∃ v ∈ A₁ p s, Fm v = u)
    (hA : FaceMono A) {p : ℕ}
    (h₁ : CechExact A₁ (p + 1)) (h₂ : CechExact A p) : CechExact B p := by
  intro cb hcb hd
  have hlift : ∀ s, ∃ u ∈ A (p + 1) s, π u = cb s := fun s => by
    have := hcb s; rw [hB] at this; exact AddSubgroup.mem_map.mp this
  choose c hc hπ using hlift
  have hπc : (fun s => π (c s)) = cb := funext hπ
  have h1 : ∀ t, π (cechD c t) = 0 := fun t => by
    have := congrFun (cechD_map π c) t
    rw [hπc, hd] at this
    exact this.symm
  choose e he hFe using fun t => hker _ t _ (cechD_mem hA hc t) (h1 t)
  have hFe' : (fun t => Fm (e t)) = cechD c := funext hFe
  have hde : cechD e = 0 := by
    have h2 : (fun t => Fm (cechD e t)) = 0 := by rw [← cechD_map, hFe', cechD_cechD]
    funext t
    exact hF (by simpa using congrFun h2 t)
  obtain ⟨e', he', hde'⟩ := h₁ e he hde
  obtain ⟨b, hb, hdb⟩ := h₂ (c - fun s => Fm (e' s))
    (fun s => AddSubgroup.sub_mem _ (hc s) (hFA _ s _ (he' s)))
    (by rw [cechD_sub, cechD_map, hde', hFe', sub_self])
  refine ⟨fun s => π (b s), fun s => by rw [hB]; exact AddSubgroup.mem_map_of_mem _ (hb s), ?_⟩
  rw [cechD_map, hdb]
  funext s
  simp [hπ, hπF]

/-- The connecting map is injective, in the form: if the complex of `B` is exact at `p`, then a
cocycle `e` of `A₁` whose image `Fm e` is a coboundary in `A` is a coboundary in `A₁`. -/
theorem coboundary_of_cechExact_quot (hF : Function.Injective Fm)
    (hπF : ∀ u, π (Fm u) = 0)
    (hB : ∀ (p : ℕ) (s : Fin p → J), B p s = (A p s).map π)
    (hker : ∀ (p : ℕ) (s : Fin p → J) (u : K), u ∈ A p s → π u = 0 → ∃ v ∈ A₁ p s, Fm v = u)
    (hA : FaceMono A) {p : ℕ} (hEx : CechExact B p)
    (e : (Fin (p + 2) → J) → K) (c : (Fin (p + 1) → J) → K) (hc : ∀ s, c s ∈ A (p + 1) s)
    (hce : cechD c = fun t => Fm (e t)) :
    ∃ e' : (Fin (p + 1) → J) → K, (∀ s, e' s ∈ A₁ (p + 1) s) ∧ cechD e' = e := by
  obtain ⟨bb, hbb, hdbb⟩ := hEx (fun s => π (c s))
    (fun s => by rw [hB]; exact AddSubgroup.mem_map_of_mem _ (hc s))
    (by rw [cechD_map, hce]; funext t; simp [hπF])
  have hlift : ∀ s, ∃ u ∈ A p s, π u = bb s := fun s => by
    have := hbb s; rw [hB] at this; exact AddSubgroup.mem_map.mp this
  choose b hb hπb using hlift
  have hπb' : (fun s => π (b s)) = bb := funext hπb
  have h1 : ∀ s, π (c s - cechD b s) = 0 := fun s => by
    have := congrFun (cechD_map π b) s
    rw [hπb', hdbb] at this
    rw [map_sub, ← this, sub_self]
  choose e' he' hFe' using fun s =>
    hker _ s _ (AddSubgroup.sub_mem _ (hc s) (cechD_mem hA hb s)) (h1 s)
  refine ⟨e', he', ?_⟩
  have h2 : (fun t => Fm (cechD e' t)) = fun t => Fm (e t) := by
    rw [← cechD_map, ← hce]
    have : (fun s => Fm (e' s)) = c - cechD b := funext hFe'
    rw [this, cechD_sub, cechD_cechD, sub_zero]
  funext t
  exact hF (congrFun h2 t)

/-- Transport of exactness along an injective map. -/
theorem cechExact_map_iff (hπ : Function.Injective π)
    (hB : ∀ (p : ℕ) (s : Fin p → J), B p s = (A p s).map π) (p : ℕ) :
    CechExact B p ↔ CechExact A p := by
  constructor
  · intro h c hc hd
    obtain ⟨bb, hbb, hdbb⟩ := h (fun s => π (c s))
      (fun s => by rw [hB]; exact AddSubgroup.mem_map_of_mem _ (hc s))
      (by rw [cechD_map, hd]; funext t; simp)
    have hlift : ∀ s, ∃ u ∈ A p s, π u = bb s := fun s => by
      have := hbb s; rw [hB] at this; exact AddSubgroup.mem_map.mp this
    choose b hb hπb using hlift
    refine ⟨b, hb, ?_⟩
    have hπb' : (fun s => π (b s)) = bb := funext hπb
    funext s
    apply hπ
    have := congrFun (cechD_map π b) s
    rw [hπb', hdbb] at this
    exact this.symm
  · intro h cb hcb hd
    have hlift : ∀ s, ∃ u ∈ A (p + 1) s, π u = cb s := fun s => by
      have := hcb s; rw [hB] at this; exact AddSubgroup.mem_map.mp this
    choose c hc hπc using hlift
    have hπc' : (fun s => π (c s)) = cb := funext hπc
    obtain ⟨b, hb, hdb⟩ := h c hc (by
      funext t
      apply hπ
      have := congrFun (cechD_map π c) t
      rw [hπc', hd] at this
      simpa using this.symm)
    refine ⟨fun s => π (b s), fun s => by rw [hB]; exact AddSubgroup.mem_map_of_mem _ (hb s), ?_⟩
    rw [cechD_map, hdb]
    exact hπc'

end Chase

section Det

/-- The determinant of the matrix with rows the basis vectors `e_{t i}`: the sign of `t` if `t`
is a permutation, `0` otherwise. -/
def tupleDet (N : ℕ) (t : Fin N → Fin N) : ℤ :=
  Matrix.det (Matrix.of fun i j => if t i = j then (1 : ℤ) else 0)

theorem tupleDet_id (N : ℕ) : tupleDet N id = 1 := by
  have : (Matrix.of fun i j : Fin N => if id i = j then (1 : ℤ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [tupleDet, this, Matrix.det_one]

theorem tupleDet_eq_zero {N : ℕ} {t : Fin N → Fin N} {j : Fin N} (hj : j ∉ Set.range t) :
    tupleDet N t = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
  have : t i ≠ j := fun h => hj ⟨i, h⟩
  simp [this]

theorem tupleDet_alternating {N : ℕ} (t : Fin (N + 1) → Fin N) :
    ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * tupleDet N (t ∘ i.succAbove) = 0 := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
    Matrix.of fun i j => Fin.cases 1 (fun j' => if t i = j' then (1 : ℤ) else 0) j
  have h0 : M.det = 0 := by
    obtain ⟨a, b, hab, htab⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by simp)
    refine Matrix.det_zero_of_row_eq hab ?_
    funext j
    simp only [M, Matrix.of_apply, htab]
  rw [← h0, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : M.submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => if (t ∘ i.succAbove) a = b then (1 : ℤ) else 0 := by
    ext a b; simp [M]
  simp [this, tupleDet, M]

/-- The alternating cochain on `N`-tuples of elements of `Fin N` with value `m` at the identity
is a cocycle. -/
theorem cechD_tupleDet_smul {N : ℕ} (m : K) :
    cechD (fun t : Fin N → Fin N => tupleDet N t • m) = 0 := by
  funext t
  simp only [cechD_apply, smul_smul, ← Finset.sum_smul, tupleDet_alternating, zero_smul,
    Pi.zero_apply]

end Det

end QHKernels.GradedCech
