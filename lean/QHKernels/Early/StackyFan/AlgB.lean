module

/-
Early/StackyFan/AlgB.lean — task T045: every well-formed stacky fan becomes smooth after finitely many
root constructions and star subdivisions (Spec.StackyFanAlgB, existence only).

The argument is NOT Bergh's functorial Algorithm B.  It is the "naive" procedure of the
beginning of Bergh, Section 4: take a cone `c` with `mult c > 1`, a non-zero lattice point `x` of
its parallelotope, and the face `σ` carrying `x`; take roots of the rays of `σ` so that the sum
of their vectors becomes a multiple of `x`; then take the star subdivision at `σ`.  Every new
cone has smaller multiplicity than the cone it subdivides, so `Σ_c (#c + 1) ^ mult c` drops.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).
-/
public import QHKernels.Early.StackyFan.Step
public import QHKernels.Early.StackyFan.Box
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

/-! ### Primitive parts -/

theorem toQ_primPart (v : Lat n) : toQ v = (content v : ℚ) • toQ (primPart v) := by
  funext i
  have h : (content v : ℤ) * primPart v i = v i := Int.mul_ediv_cancel' (content_dvd v i)
  have h' : ((content v : ℤ) : ℚ) * (primPart v i : ℚ) = (v i : ℚ) := by exact_mod_cast h
  simpa [toQ] using h'.symm

theorem content_pos {v : Lat n} (hv : v ≠ 0) : 0 < content v := by
  apply Nat.pos_of_ne_zero
  intro h0
  apply hv
  funext i
  have := (Finset.gcd_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  simpa using this

theorem prim_q {c : Finset (Lat n)} (hc : LI c) :
    ∀ ρ ∈ c, toQ (primPart ρ) = (fun ρ => 1 / (content ρ : ℚ)) ρ • toQ ρ := by
  intro ρ hρ
  have hpos : (0 : ℚ) < content ρ := Nat.cast_pos.mpr (content_pos (li_ne_zero hc hρ))
  show toQ (primPart ρ) = (1 / (content ρ : ℚ)) • toQ ρ
  conv_rhs => rw [toQ_primPart ρ]
  rw [smul_smul, one_div, inv_mul_cancel₀ hpos.ne', one_smul]

theorem prim_pos {c : Finset (Lat n)} (hc : LI c) :
    ∀ ρ ∈ c, 0 < (fun ρ => 1 / (content ρ : ℚ)) ρ := by
  intro ρ hρ
  have hpos : (0 : ℚ) < content ρ := Nat.cast_pos.mpr (content_pos (li_ne_zero hc hρ))
  exact one_div_pos.mpr hpos

theorem image_primPart_scaleBy {s : Lat n → ℕ} (hs : ∀ ρ, 0 < s ρ) (c : Finset (Lat n)) :
    (c.image (scaleBy s)).image primPart = c.image primPart := by
  rw [Finset.image_image]
  exact Finset.image_congr fun ρ _ => primPart_nsmul (hs ρ) ρ

/-! ### The multiplicity drops under a star subdivision through a lattice point -/

/-- If the sum `v` of the vectors of `σ ⊆ c` is a positive multiple of a lattice point `x` in
the relative interior of the parallelotope of `σ`, then every cone `(c ∖ {ρ}) ∪ {v}`, `ρ ∈ σ`,
has smaller multiplicity than `c`. -/
theorem star_mult_lt {c σ : Finset (Lat n)} (hc : LI c) (hσ : σ ⊆ c) {ρ : Lat n} (hρ : ρ ∈ σ)
    {x : Lat n} {N : ℕ} (hN : 0 < N) (hv : ∑ τ ∈ σ, τ = N • x) {a : Lat n → ℚ}
    (ha : ∀ u ∈ σ.image primPart, 0 < a u ∧ a u < 1)
    (hx : toQ x = ∑ u ∈ σ.image primPart, a u • toQ u) :
    mult (insert (∑ τ ∈ σ, τ) (c.erase ρ)) < mult c := by
  classical
  have hU : LI (c.image primPart) := resc_li hc (prim_q hc) (prim_pos hc)
  have hinj := resc_injOn hc (prim_q hc) (prim_pos hc)
  have hσU : σ.image primPart ⊆ c.image primPart := Finset.image_subset_image hσ
  have hu₀σ : primPart ρ ∈ σ.image primPart := Finset.mem_image_of_mem _ hρ
  have hu₀ : primPart ρ ∈ c.image primPart := hσU hu₀σ
  have hW : (c.erase ρ).image primPart ⊆ (c.image primPart).erase (primPart ρ) := by
    intro w hw
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hτ)⟩
    exact Finset.ne_of_mem_erase hτ
      (hinj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hτ)) (Finset.mem_coe.mpr (hσ hρ)) h)
  have hx' : toQ x = ∑ u ∈ c.image primPart,
      (if u ∈ σ.image primPart then a u else 0) • toQ u := by
    rw [hx, sum_extend hσU a]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, toQ_zero] at hx'
    have := hU _ hx'.symm _ hu₀
    rw [ite_eq_left hu₀σ] at this
    exact (ha _ hu₀σ).1.ne' this
  have hk : (0 : ℚ) < content x := Nat.cast_pos.mpr (content_pos hx0)
  have hk1 : (1 : ℚ) ≤ content x := by exact_mod_cast content_pos hx0
  have hp : toQ (primPart x) = ∑ u ∈ c.image primPart,
      (1 / (content x : ℚ) * if u ∈ σ.image primPart then a u else 0) • toQ u := by
    have h1 : toQ (primPart x) = (1 / (content x : ℚ)) • toQ x := by
      conv_rhs => rw [toQ_primPart x]
      rw [smul_smul, one_div, inv_mul_cancel₀ hk.ne', one_smul]
    rw [h1, hx', Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [smul_smul]
  have key := box_card_lt hU hu₀ hW hp (by
      rw [ite_eq_left hu₀σ]
      exact mul_pos (one_div_pos.mpr hk) (ha _ hu₀σ).1) hx' (fun u _ => by
      split_ifs with h
      · exact ⟨(ha u h).1.le, (ha u h).2⟩
      · exact ⟨le_refl _, one_pos⟩) (by
      rw [ite_eq_left hu₀σ, one_div]
      exact mul_le_of_le_one_left (ha _ hu₀σ).1.le (inv_le_one_of_one_le₀ hk1))
  rw [mult_eq_ncard, mult_eq_ncard, Finset.image_insert, hv, primPart_nsmul hN]
  exact key

/-! ### The measure -/

/-- The weight of a cone. -/
noncomputable def weight (c : Finset (Lat n)) : ℕ := (c.card + 1) ^ mult c

/-- The measure of a fan: the sum of the weights of its generating cones. -/
noncomputable def Phi (F : StackyFan n) : ℕ := ∑ c ∈ F.cones, weight c

theorem sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    omega

theorem Phi_scaleFan_le (F : StackyFan n) {s : Lat n → ℕ} (hs : ∀ ρ, 0 < s ρ) :
    Phi (scaleFan F s) ≤ Phi F := by
  classical
  unfold Phi scaleFan
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    (Finset.sum_le_sum fun c _ => ?_)
  unfold weight
  have hm : mult (c.image (scaleBy s)) = mult c := by
    rw [mult_eq_ncard, mult_eq_ncard, image_primPart_scaleBy hs]
  rw [hm]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ Finset.card_image_le) _

theorem weight_star_lt {c σ : Finset (Lat n)} (hσ : σ ⊆ c) (hne : σ.Nonempty)
    (hlt : ∀ ρ ∈ σ, mult (insert (∑ τ ∈ σ, τ) (c.erase ρ)) < mult c) :
    ∑ ρ ∈ σ, weight (insert (∑ τ ∈ σ, τ) (c.erase ρ)) < weight c := by
  classical
  obtain ⟨ρ₁, hρ₁⟩ := hne
  obtain ⟨m, hm⟩ : ∃ m, mult c = m + 1 := ⟨mult c - 1, by have := hlt ρ₁ hρ₁; omega⟩
  have hb : ∀ ρ ∈ σ, weight (insert (∑ τ ∈ σ, τ) (c.erase ρ)) ≤ (c.card + 1) ^ m := by
    intro ρ hρ
    unfold weight
    have h1 : (insert (∑ τ ∈ σ, τ) (c.erase ρ)).card ≤ c.card := by
      have := Finset.card_insert_le (∑ τ ∈ σ, τ) (c.erase ρ)
      have h2 := Finset.card_erase_of_mem (hσ hρ)
      have h3 : 0 < c.card := Finset.card_pos.mpr ⟨ρ, hσ hρ⟩
      omega
    have h4 : mult (insert (∑ τ ∈ σ, τ) (c.erase ρ)) ≤ m := by have := hlt ρ hρ; omega
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ h1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) h4)
  have h5 := Finset.sum_le_card_nsmul σ _ _ hb
  have h6 : σ.card ≤ c.card := Finset.card_le_card hσ
  unfold weight at h5 ⊢
  rw [hm, pow_succ]
  have h7 : 0 < (c.card + 1) ^ m := Nat.pow_pos (Nat.succ_pos _)
  rw [smul_eq_mul] at h5
  nlinarith

theorem Phi_star_lt {F : StackyFan n} (hF : F.IsStackyFan) {c₁ σ : Finset (Lat n)}
    (hc₁ : c₁ ∈ F.cones) (hσ : σ ⊆ c₁) (hne : σ.Nonempty) {x : Lat n} {N : ℕ} (hN : 0 < N)
    (hv : ∑ τ ∈ σ, τ = N • x) {a : Lat n → ℚ}
    (ha : ∀ u ∈ σ.image primPart, 0 < a u ∧ a u < 1)
    (hx : toQ x = ∑ u ∈ σ.image primPart, a u • toQ u) :
    Phi (F.star σ) < Phi F := by
  classical
  unfold Phi StackyFan.star
  dsimp only
  have h1 := Finset.sum_union_inter (s₁ := F.cones.filter fun c => ¬ σ ⊆ c)
    (s₂ := (F.cones.filter fun c => σ ⊆ c).biUnion fun c =>
      σ.image fun ρ => insert (∑ τ ∈ σ, τ) (c.erase ρ)) (f := weight)
  have h2 := sum_biUnion_le_nat (F.cones.filter fun c => σ ⊆ c)
    (fun c => σ.image fun ρ => insert (∑ τ ∈ σ, τ) (c.erase ρ)) weight
  have h3 : ∑ c ∈ F.cones.filter fun c => σ ⊆ c,
      ∑ w ∈ σ.image fun ρ => insert (∑ τ ∈ σ, τ) (c.erase ρ), weight w <
      ∑ c ∈ F.cones.filter fun c => σ ⊆ c, weight c := by
    refine Finset.sum_lt_sum_of_nonempty ⟨c₁, Finset.mem_filter.mpr ⟨hc₁, hσ⟩⟩ fun c hc => ?_
    obtain ⟨hc, hσc⟩ := Finset.mem_filter.mp hc
    refine lt_of_le_of_lt (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) ?_
    exact weight_star_lt hσc hne fun ρ hρ => star_mult_lt (wf_li hF hc) hσc hρ hN hv ha hx
  have h4 := Finset.sum_filter_not_add_sum_filter F.cones (fun c => σ ⊆ c) weight
  omega

/-! ### Reaching a rescaled fan by root constructions -/

theorem mem_rays {F : StackyFan n} {ρ : Lat n} : ρ ∈ F.rays ↔ ∃ c ∈ F.cones, ρ ∈ c := by
  unfold StackyFan.rays
  simp

/-- In a well-formed fan a ray carries only one vector. -/
theorem rays_parallel {F : StackyFan n} (hF : F.IsStackyFan) {v : Lat n} {d : ℕ} (hd : 0 < d)
    (hv : v ∈ F.rays) (hw : d • v ∈ F.rays) : d • v = v := by
  classical
  obtain ⟨c₁, h₁, hv₁⟩ := mem_rays.mp hv
  obtain ⟨c₂, h₂, hw₂⟩ := mem_rays.mp hw
  have hdq : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have e : ∑ τ ∈ c₁, (if τ = v then (d : ℚ) else 0) • toQ τ =
      ∑ τ ∈ c₂, (if τ = d • v then (1 : ℚ) else 0) • toQ τ := by
    rw [sum_single_coef hv₁, sum_single_coef hw₂, one_smul, toQ_nsmul]
  obtain ⟨hz, _⟩ := wf_agree hF h₁ h₂ (fun τ _ => by split_ifs <;> positivity)
    (fun τ _ => by split_ifs <;> positivity) e
  have hv₂ : v ∈ c₂ := by
    by_contra h
    have := hz v hv₁ h
    rw [ite_eq_left rfl] at this
    exact hdq.ne' this
  refine li_parallel (wf_li hF h₂) hw₂ hv₂ (p := 1) (q := d) one_ne_zero ?_
  rw [one_smul, toQ_nsmul]

theorem scaleFan_one (F : StackyFan n) {s : Lat n → ℕ} (hs : ∀ τ, s τ = 1) : scaleFan F s = F := by
  classical
  have h : scaleBy s = id := by
    funext ρ
    simp [scaleBy, hs]
  unfold scaleFan
  rw [h]
  simp

theorem reach_scale : ∀ (T : Finset (Lat n)) (F : StackyFan n) (s : Lat n → ℕ),
    F.IsStackyFan → T ⊆ F.rays → (∀ τ, 0 < s τ) → (∀ τ, τ ∉ T → s τ = 1) →
    Relation.ReflTransGen StackyFan.Step F (scaleFan F s) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro F s _ _ _ h1
    rw [scaleFan_one F fun τ => h1 τ (Finset.notMem_empty τ)]
  | insert ρ₀ T' hρ₀ ih =>
    intro F s hF hT hs h1
    have hρ₀F : ρ₀ ∈ F.rays := hT (Finset.mem_insert_self ρ₀ T')
    have hstep : StackyFan.Step F (F.root ρ₀ (s ρ₀)) := Or.inr ⟨ρ₀, hρ₀F, s ρ₀, hs ρ₀, rfl⟩
    have hF₁ := (root_wf hF ρ₀ (hs ρ₀)).1
    have hT' : T' ⊆ (F.root ρ₀ (s ρ₀)).rays := by
      intro τ hτ
      obtain ⟨c, hc, hτc⟩ := mem_rays.mp (hT (Finset.mem_insert_of_mem hτ))
      refine mem_rays.mpr ⟨c.image (scaleRay ρ₀ (s ρ₀)), Finset.mem_image_of_mem _ hc, ?_⟩
      have hne : τ ≠ ρ₀ := fun h => hρ₀ (h ▸ hτ)
      have : scaleRay ρ₀ (s ρ₀) τ = τ := by
        unfold scaleRay
        rw [ite_eq_right hne]
      rw [← this]
      exact Finset.mem_image_of_mem _ hτc
    have hrest := ih (F.root ρ₀ (s ρ₀)) (fun τ => if τ ∈ T' then s τ else 1) hF₁ hT'
      (fun τ => by split_ifs <;> simp [hs τ]) (fun τ hτ => by rw [ite_eq_right hτ])
    have heq : scaleFan (F.root ρ₀ (s ρ₀)) (fun τ => if τ ∈ T' then s τ else 1) =
        scaleFan F s := by
      unfold scaleFan StackyFan.root
      congr 1
      rw [Finset.image_image]
      refine Finset.image_congr fun c hc => ?_
      show (c.image (scaleRay ρ₀ (s ρ₀))).image _ = c.image (scaleBy s)
      rw [Finset.image_image]
      refine Finset.image_congr fun ρ hρ => ?_
      show scaleBy _ (scaleRay ρ₀ (s ρ₀) ρ) = scaleBy s ρ
      unfold scaleBy scaleRay
      by_cases h : ρ = ρ₀
      · subst h
        rw [ite_eq_left rfl]
        have hnot : s ρ • ρ ∉ T' := by
          intro hmem
          have := rays_parallel hF (hs ρ) hρ₀F (hT (Finset.mem_insert_of_mem hmem))
          rw [this] at hmem
          exact hρ₀ hmem
        dsimp only
        rw [ite_eq_right hnot, one_smul]
      · rw [ite_eq_right h]
        dsimp only
        by_cases hρT : ρ ∈ T'
        · rw [ite_eq_left hρT]
        · rw [ite_eq_right hρT, h1 ρ fun hm => (Finset.mem_insert.mp hm).elim h hρT]
    rw [← heq]
    exact Relation.ReflTransGen.head hstep hrest

theorem steps_wf {F F' : StackyFan n} (h : Relation.ReflTransGen StackyFan.Step F F')
    (hF : F.IsStackyFan) : F'.IsStackyFan := by
  induction h with
  | refl => exact hF
  | tail _ hstep ih => exact (stackyFan4 n _ _ ih hstep).1

/-! ### Choosing the roots -/

/-- Positive integers `s τ` and `N` with `s τ · content τ = N · lam τ` for `τ ∈ σ₀`. -/
theorem exists_scaling (σ₀ : Finset (Lat n)) (lam : Lat n → ℚ) (hlam : ∀ τ ∈ σ₀, 0 < lam τ)
    (h0 : ∀ τ ∈ σ₀, τ ≠ 0) :
    ∃ (s : Lat n → ℕ) (N : ℕ), (∀ τ, 0 < s τ) ∧ (∀ τ, τ ∉ σ₀ → s τ = 1) ∧ 0 < N ∧
      ∀ τ ∈ σ₀, (s τ : ℚ) * (content τ : ℚ) = (N : ℚ) * lam τ := by
  classical
  refine ⟨fun τ => if τ ∈ σ₀ then (∏ τ' ∈ σ₀.erase τ, content τ') *
      ((lam τ).num.toNat * ∏ τ' ∈ σ₀.erase τ, (lam τ').den) else 1,
    (∏ τ' ∈ σ₀, content τ') * ∏ τ' ∈ σ₀, (lam τ').den, fun τ => ?_, fun τ hτ => ?_, ?_,
    fun τ hτ => ?_⟩
  · dsimp only
    split_ifs with hτ
    · have hnum : 0 < (lam τ).num := Rat.num_pos.mpr (hlam τ hτ)
      refine Nat.mul_pos (Finset.prod_pos fun τ' h => content_pos (h0 τ' (Finset.mem_of_mem_erase h)))
        (Nat.mul_pos (by omega) (Finset.prod_pos fun τ' _ => (lam τ').den_pos))
    · exact one_pos
  · dsimp only
    rw [ite_eq_right hτ]
  · exact Nat.mul_pos (Finset.prod_pos fun τ' h => content_pos (h0 τ' h))
      (Finset.prod_pos fun τ' _ => (lam τ').den_pos)
  · dsimp only
    rw [ite_eq_left hτ]
    have hnum : 0 < (lam τ).num := Rat.num_pos.mpr (hlam τ hτ)
    have hL := congrArg (Nat.cast : ℕ → ℚ) (Finset.prod_erase_mul σ₀ (fun τ' => content τ') hτ)
    have hD := congrArg (Nat.cast : ℕ → ℚ)
      (Finset.mul_prod_erase σ₀ (fun τ' => (lam τ').den) hτ)
    have hn1 : ((lam τ).num.toNat : ℚ) = ((lam τ).num : ℚ) := by
      have := Int.toNat_of_nonneg hnum.le
      exact_mod_cast this
    have hn2 : lam τ * ((lam τ).den : ℚ) = ((lam τ).num : ℚ) := Rat.mul_den_eq_num _
    push_cast at hL hD ⊢
    rw [hn1]
    linear_combination ((lam τ).num * ∏ τ' ∈ σ₀.erase τ, ((lam τ').den : ℚ)) * hL -
      ((∏ τ' ∈ σ₀, (content τ' : ℚ)) * ∏ τ' ∈ σ₀.erase τ, ((lam τ').den : ℚ)) * hn2 +
      ((∏ τ' ∈ σ₀, (content τ' : ℚ)) * lam τ) * hD

/-- From a cone of multiplicity `≠ 1`: after root constructions there is a face whose sum of
vectors is a positive multiple of a lattice point in the relative interior of its
parallelotope. -/
theorem exists_prep {F : StackyFan n} (hF : F.IsStackyFan) {c : Finset (Lat n)}
    (hc : c ∈ F.cones) (hm : mult c ≠ 1) :
    ∃ F₁ : StackyFan n, Relation.ReflTransGen StackyFan.Step F F₁ ∧ F₁.IsStackyFan ∧
      Phi F₁ ≤ Phi F ∧ ∃ c₁ ∈ F₁.cones, ∃ σ : Finset (Lat n), σ ⊆ c₁ ∧ σ.Nonempty ∧
      ∃ (x : Lat n) (N : ℕ) (a : Lat n → ℚ), 0 < N ∧ ∑ τ ∈ σ, τ = N • x ∧
        (∀ u ∈ σ.image primPart, 0 < a u ∧ a u < 1) ∧
        toQ x = ∑ u ∈ σ.image primPart, a u • toQ u := by
  classical
  have hcl : LI c := wf_li hF hc
  obtain ⟨x, hxbox, hx0⟩ : ∃ x ∈ boxPoints c, x ≠ 0 := by
    by_contra h
    exact hm (mult_eq_one_of_forall fun x hx => by
      by_contra hx0
      exact h ⟨x, hx, hx0⟩)
  obtain ⟨a, ha, hx⟩ := hxbox
  let σ₀ : Finset (Lat n) := c.filter fun τ => a (primPart τ) ≠ 0
  have hσ₀c : σ₀ ⊆ c := Finset.filter_subset _ _
  have hσ₀l : LI σ₀ := li_subset hcl hσ₀c
  have hpos : ∀ τ ∈ σ₀, 0 < a (primPart τ) := by
    intro τ hτ
    obtain ⟨hτc, hne⟩ := Finset.mem_filter.mp hτ
    exact lt_of_le_of_ne (ha _ (Finset.mem_image_of_mem _ hτc)).1 (Ne.symm hne)
  have hx' : toQ x = ∑ u ∈ σ₀.image primPart, a u • toQ u := by
    rw [hx]
    symm
    apply Finset.sum_subset (Finset.image_subset_image hσ₀c)
    intro u hu hu'
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
    have : a (primPart τ) = 0 := by
      by_contra hne
      exact hu' (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hτ, hne⟩))
    rw [this, zero_smul]
  have hne : σ₀.Nonempty := by
    refine Finset.nonempty_of_ne_empty fun he => ?_
    rw [he, Finset.image_empty, Finset.sum_empty] at hx'
    exact hx0 (toQ_eq_zero hx')
  obtain ⟨s, N, hs, hs1, hN, hsN⟩ := exists_scaling σ₀ (fun τ => a (primPart τ)) hpos
    fun τ hτ => li_ne_zero hσ₀l hτ
  have hsq : ∀ c' : Finset (Lat n), ∀ ρ ∈ c', toQ (scaleBy s ρ) = (fun ρ => (s ρ : ℚ)) ρ • toQ ρ :=
    fun c' ρ _ => toQ_scaleBy s ρ
  have hspos : ∀ c' : Finset (Lat n), ∀ ρ ∈ c', 0 < (fun ρ => (s ρ : ℚ)) ρ :=
    fun c' ρ _ => Nat.cast_pos.mpr (hs ρ)
  have hσ₀rays : σ₀ ⊆ F.rays := fun τ hτ => mem_rays.mpr ⟨c, hc, hσ₀c hτ⟩
  refine ⟨scaleFan F s, reach_scale σ₀ F s hF hσ₀rays hs hs1, (scaleFan_wf hF hs).1,
    Phi_scaleFan_le F hs, c.image (scaleBy s), Finset.mem_image_of_mem _ hc,
    σ₀.image (scaleBy s), Finset.image_subset_image hσ₀c, hne.image _, x, N, a, hN, ?_, ?_, ?_⟩
  · rw [Finset.sum_image (resc_injOn hσ₀l (hsq σ₀) (hspos σ₀))]
    apply toQ_injective
    rw [toQ_sum, toQ_nsmul, hx',
      Finset.sum_image (resc_injOn hσ₀l (prim_q hσ₀l) (prim_pos hσ₀l)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [toQ_scaleBy, toQ_primPart τ, smul_smul, smul_smul, hsN τ hτ]
  · rw [image_primPart_scaleBy hs]
    intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨hpos τ hτ, (ha _ (Finset.mem_image_of_mem _ (hσ₀c hτ))).2⟩
  · rw [image_primPart_scaleBy hs]
    exact hx'

/-- Task T045. -/
theorem stackyFanAlgB : Spec.StackyFanAlgB := by
  intro n F hF
  induction hk : Phi F using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    by_cases hs : F.Smooth
    · exact ⟨F, Relation.ReflTransGen.refl, hF, hs⟩
    · have : ∃ c ∈ F.cones, mult c ≠ 1 := by
        by_contra h
        exact hs fun c hc => by
          by_contra hne
          exact h ⟨c, hc, hne⟩
      obtain ⟨c, hc, hm⟩ := this
      obtain ⟨F₁, hreach, hF₁, hle, c₁, hc₁, σ, hσ, hne, x, N, a, hN, hv, ha, hx⟩ :=
        exists_prep hF hc hm
      have hlt := Phi_star_lt hF₁ hc₁ hσ hne hN hv ha hx
      obtain ⟨F', h', hF', hsm⟩ := ih (Phi (F₁.star σ)) (by omega) (F₁.star σ)
        (star_wf hF₁ hne).1 rfl
      exact ⟨F', hreach.trans (Relation.ReflTransGen.head
        (Or.inl ⟨σ, hne, ⟨c₁, hc₁, hσ⟩, rfl⟩) h'), hF', hsm⟩

end QHKernels

end
