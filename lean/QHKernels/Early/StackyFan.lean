module

/-
Early/StackyFan.lean — proofs of some propositions in Spec/StackyFan.lean (task T008).

STATUS 2026-12-09: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.
Proof drafts here: StackyFan1, StackyFan2, StackyFan3.  StackyFan4 is in Early/StackyFan/Step.lean and
StackyFanAlgB in Early/StackyFan/AlgB.lean (2026-12-10, compile locally, draft).  The theorem registered
for StackyFanAlgA in `lean/targets.txt` is `QHKernels.stackyFanAlgA`.
-/
public import QHKernels.Spec.StackyFan
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QHKernels

open Spec

variable {n : ℕ}

theorem content_nsmul (d : ℕ) (v : Lat n) : content (d • v) = d * content v := by
  unfold content
  have : (fun i => ((d • v) i).natAbs) = fun i => d * (v i).natAbs := by
    funext i
    simp [Int.natAbs_mul]
  rw [this, Finset.gcd_mul_left]
  simp

theorem primPart_nsmul {d : ℕ} (hd : 0 < d) (v : Lat n) : primPart (d • v) = primPart v := by
  funext i
  unfold primPart
  rw [content_nsmul]
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hd)

theorem primPart_scaleRay {d : ℕ} (hd : 0 < d) (ρ₀ ρ : Lat n) :
    primPart (scaleRay ρ₀ d ρ) = primPart ρ := by
  unfold scaleRay
  split_ifs
  · exact primPart_nsmul hd ρ
  · rfl

theorem stackyFan1 : Spec.StackyFan1 := by
  intro n σ ρ₀ d hd
  have h : (σ.image (scaleRay ρ₀ d)).image primPart = σ.image primPart := by
    rw [Finset.image_image]
    exact Finset.image_congr fun ρ _ => primPart_scaleRay hd ρ₀ ρ
  unfold mult boxPoints
  rw [h]

theorem toQ_injective : Function.Injective (toQ : Lat n → Fin n → ℚ) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [toQ] at this
  exact_mod_cast this

theorem zero_mem_boxPoints (σ : Finset (Lat n)) : (0 : Lat n) ∈ boxPoints σ := by
  refine ⟨fun _ => 0, fun _ _ => ⟨le_refl _, by norm_num⟩, ?_⟩
  simp only [zero_smul, Finset.sum_const_zero]
  funext i
  simp [toQ]

theorem mult_eq_one_of_forall {σ : Finset (Lat n)} (h : ∀ x ∈ boxPoints σ, x = 0) :
    mult σ = 1 := by
  unfold mult
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext ((h x.1 x.2).trans (h y.1 y.2).symm)⟩,
    ⟨⟨0, zero_mem_boxPoints σ⟩⟩⟩

theorem eq_zero_of_mem_boxPoints_of_mult {σ : Finset (Lat n)} (h : mult σ = 1) {x : Lat n}
    (hx : x ∈ boxPoints σ) : x = 0 := by
  unfold mult at h
  rw [Nat.card_eq_one_iff_unique] at h
  have := h.1.elim ⟨x, hx⟩ ⟨0, zero_mem_boxPoints σ⟩
  exact congrArg Subtype.val this

theorem boxPoints_mono {τ σ : Finset (Lat n)} (h : τ ⊆ σ) : boxPoints τ ⊆ boxPoints σ := by
  classical
  rintro x ⟨a, ha, hx⟩
  have hsub : τ.image primPart ⊆ σ.image primPart := Finset.image_subset_image h
  refine ⟨fun u => if u ∈ τ.image primPart then a u else 0, fun u _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hu
    · exact ha u hu
    · exact ⟨le_refl _, by norm_num⟩
  · rw [hx]
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun u hu => by dsimp only; rw [ite_eq_left hu]
    · intro u _ hu
      dsimp only
      rw [ite_eq_right hu, zero_smul]

theorem stackyFan3 : Spec.StackyFan3 := by
  intro n F
  constructor
  · intro h c hc
    have key : ∀ (k : ℕ) (σ : Finset (Lat n)), σ.card = k → σ ⊆ c → mult σ = 1 := by
      intro k
      induction k with
      | zero =>
        intro σ hσ _
        rw [Finset.card_eq_zero] at hσ
        subst hσ
        apply mult_eq_one_of_forall
        rintro x ⟨a, _, hx⟩
        apply toQ_injective
        rw [hx]
        simp only [Finset.image_empty, Finset.sum_empty]
        funext i
        simp [toQ]
      | succ k ih =>
        intro σ hσ hσc
        have hne : σ.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨ρ, hρ, hind⟩ := h c hc σ hσc hne
        unfold Independent at hind
        rw [← hind]
        apply ih
        · rw [Finset.card_erase_of_mem hρ, hσ]; rfl
        · exact (Finset.erase_subset ρ σ).trans hσc
    exact key c.card c rfl (Finset.Subset.refl c)
  · intro h c hc σ hσc hne
    obtain ⟨ρ, hρ⟩ := hne
    refine ⟨ρ, hρ, ?_⟩
    have h1 : ∀ τ : Finset (Lat n), τ ⊆ c → mult τ = 1 := fun τ hτ =>
      mult_eq_one_of_forall fun x hx =>
        eq_zero_of_mem_boxPoints_of_mult (h c hc) (boxPoints_mono hτ hx)
    unfold Independent
    rw [h1 σ hσc, h1 _ ((Finset.erase_subset ρ σ).trans hσc)]

theorem toQ_zero : toQ (0 : Lat n) = 0 := by
  funext i
  simp [toQ]

theorem content_dvd (v : Lat n) (i : Fin n) : (content v : ℤ) ∣ v i :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

theorem stackyFan2 : Spec.StackyFan2 := by
  intro n
  refine ⟨?_, fun v hv => ?_⟩
  · apply mult_eq_one_of_forall
    rintro x ⟨a, _, hx⟩
    apply toQ_injective
    rw [hx, toQ_zero]
    simp
  · apply mult_eq_one_of_forall
    rintro x ⟨a, ha, hx⟩
    rw [Finset.image_singleton, Finset.sum_singleton] at hx
    have ha' := ha (primPart v) (by simp)
    generalize a (primPart v) = q at hx ha'
    have hc : content v ≠ 0 := by
      intro h0
      apply hv
      funext i
      have := (Finset.gcd_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      simpa using this
    have hdvd : ∀ i, q.den ∣ (primPart v i).natAbs := by
      intro i
      have e : (x i : ℚ) = q * (primPart v i : ℚ) := by
        have := congrFun hx i
        simpa [toQ] using this
      have e2 : x i * (q.den : ℤ) = q.num * primPart v i := by
        have h3 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
        have : ((x i * (q.den : ℤ) : ℤ) : ℚ) = ((q.num * primPart v i : ℤ) : ℚ) := by
          push_cast
          rw [e, h3]
          ring
        exact_mod_cast this
      have h4 : q.den ∣ (primPart v i).natAbs * q.num.natAbs := by
        rw [← Int.natAbs_mul, mul_comm, ← e2, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left _ _
      exact Nat.Coprime.dvd_of_dvd_mul_right q.reduced.symm h4
    have h5 : q.den * content v ∣ content v := by
      refine dvd_trans (dvd_of_eq rfl) (Finset.dvd_gcd (s := Finset.univ)
        (f := fun i => (v i).natAbs) fun i _ => ?_)
      have h7 : (v i).natAbs = content v * (primPart v i).natAbs := by
        have h8 : (content v : ℤ) * primPart v i = v i :=
          Int.mul_ediv_cancel' (content_dvd v i)
        conv_lhs => rw [← h8]
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h7, mul_comm]
      exact mul_dvd_mul_left _ (hdvd i)
    have h6 := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h5
    have hpos := q.den_pos
    have hden : q.den = 1 := by
      have hcp := Nat.pos_of_ne_zero hc
      nlinarith
    have hq : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hden
    have hnum : q.num = 0 := by
      have h1 : (0 : ℚ) ≤ (q.num : ℚ) := by rw [hq]; exact ha'.1
      have h2 : (q.num : ℚ) < 1 := by rw [hq]; exact ha'.2
      have h1' : (0 : ℤ) ≤ q.num := by exact_mod_cast h1
      have h2' : q.num < 1 := by exact_mod_cast h2
      omega
    have hq0 : q = 0 := by rw [← hq, hnum]; simp
    apply toQ_injective
    rw [hx, hq0, zero_smul, toQ_zero]

end QHKernels

end
