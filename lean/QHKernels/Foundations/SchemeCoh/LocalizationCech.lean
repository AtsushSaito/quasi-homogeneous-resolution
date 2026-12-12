module

/-
Foundations/SchemeCoh/LocalizationCech.lean — work package A5 of lean/PLAN-rationality.md: exactness of the
localisation Čech complex `0 → M → ∏ M_{fᵢ} → ∏ M_{fᵢfⱼ} → …` for finitely many `fᵢ` generating
the unit ideal.  Pure algebra, no sheaves.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Proof: for a cocycle `c` and each index `k`, the cochain `s ↦ c (k, s)` can be divided by a power
of `f k` (`can_surj`), which gives `e_k` with `d e_k = f k ^ n • c` up to `f k`-torsion
(`can_inj`); a partition of unity `1 = ∑ u k * f k ^ (n + m)` glues the `e_k`.
-/
public import QHKernels.Spec.SchemeCoh
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec

universe u v w x

section Loc

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {N₁ : Type x} [AddCommGroup N₁] [Module R N₁] {N₂ : Type x} [AddCommGroup N₂] [Module R N₂]

/-- A power of `a` acts injectively on a localisation at the powers of `a`. -/
theorem eq_zero_of_pow_smul (a : R) (ℓ : M →ₗ[R] N₁) [IsLocalizedModule (Submonoid.powers a) ℓ]
    (e : ℕ) {z : N₁} (h : a ^ e • z = 0) : z = 0 := by
  have hu := IsLocalizedModule.map_units ℓ (⟨a ^ e, e, rfl⟩ : Submonoid.powers a)
  have hb : Function.Bijective (algebraMap R (Module.End R N₁) (a ^ e)) :=
    (Module.End.isUnit_iff _).1 hu
  apply hb.injective
  rw [Module.algebraMap_end_apply, h, map_zero]

/-- Division by a power of `a` in a localisation at the powers of `a`. -/
theorem exists_pow_smul_eq (a : R) (ℓ : M →ₗ[R] N₁) [IsLocalizedModule (Submonoid.powers a) ℓ]
    (e : ℕ) (y : N₁) : ∃ x : N₁, a ^ e • x = y := by
  have hu := IsLocalizedModule.map_units ℓ (⟨a ^ e, e, rfl⟩ : Submonoid.powers a)
  have hb : Function.Bijective (algebraMap R (Module.End R N₁) (a ^ e)) :=
    (Module.End.isUnit_iff _).1 hu
  obtain ⟨x, hx⟩ := hb.surjective y
  exact ⟨x, by rwa [Module.algebraMap_end_apply] at hx⟩

/-- Every element of a localisation at the powers of `a` is a fraction. -/
theorem exists_pow_smul_eq_map (a : R) (ℓ : M →ₗ[R] N₁)
    [IsLocalizedModule (Submonoid.powers a) ℓ] (y : N₁) : ∃ (e : ℕ) (m : M), a ^ e • y = ℓ m := by
  obtain ⟨⟨m, ⟨_, e, rfl⟩⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers a) ℓ y
  exact ⟨e, m, h⟩

/-- A compatible map from the localisation at `a` to the localisation at `g * a` is surjective
up to powers of `g`. -/
theorem loc_surj (a g : R) (ℓ₁ : M →ₗ[R] N₁) (ℓ₂ : M →ₗ[R] N₂)
    [IsLocalizedModule (Submonoid.powers a) ℓ₁] [IsLocalizedModule (Submonoid.powers (g * a)) ℓ₂]
    (ρ : N₁ →ₗ[R] N₂) (hρ : ρ ∘ₗ ℓ₁ = ℓ₂) (y : N₂) :
    ∃ e : ℕ, ∀ n, e ≤ n → ∃ x : N₁, ρ x = g ^ n • y := by
  obtain ⟨e, m, hm⟩ := exists_pow_smul_eq_map (g * a) ℓ₂ y
  obtain ⟨x, hx⟩ := exists_pow_smul_eq a ℓ₁ e (ℓ₁ m)
  have h1 : ρ x = g ^ e • y := by
    have h2 : (g * a) ^ e • (ρ x - g ^ e • y) = 0 := by
      have h3 : (g * a) ^ e • ρ x = g ^ e • ℓ₂ m := by
        rw [mul_pow, mul_smul, ← map_smul, hx, ← LinearMap.comp_apply, hρ]
      rw [smul_sub, h3, ← hm, smul_comm, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_smul (g * a) ℓ₂ e h2)
  refine ⟨e, fun n hn => ⟨g ^ (n - e) • x, ?_⟩⟩
  rw [map_smul, h1, smul_smul, ← pow_add, Nat.sub_add_cancel hn]

/-- A compatible map from the localisation at `a` to the localisation at `g * a` is injective
up to powers of `g`. -/
theorem loc_inj (a g : R) (ℓ₁ : M →ₗ[R] N₁) (ℓ₂ : M →ₗ[R] N₂)
    [IsLocalizedModule (Submonoid.powers a) ℓ₁] [IsLocalizedModule (Submonoid.powers (g * a)) ℓ₂]
    (ρ : N₁ →ₗ[R] N₂) (hρ : ρ ∘ₗ ℓ₁ = ℓ₂) (x : N₁) (hx : ρ x = 0) :
    ∃ d : ℕ, ∀ n, d ≤ n → g ^ n • x = 0 := by
  obtain ⟨e, m, hm⟩ := exists_pow_smul_eq_map a ℓ₁ x
  have h2 : ℓ₂ m = 0 := by rw [← hρ, LinearMap.comp_apply, ← hm, map_smul, hx, smul_zero]
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g * a)) ℓ₂).1 h2
  have hd' : (g * a) ^ d • m = 0 := hd
  have h3 : g ^ d • x = 0 := by
    apply eq_zero_of_pow_smul a ℓ₁ (d + e)
    calc a ^ (d + e) • g ^ d • x = (g * a) ^ d • a ^ e • x := by
          simp only [smul_smul]; congr 1; ring
      _ = 0 := by rw [hm, ← map_smul, hd', map_zero]
  refine ⟨d, fun n hn => ?_⟩
  rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, h3, smul_zero]

end Loc

section System

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {ι : Type w}
  (f : ι → R) (N : ∀ p : ℕ, (Fin p → ι) → Type x) [∀ p s, AddCommGroup (N p s)]
  [∀ p s, Module R (N p s)] (ℓ : ∀ p s, M →ₗ[R] N p s)
  [hloc : ∀ p s, IsLocalizedModule (Submonoid.powers (∏ k, f (s k))) (ℓ p s)]

include hloc in
theorem isUnit_of_dvd {p q : ℕ} (s : Fin p → ι) (t : Fin q → ι)
    (h : (∏ k, f (s k)) ∣ ∏ k, f (t k)) (y : Submonoid.powers (∏ k, f (s k))) :
    IsUnit (algebraMap R (Module.End R (N q t)) y) := by
  obtain ⟨_, e, rfl⟩ := y
  obtain ⟨c, hc⟩ := h
  have hu := IsLocalizedModule.map_units (ℓ q t)
    (⟨(∏ k, f (t k)) ^ e, e, rfl⟩ : Submonoid.powers (∏ k, f (t k)))
  simp only at hu
  rw [hc, mul_pow, map_mul] at hu
  exact ((Commute.isUnit_mul_iff (Algebra.commutes _ _)).1 hu).1

/-- The canonical map between two members of the system, when the denominators divide. -/
noncomputable def can {p q : ℕ} (s : Fin p → ι) (t : Fin q → ι)
    (h : (∏ k, f (s k)) ∣ ∏ k, f (t k)) : N p s →ₗ[R] N q t :=
  IsLocalizedModule.lift (Submonoid.powers (∏ k, f (s k))) (ℓ p s) (ℓ q t)
    (isUnit_of_dvd f N ℓ s t h)

theorem can_comp {p q : ℕ} (s : Fin p → ι) (t : Fin q → ι) (h : (∏ k, f (s k)) ∣ ∏ k, f (t k)) :
    can f N ℓ s t h ∘ₗ ℓ p s = ℓ q t :=
  IsLocalizedModule.lift_comp _ _ _ _

theorem can_unique {p q : ℕ} (s : Fin p → ι) (t : Fin q → ι) (h : (∏ k, f (s k)) ∣ ∏ k, f (t k))
    (φ : N p s →ₗ[R] N q t) (hφ : φ ∘ₗ ℓ p s = ℓ q t) : φ = can f N ℓ s t h :=
  IsLocalizedModule.ext (Submonoid.powers (∏ k, f (s k))) (ℓ p s) (isUnit_of_dvd f N ℓ s t h)
    (hφ.trans (can_comp f N ℓ s t h).symm)

theorem can_can {p q q' : ℕ} (s : Fin p → ι) (t : Fin q → ι) (v : Fin q' → ι)
    (h₁ : (∏ k, f (s k)) ∣ ∏ k, f (t k)) (h₂ : (∏ k, f (t k)) ∣ ∏ k, f (v k))
    (h₃ : (∏ k, f (s k)) ∣ ∏ k, f (v k)) (y : N p s) :
    can f N ℓ t v h₂ (can f N ℓ s t h₁ y) = can f N ℓ s v h₃ y := by
  have := can_unique f N ℓ s v h₃ (can f N ℓ t v h₂ ∘ₗ can f N ℓ s t h₁)
    (by rw [LinearMap.comp_assoc, can_comp, can_comp])
  exact LinearMap.congr_fun this y

theorem can_congr {p q : ℕ} {s s' : Fin p → ι} (t : Fin q → ι) (c : ∀ s, N p s) (e : s = s')
    (h : (∏ k, f (s k)) ∣ ∏ k, f (t k)) (h' : (∏ k, f (s' k)) ∣ ∏ k, f (t k)) :
    can f N ℓ s t h (c s) = can f N ℓ s' t h' (c s') := by
  subst e; rfl

omit [∀ p s, AddCommGroup (N p s)] [∀ p s, Module R (N p s)] hloc in
theorem prod_cons {p : ℕ} (k : ι) (s : Fin p → ι) :
    ∏ a, f ((Fin.cons k s : Fin (p + 1) → ι) a) = f k * ∏ a, f (s a) := by
  rw [Fin.prod_univ_succ]; simp

omit [∀ p s, AddCommGroup (N p s)] [∀ p s, Module R (N p s)] hloc in
theorem dvd_cons {p : ℕ} (k : ι) (s : Fin p → ι) :
    (∏ a, f (s a)) ∣ ∏ a, f ((Fin.cons k s : Fin (p + 1) → ι) a) :=
  ⟨f k, by rw [prod_cons, mul_comm]⟩

omit [∀ p s, AddCommGroup (N p s)] [∀ p s, Module R (N p s)] hloc in
theorem dvd_face {p : ℕ} (t : Fin (p + 1) → ι) (j : Fin (p + 1)) :
    (∏ a, f ((t ∘ j.succAbove) a)) ∣ ∏ a, f (t a) :=
  ⟨f (t j), by rw [Fin.prod_univ_succAbove _ j, mul_comm]; rfl⟩

omit [∀ p s, AddCommGroup (N p s)] [∀ p s, Module R (N p s)] hloc in
theorem cons_comp_zero {p : ℕ} (k : ι) (t : Fin p → ι) :
    (Fin.cons k t : Fin (p + 1) → ι) ∘ (0 : Fin (p + 1)).succAbove = t := by
  funext a; simp

omit [∀ p s, AddCommGroup (N p s)] [∀ p s, Module R (N p s)] hloc in
theorem cons_comp_succ {p : ℕ} (k : ι) (t : Fin (p + 1) → ι) (i : Fin (p + 1)) :
    (Fin.cons k t : Fin (p + 2) → ι) ∘ i.succ.succAbove = Fin.cons k (t ∘ i.succAbove) := by
  funext a
  cases a using Fin.cases with
  | zero => simp
  | succ a => simp

theorem can_cons_surj {p : ℕ} (k : ι) (s : Fin p → ι) (y : N (p + 1) (Fin.cons k s)) :
    ∃ e : ℕ, ∀ n, e ≤ n → ∃ z : N p s,
      can f N ℓ s (Fin.cons k s) (dvd_cons f k s) z = f k ^ n • y := by
  have : IsLocalizedModule (Submonoid.powers (f k * ∏ a, f (s a))) (ℓ (p + 1) (Fin.cons k s)) :=
    prod_cons f k s ▸ hloc (p + 1) (Fin.cons k s)
  exact loc_surj (∏ a, f (s a)) (f k) (ℓ p s) (ℓ (p + 1) (Fin.cons k s)) _ (can_comp f N ℓ _ _ _) y

theorem can_cons_inj {p : ℕ} (k : ι) (s : Fin p → ι) (z : N p s)
    (hz : can f N ℓ s (Fin.cons k s) (dvd_cons f k s) z = 0) :
    ∃ d : ℕ, ∀ n, d ≤ n → f k ^ n • z = 0 := by
  have : IsLocalizedModule (Submonoid.powers (f k * ∏ a, f (s a))) (ℓ (p + 1) (Fin.cons k s)) :=
    prod_cons f k s ▸ hloc (p + 1) (Fin.cons k s)
  exact loc_inj (∏ a, f (s a)) (f k) (ℓ p s) (ℓ (p + 1) (Fin.cons k s)) _ (can_comp f N ℓ _ _ _)
    z hz

end System

section Main

variable {R : Type u} [CommRing R] {ι : Type w}

/-- The Čech differential is linear (finite combinations of cochains). -/
theorem locCechD_sum_smul {p : ℕ} {N : (Fin p → ι) → Type x} {N' : (Fin (p + 1) → ι) → Type x}
    [∀ s, AddCommGroup (N s)] [∀ s, Module R (N s)] [∀ t, AddCommGroup (N' t)]
    [∀ t, Module R (N' t)]
    (r : ∀ (j : Fin (p + 1)) (t : Fin (p + 1) → ι), N (t ∘ j.succAbove) →ₗ[R] N' t)
    {κ : Type*} (S : Finset κ) (a : κ → R) (E : κ → ∀ s, N s) :
    locTupleCechD r (fun s => ∑ k ∈ S, a k • E k s) = fun t => ∑ k ∈ S, a k • locTupleCechD r (E k) t := by
  funext t
  simp only [locTupleCechD, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- Work package A5: the localisation Čech complex is exact. -/
theorem localizationCechExact : LocalizationCechExact.{u, v, w, x} := by
  intro R _ M _ _ ι _ f hf N _ _ ℓ hloc r hr
  have := Fintype.ofFinite ι
  classical
  have hrcan : ∀ p j t, r p j t = can f N ℓ (t ∘ j.succAbove) t (dvd_face f t j) :=
    fun p j t => can_unique f N ℓ _ _ _ _ (hr p j t)
  have hpu : ∀ m : ℕ, ∃ u : ι → R, ∑ k, u k * f k ^ m = 1 := by
    intro m
    have h := Ideal.span_pow_eq_top (Set.range f) hf m
    rw [← Set.range_comp] at h
    exact Ideal.mem_span_range_iff_exists_fun.1 (h ▸ Submodule.mem_top)
  constructor
  · intro c hc
    funext s
    have h0 : ∀ k, can f N ℓ s (Fin.cons k s) (dvd_cons f k s) (c s) = 0 := by
      intro k
      have h1 := congrFun hc (Fin.cons k s)
      simp only [locTupleCechD, Pi.zero_apply] at h1
      rw [Fin.sum_univ_succ] at h1
      simp only [Fin.val_zero, pow_zero, one_smul, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero] at h1
      rw [hrcan] at h1
      rw [← h1]
      exact can_congr f N ℓ _ c (cons_comp_zero k s).symm _ _
    choose d hd using fun k => can_cons_inj f N ℓ k s (c s) (h0 k)
    obtain ⟨m, hm⟩ : ∃ m, ∀ k, d k ≤ m :=
      ⟨Finset.univ.sup d, fun k => Finset.le_sup (Finset.mem_univ k)⟩
    obtain ⟨u, hu⟩ := hpu m
    calc c s = (∑ k, u k * f k ^ m) • c s := by rw [hu, one_smul]
      _ = 0 := by
        rw [Finset.sum_smul]
        exact Finset.sum_eq_zero fun k _ => by rw [mul_smul, hd k m (hm k), smul_zero]
  · intro p c hc
    choose e he using fun (ks : ι × (Fin p → ι)) =>
      can_cons_surj f N ℓ ks.1 ks.2 (c (Fin.cons ks.1 ks.2))
    obtain ⟨n, hn⟩ : ∃ n, ∀ ks, e ks ≤ n :=
      ⟨Finset.univ.sup e, fun ks => Finset.le_sup (Finset.mem_univ ks)⟩
    choose E hE using fun (k : ι) (s : Fin p → ι) => he (k, s) n (hn (k, s))
    have key : ∀ k (t : Fin (p + 1) → ι), can f N ℓ t (Fin.cons k t) (dvd_cons f k t)
        (locTupleCechD (r p) (E k) t - f k ^ n • c t) = 0 := by
      intro k t
      have hA : ∀ i : Fin (p + 1),
          (∏ a, f ((Fin.cons k (t ∘ i.succAbove) : Fin (p + 1) → ι) a)) ∣
            ∏ a, f ((Fin.cons k t : Fin (p + 2) → ι) a) := by
        intro i
        rw [prod_cons, prod_cons]
        exact mul_dvd_mul_left _ (dvd_face f t i)
      have h1 : can f N ℓ t (Fin.cons k t) (dvd_cons f k t) (locTupleCechD (r p) (E k) t) =
          f k ^ n • ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
            can f N ℓ _ (Fin.cons k t) (hA i) (c (Fin.cons k (t ∘ i.succAbove))) := by
        simp only [locTupleCechD, map_sum, map_zsmul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hrcan, can_can f N ℓ _ _ _ _ _ ((dvd_face f t i).trans (dvd_cons f k t)),
          ← can_can f N ℓ _ _ _ (dvd_cons f k (t ∘ i.succAbove)) (hA i), hE, map_smul, smul_comm]
      have h2 : can f N ℓ t (Fin.cons k t) (dvd_cons f k t) (c t) =
          ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
            can f N ℓ _ (Fin.cons k t) (hA i) (c (Fin.cons k (t ∘ i.succAbove))) := by
        have h3 := congrFun hc (Fin.cons k t)
        simp only [locTupleCechD, Pi.zero_apply] at h3
        rw [Fin.sum_univ_succ] at h3
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
          neg_smul, Finset.sum_neg_distrib] at h3
        rw [add_neg_eq_zero] at h3
        calc can f N ℓ t (Fin.cons k t) (dvd_cons f k t) (c t)
            = can f N ℓ _ (Fin.cons k t) (dvd_face f (Fin.cons k t) 0)
                (c ((Fin.cons k t : Fin (p + 2) → ι) ∘ (0 : Fin (p + 2)).succAbove)) :=
              can_congr f N ℓ _ c (cons_comp_zero k t).symm _ _
          _ = _ := by rw [← hrcan]; exact h3
          _ = _ := Finset.sum_congr rfl fun i _ => by
              rw [hrcan]
              congr 1
              exact can_congr f N ℓ _ c (cons_comp_succ k t i) _ _
      rw [map_sub, map_smul, h1, h2, sub_self]
    choose d hd using fun (kt : ι × (Fin (p + 1) → ι)) =>
      can_cons_inj f N ℓ kt.1 kt.2 _ (key kt.1 kt.2)
    obtain ⟨m, hm⟩ : ∃ m, ∀ kt, d kt ≤ m :=
      ⟨Finset.univ.sup d, fun kt => Finset.le_sup (Finset.mem_univ kt)⟩
    obtain ⟨u, hu⟩ := hpu (m + n)
    refine ⟨fun s => ∑ k, (u k * f k ^ m) • E k s, ?_⟩
    rw [locCechD_sum_smul]
    funext t
    calc ∑ k, (u k * f k ^ m) • locTupleCechD (r p) (E k) t = ∑ k, (u k * f k ^ (m + n)) • c t := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have := hd (k, t) m (hm (k, t))
          rw [smul_sub, sub_eq_zero] at this
          rw [mul_smul, this, smul_smul, smul_smul, pow_add, mul_assoc]
      _ = c t := by rw [← Finset.sum_smul, hu, one_smul]

end Main

end QHKernels.SchemeCoh
