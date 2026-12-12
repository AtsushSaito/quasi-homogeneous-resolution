module

/-
TopForms/ProjStart/ProjFreeNatural.lean — `Spec.FreeTopFormNatural`: the maps `Θ` of
`Spec.FreeTopForm` commute with the maps induced by a degree-preserving algebra map.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega3Proj

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v

/-- Scalars in the last `n` arguments of `ιMulti` come out as their product. -/
theorem ιMulti_append_smul {B : Type*} [CommRing B] {M : Type*} [AddCommGroup M] [Module B M]
    (D n : ℕ) (v : Fin D → M) (c : Fin n → B) (w : Fin n → M) :
    exteriorPower.ιMulti B (D + n) (Fin.append v (fun i => c i • w i)) =
      (∏ i, c i) • exteriorPower.ιMulti B (D + n) (Fin.append v w) := by
  have h : Fin.append v (fun i => c i • w i) =
      fun j => (Fin.append (fun _ : Fin D => (1 : B)) c j) • (Fin.append v w j) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp
    · simp
  rw [h, AlternatingMap.map_smul_univ, Fin.prod_univ_add]
  simp

/-- The form `γ · dc_1 ∧ … ∧ dc_D ∧ c_1 da_1 ∧ … ∧ c_n da_n` as a generator. -/
theorem smul_ιMulti_append_D (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
    (D n : ℕ) (γ : B) (cc : Fin D → B) (a c : Fin n → B) :
    γ • exteriorPower.ιMulti B (D + n)
        (Fin.append (fun j => KaehlerDifferential.D k B (cc j))
          (fun i => c i • KaehlerDifferential.D k B (a i))) =
      (γ * ∏ i, c i) • exteriorPower.ιMulti B (D + n)
        (fun j => KaehlerDifferential.D k B (Fin.append cc a j)) := by
  rw [ιMulti_append_smul, smul_smul]
  congr 2
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp
  · simp

/-- An additive map given on the generators `β · dv_1 ∧ … ∧ dv_m` by the formula of a semilinear
map is semilinear. -/
theorem map_smul_of_generators (k : Type*) [CommRing k] {B B' : Type*} [CommRing B]
    [Algebra k B] [CommRing B'] {N : Type*} [AddCommGroup N] [Module B' N] (m : ℕ)
    (f : B →+* B') (ρ : ⋀[B]^m Ω[B⁄k] →+ N) (g : (Fin m → B) → N)
    (hρ : ∀ (β : B) (v : Fin m → B),
      ρ (β • exteriorPower.ιMulti B m (fun j => KaehlerDifferential.D k B (v j))) = f β • g v)
    (β : B) (y : ⋀[B]^m Ω[B⁄k]) : ρ (β • y) = f β • ρ y := by
  have hy : y ∈ (⊤ : Submodule B (⋀[B]^m Ω[B⁄k])) := trivial
  rw [← exteriorPower.ιMulti_span_of_span B m _ (KaehlerDifferential.span_range_derivation k B)]
    at hy
  induction hy using Submodule.span_induction generalizing β with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    choose w hw using fun j : Fin m => hv ⟨j, rfl⟩
    have hv' : v = fun j => KaehlerDifferential.D k B (w j) := funext fun j => (hw j).symm
    have h1 := hρ 1 w
    rw [one_smul, map_one, one_smul] at h1
    rw [hv', hρ, h1]
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
  | smul a y _ hy => rw [smul_smul, hy, hy a, map_mul, mul_smul]

theorem freeTopFormNatural : Spec.FreeTopFormNatural.{u, v} := by
  intro k _ B _ _ B' _ _ ι _ _ ℬ _ ℬ' _ n b D f hf hU Θ Θ' ρ hΘ hΘ' hρ γ cc γ' cc' hγ hcc
  set x := Θ (γ • exteriorPower.ιMulti (SetLike.GradeZero.subalgebra ℬ) D
    (fun j => KaehlerDifferential.D k (SetLike.GradeZero.subalgebra ℬ) (cc j))) with hx
  set x' := Θ' (γ' • exteriorPower.ιMulti (SetLike.GradeZero.subalgebra ℬ') D
    (fun j => KaehlerDifferential.D k (SetLike.GradeZero.subalgebra ℬ') (cc' j))) with hx'
  have hsemi : ∀ (β : B) (y : ⋀[B]^(D + n) Ω[B⁄k]), ρ (β • y) = f β • ρ y :=
    map_smul_of_generators k (D + n) (f : B →+* B') ρ
      (fun v => exteriorPower.ιMulti B' (D + n) (fun j => KaehlerDifferential.D k B' (f (v j))))
      hρ
  -- the ideal of the `g` with `f g • (x' - ρ x) = 0`
  let I : Ideal (SetLike.GradeZero.subalgebra ℬ) :=
    { carrier := {g | f (g : B) • (x' - ρ x) = 0}
      add_mem' := by
        intro g g' hg hg'
        change f ((g + g' : SetLike.GradeZero.subalgebra ℬ) : B) • (x' - ρ x) = 0
        rw [Subalgebra.coe_add, map_add, add_smul, hg, hg', add_zero]
      zero_mem' := by
        change f ((0 : SetLike.GradeZero.subalgebra ℬ) : B) • (x' - ρ x) = 0
        rw [Subalgebra.coe_zero, map_zero, zero_smul]
      smul_mem' := by
        intro r g hg
        change f ((r * g : SetLike.GradeZero.subalgebra ℬ) : B) • (x' - ρ x) = 0
        rw [Subalgebra.coe_mul, map_mul, mul_smul, hg, smul_zero] }
  have hI : I = ⊤ := by
    rw [eq_top_iff, ← hU, Ideal.span_le]
    rintro p ⟨a, c, ha, hc, hp⟩
    change f (p : B) • (x' - ρ x) = 0
    have e1 : f (p : B) • x' = (f γ * ∏ i, f (c i)) • exteriorPower.ιMulti B' (D + n)
        (fun j => KaehlerDifferential.D k B' (f (Fin.append (fun j => (cc j : B)) a j))) := by
      have h := hΘ' (fun i => f (a i)) (fun i => f (c i)) (fun i => hf _ _ (ha i))
        (fun i => hf _ _ (hc i)) γ' cc'
      rw [hp, map_prod]
      simp only [map_mul]
      rw [← hx'] at h
      rw [h, smul_ιMulti_append_D, hγ]
      congr 2
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [hcc]
      · simp
    have e2 : f (p : B) • ρ x = (f γ * ∏ i, f (c i)) • exteriorPower.ιMulti B' (D + n)
        (fun j => KaehlerDifferential.D k B' (f (Fin.append (fun j => (cc j : B)) a j))) := by
      have h := hΘ a c ha hc γ cc
      rw [← hx, smul_ιMulti_append_D] at h
      rw [← hsemi, hp, h, hρ, map_mul, map_prod]
    rw [smul_sub, e1, e2, sub_self]
  have h1 : (1 : SetLike.GradeZero.subalgebra ℬ) ∈ I := by rw [hI]; trivial
  have h2 : f ((1 : SetLike.GradeZero.subalgebra ℬ) : B) • (x' - ρ x) = 0 := h1
  rw [Subalgebra.coe_one, map_one, one_smul, sub_eq_zero] at h2
  exact h2

end QHKernels.RationalOmega3

end
