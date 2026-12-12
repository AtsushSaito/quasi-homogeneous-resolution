module

/-
TopForms/ProjStart/ProjFree.lean — `Spec.FreeTopForm` from `Spec.GradedUnitsTopForm` (used as a
hypothesis): the local-to-global step over `Spec C`, `C = B_0`.  The maps
`Θ_{a,c} η = η ∧ c_1 da_1 ∧ … ∧ c_n da_n` satisfy `p(s) · Θ_r = p(r) · Θ_s` (`p(a,c) = ∏ a_i c_i`),
because this holds after inverting every `p(t)` (ProjFreeAway.lean) and the `p(t)` generate the
unit ideal; `Θ` with `p(t) · Θ = Θ_t` is obtained from `1 ∈ (p(t))_t`; injectivity and the image
are checked after inverting every `p(t)`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjFreeAway

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v

/-- If the elements of `S` generate the unit ideal and for every `p ∈ S` a power of `p` moves `y`
into the submodule `W`, then `y ∈ W`. -/
theorem mem_of_local {C : Type*} [CommRing C] {M : Type*} [AddCommGroup M] [Module C M]
    (S : Set C) (hS : Ideal.span S = ⊤) (W : Submodule C M) (y : M)
    (h : ∀ p ∈ S, ∃ N : ℕ, p ^ N • y ∈ W) : y ∈ W := by
  have hI : W.comap (LinearMap.toSpanSingleton C M y) = ⊤ := by
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hS, Ideal.span_le]
    intro p hp
    obtain ⟨N, hN⟩ := h p hp
    exact ⟨N, hN⟩
  have h1 : (1 : C) ∈ W.comap (LinearMap.toSpanSingleton C M y) := by rw [hI]; trivial
  have h2 : (1 : C) • y ∈ W := h1
  rwa [one_smul] at h2

/-- The form `γ · dc_1 ∧ … ∧ dc_D ∧ c_1 da_1 ∧ … ∧ c_n da_n` is of degree `0`. -/
theorem wedgeTop_mem_piece (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (ℬ : ι → Submodule k B) [GradedAlgebra ℬ]
    (n : ℕ) (b : Fin n → ι) (D : ℕ) (a c : Fin n → B) (ha : ∀ i, a i ∈ ℬ (b i))
    (hc : ∀ i, c i ∈ ℬ (-(b i)))
    (η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k]) :
    wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
      (fun i => c i • KaehlerDifferential.D k B (a i)) η ∈ kaehlerTopPiece k ℬ (D + n) 0 := by
  refine gen_induction k D (P := fun η => wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
      (fun i => c i • KaehlerDifferential.D k B (a i)) η ∈ kaehlerTopPiece k ℬ (D + n) 0)
    ?_ ?_ ?_ η
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  · intro γ cc
    rw [wedgeTop_gen, smul_ιMulti_append_D]
    have h1 : algebraMap (SetLike.GradeZero.subalgebra ℬ) B γ * ∏ i, c i ∈
        ℬ (0 + ∑ i, -(b i)) :=
      SetLike.mul_mem_graded γ.2 (SetLike.prod_mem_graded _ _ _ (fun i _ => hc i))
    have h2 : ∀ j, Fin.append (fun j => algebraMap (SetLike.GradeZero.subalgebra ℬ) B (cc j)) a j ∈
        ℬ (Fin.append (fun _ : Fin D => (0 : ι)) b j) := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]; exact (cc i).2
      · simp only [Fin.append_right]; exact ha i
    have h3 := RationalOmega2.smul_ιMulti_mem k ℬ (D + n) h1 h2
    have hdeg : (0 + ∑ i, -(b i)) + ∑ j, Fin.append (fun _ : Fin D => (0 : ι)) b j = 0 := by
      rw [Fin.sum_univ_add]
      simp
    rw [hdeg] at h3
    exact h3

theorem freeTopForm_assuming_units (hA : Spec.GradedUnitsTopForm.{u, v}) :
    Spec.FreeTopForm.{u, v} := by
  intro k _ B _ _ ι _ _ ℬ _ n b D hU hv
  -- the local facts
  have hloc : ∀ a c : Fin n → B, (∀ i, a i ∈ ℬ (b i)) →
      ∀ p₀ : SetLike.GradeZero.subalgebra ℬ, (p₀ : B) = ∏ i, a i * c i → _ :=
    fun a c ha p₀ h => datum_local hA k B ι ℬ n b D hv a c ha p₀.1 p₀.2 h
  -- independence
  have hindep : ∀ a' c' a'' c'' : Fin n → B, (∀ i, a' i ∈ ℬ (b i)) → (∀ i, a'' i ∈ ℬ (b i)) →
      ∀ η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k],
        (∏ i, a'' i * c'' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c' i • KaehlerDifferential.D k B (a' i)) η =
          (∏ i, a' i * c' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c'' i • KaehlerDifferential.D k B (a'' i)) η := by
    intro a' c' a'' c'' ha' ha'' η
    rw [← sub_eq_zero, ← Submodule.mem_bot (SetLike.GradeZero.subalgebra ℬ)]
    refine mem_of_local _ hU ⊥ _ ?_
    rintro p₀ ⟨a, c, ha, -, hp⟩
    obtain ⟨N, hN⟩ := (hloc a c ha p₀ hp).1 a' c' a'' c'' ha' ha'' η
    exact ⟨N, (Submodule.mem_bot _).mpr hN⟩
  -- the ideal of the `g` for which a map `Θ_g` with `p(t) · Θ_g = g · Θ_t` exists
  let J : Ideal (SetLike.GradeZero.subalgebra ℬ) :=
    { carrier := {g | ∃ Θ : ⋀[SetLike.GradeZero.subalgebra ℬ]^D
          Ω[SetLike.GradeZero.subalgebra ℬ⁄k] →ₗ[SetLike.GradeZero.subalgebra ℬ]
          ⋀[B]^(D + n) Ω[B⁄k],
        ∀ a c : Fin n → B, (∀ i, a i ∈ ℬ (b i)) → (∀ i, c i ∈ ℬ (-(b i))) → ∀ η,
          (∏ i, a i * c i) • Θ η = (g : B) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c i • KaehlerDifferential.D k B (a i)) η}
      add_mem' := by
        rintro g g' ⟨Θ, h⟩ ⟨Θ', h'⟩
        refine ⟨Θ + Θ', fun a c ha hc η => ?_⟩
        rw [LinearMap.add_apply, smul_add, h a c ha hc, h' a c ha hc, Subalgebra.coe_add,
          add_smul]
      zero_mem' := ⟨0, fun a c ha hc η => by
        rw [LinearMap.zero_apply, smul_zero, Subalgebra.coe_zero, zero_smul]⟩
      smul_mem' := by
        rintro r g ⟨Θ, h⟩
        refine ⟨r • Θ, fun a c ha hc η => ?_⟩
        have e : (r • Θ) η = (r : B) • Θ η := rfl
        rw [e, smul_comm, h a c ha hc, smul_smul]
        rfl }
  have hJ : J = ⊤ := by
    rw [eq_top_iff, ← hU, Ideal.span_le]
    rintro p₀ ⟨a, c, ha, hc, hp⟩
    refine ⟨wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
      (fun i => c i • KaehlerDifferential.D k B (a i)), fun a' c' ha' hc' η => ?_⟩
    rw [hp]
    exact hindep a c a' c' ha ha' η
  have h1 : (1 : SetLike.GradeZero.subalgebra ℬ) ∈ J := by rw [hJ]; trivial
  obtain ⟨Θ, hΘ'⟩ := h1
  have hΘ : ∀ a c : Fin n → B, (∀ i, a i ∈ ℬ (b i)) → (∀ i, c i ∈ ℬ (-(b i))) → ∀ η,
      (∏ i, a i * c i) • Θ η = wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
        (fun i => c i • KaehlerDifferential.D k B (a i)) η := by
    intro a c ha hc η
    rw [hΘ' a c ha hc η, Subalgebra.coe_one, one_smul]
  have hsmul : ∀ (g : SetLike.GradeZero.subalgebra ℬ) η, Θ (g • η) = (g : B) • Θ η :=
    fun g η => Θ.map_smul g η
  refine ⟨Θ.toAddMonoidHom, ?_, ?_, ?_⟩
  · intro a c ha hc γ cc
    change (∏ i, a i * c i) • Θ _ = _
    rw [hΘ a c ha hc, wedgeTop_gen]
    rfl
  · refine (injective_iff_map_eq_zero Θ.toAddMonoidHom).mpr fun η hη => ?_
    have hη' : Θ η = 0 := hη
    rw [← Submodule.mem_bot (SetLike.GradeZero.subalgebra ℬ)]
    refine mem_of_local _ hU ⊥ _ ?_
    rintro p₀ ⟨a, c, ha, hc, hp⟩
    have h1 : wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
        (fun i => c i • KaehlerDifferential.D k B (a i)) η = 0 := by
      rw [← hΘ a c ha hc η, hη', smul_zero]
    obtain ⟨N, hN⟩ := (hloc a c ha p₀ hp).2.1 η h1
    exact ⟨N, (Submodule.mem_bot _).mpr hN⟩
  · intro y
    constructor
    · intro hy
      change y ∈ LinearMap.range Θ
      refine mem_of_local _ hU _ _ ?_
      rintro p₀ ⟨a, c, ha, hc, hp⟩
      obtain ⟨N, η, h⟩ := (hloc a c ha p₀ hp).2.2 y hy
      refine ⟨N, p₀ • η, ?_⟩
      rw [hsmul, hp, hΘ a c ha hc, ← h]
      rfl
    · rintro ⟨η, rfl⟩
      change Θ η ∈ _
      let W : Submodule (SetLike.GradeZero.subalgebra ℬ) (⋀[B]^(D + n) Ω[B⁄k]) :=
        { carrier := kaehlerTopPiece k ℬ (D + n) 0
          add_mem' := fun h h' => add_mem h h'
          zero_mem' := zero_mem _
          smul_mem' := fun g y hy => by
            have h := RationalOmega2.kaehlerTopPieceSmul.{u, u, v} k B ι (Submodule k B) ℬ
              (D + n) 0 0 (g : B) g.2 y hy
            rw [add_zero] at h
            exact h }
      change Θ η ∈ W
      refine mem_of_local _ hU W _ ?_
      rintro p₀ ⟨a, c, ha, hc, hp⟩
      refine ⟨1, ?_⟩
      have h := wedgeTop_mem_piece k B ι ℬ n b D a c ha hc η
      rw [← hΘ a c ha hc η, ← hp] at h
      rw [pow_one]
      exact h

end QHKernels.RationalOmega3

end
