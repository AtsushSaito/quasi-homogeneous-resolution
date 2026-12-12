module

/-
TopForms/StepRoot/StepTauRoot.lean — the algebra `A″ = weightedReesAdjoin 𝒜 r` of the step of route C
is formally smooth over `k[τ″]`, `τ″ = T^{-r}` (Lemma 5.4 of
docs/notes-ja/rationality-route-c-2026-12-10.md, second input: descent from `A′` over `k[τ]`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

No faithfully flat descent is used: the lifting argument of Resolution/ReesDescent.lean
(`formallySmooth_of_adjoinRoot`) is repeated with the two bases `k[τ″] → k[τ]`, `τ″ ↦ τ^r`.
* `lift_of_formallySmooth`: the infinitesimal lifting property in terms of ring homomorphisms.
* `formallySmooth_aeval_of_root`: if `E = B[t]/(t^r − b)` (given by its universal property) is
  formally smooth over `k[X]` via `X ↦ t`, then `B` is formally smooth over `k[X]` via `X ↦ b`.
* `reesRootFormallySmoothOverTau`: the target.
-/
public import QHKernels.TopForms.StepRoot.StepTauSmooth
public import QHKernels.Resolution.ReesDescent

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec (weightedReesAdjoin)
open QHKernels.RouteC

universe u

/-- The infinitesimal lifting property of a formally smooth ring homomorphism. -/
theorem lift_of_formallySmooth {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.FormallySmooth) {D : Type u} [CommRing D] (I : Ideal D) (hI : I ^ 2 = ⊥)
    (v : R →+* D) (g : S →+* D ⧸ I) (hg : g.comp f = (Ideal.Quotient.mk I).comp v) :
    ∃ G : S →+* D, (Ideal.Quotient.mk I).comp G = g ∧ G.comp f = v := by
  let : Algebra R S := f.toAlgebra
  let : Algebra R D := v.toAlgebra
  have : Algebra.FormallySmooth R S := hf
  let g' : S →ₐ[R] D ⧸ I := { g with commutes' := fun x => congrArg (fun F : R →+* D ⧸ I => F x) hg }
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.comp_surjective R S I hI g'
  refine ⟨G.toRingHom, ?_, ?_⟩
  · ext x
    exact congrArg (fun F : S →ₐ[R] D ⧸ I => F x) hG
  · ext x
    exact G.commutes x

section Abstract

open Polynomial

/-- `B` a `k`-algebra, `b ∈ B`, `E = B[t]/(t^r − b)` (through its universal property), `r ≠ 0`.
If `E` is formally smooth over `k[X]` via `X ↦ t`, then `B` is formally smooth over `k[X]` via
`X ↦ b`. -/
theorem formallySmooth_aeval_of_root {k B E : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [CommRing E] [Algebra k E] (j : B →ₐ[k] E) (b : B) (t : E) {r : ℕ} (hr : r ≠ 0)
    (ht : t ^ r = j b)
    (hlift : ∀ (D' : Type u) [CommRing D'] (φ : B →+* D') (y : D'), y ^ r = φ b →
      ∃ Φ : E →+* D', (∀ x, Φ (j x) = φ x) ∧ Φ t = y)
    (h : (aeval t : k[X] →ₐ[k] E).toRingHom.FormallySmooth) :
    (aeval b : k[X] →ₐ[k] B).toRingHom.FormallySmooth := by
  let algB : Algebra k[X] B := (aeval b : k[X] →ₐ[k] B).toRingHom.toAlgebra
  change Algebra.FormallySmooth k[X] B
  have hB : ∀ p : k[X], algebraMap k[X] B p = aeval b p := fun _ => rfl
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro D _ _ I hI g
  rcases subsingleton_or_nontrivial D with hD | hD
  · refine ⟨{ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := by simp,
              map_zero' := rfl, map_add' := by simp,
              commutes' := fun _ => Subsingleton.elim _ _ }, AlgHom.ext fun x => ?_⟩
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (g x)
    rw [← hd, Subsingleton.elim d 0]
    rfl
  let c : D := algebraMap k[X] D X
  have hc : Ideal.Quotient.mk I c = g b := by
    have := g.commutes (X : k[X])
    rw [hB, aeval_X] at this
    rw [this]
    rfl
  have hmon : (X ^ r - C c : D[X]).Monic := monic_X_pow_sub_C c hr
  let D' := AdjoinRoot (X ^ r - C c : D[X])
  let I' : Ideal D' := I.map (algebraMap D D')
  have hI' : I' ^ 2 = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let φ : D ⧸ I →+* D' ⧸ I' := Ideal.quotientMap I' (algebraMap D D') Ideal.le_comap_map
  have hφ : ∀ d : D, φ (Ideal.Quotient.mk I d) = Ideal.Quotient.mk I' (algebraMap D D' d) :=
    fun _ => rfl
  have hroot : (AdjoinRoot.root (X ^ r - C c : D[X]) : D') ^ r = algebraMap D D' c := by
    have := AdjoinRoot.eval₂_root (X ^ r - C c : D[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    exact this
  obtain ⟨Φ, hΦ1, hΦ2⟩ := hlift (D' ⧸ I') (φ.comp (g : B →+* D ⧸ I))
    (Ideal.Quotient.mk I' (AdjoinRoot.root _)) (by
      rw [← map_pow, hroot, RingHom.comp_apply]
      change _ = φ (g b)
      rw [← hc, hφ])
  let v : k[X] →+* D' := eval₂RingHom ((algebraMap D D').comp ((algebraMap k[X] D).comp C))
    (AdjoinRoot.root _)
  have hgC : ∀ a : k, g (algebraMap k B a) = Ideal.Quotient.mk I (algebraMap k[X] D (C a)) := by
    intro a
    have := g.commutes (C a : k[X])
    rw [hB, aeval_C] at this
    rw [this]
    rfl
  have hcomp : Φ.comp (aeval t : k[X] →ₐ[k] E).toRingHom = (Ideal.Quotient.mk I').comp v := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, v,
        coe_eval₂RingHom, eval₂_C]
      rw [← j.commutes a, hΦ1, RingHom.comp_apply]
      change φ (g (algebraMap k B a)) = _
      rw [hgC, hφ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, v,
        coe_eval₂RingHom, eval₂_X]
      exact hΦ2
  obtain ⟨G, hG1, hG2⟩ := lift_of_formallySmooth _ h I' hI' v Φ hcomp
  have hGx : ∀ (x : B) (cx : D), Ideal.Quotient.mk I cx = g x →
      G (j x) - algebraMap D D' cx ∈ I' := by
    intro x cx hcx
    rw [← Ideal.Quotient.eq, ← hφ, hcx]
    have := congrArg (fun F : E →+* D' ⧸ I' => F (j x)) hG1
    simp only [RingHom.comp_apply] at this
    rw [this, hΦ1]
    rfl
  have hGalg : ∀ p : k[X], G (j (algebraMap k[X] B p)) = algebraMap D D' (algebraMap k[X] D p) := by
    have e : (G.comp (j : B →+* E)).comp (algebraMap k[X] B) =
        (algebraMap D D').comp (algebraMap k[X] D) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [hB, aeval_C, j.commutes]
        have := congrArg (fun F : k[X] →+* D' => F (C a)) hG2
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, v,
          coe_eval₂RingHom, eval₂_C] at this
        exact this
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [hB, aeval_X, ← ht, map_pow]
        have := congrArg (fun F : k[X] →+* D' => F X) hG2
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, v,
          coe_eval₂RingHom, eval₂_X] at this
        rw [this, hroot]
    intro p
    exact congrArg (fun F : k[X] →+* D' => F p) e
  have hdeg : 0 < (X ^ r - C c : D[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]; exact Nat.pos_of_ne_zero hr
  let pb := AdjoinRoot.powerBasis' hmon
  let π : D' →ₗ[D] D := pb.basis.coord ⟨0, hdeg⟩
  have hπ1 : ∀ d : D, π (algebraMap D D' d) = d := by
    intro d
    have h1 : pb.basis ⟨0, hdeg⟩ = 1 := by rw [pb.coe_basis]; exact pow_zero _
    have e : algebraMap D D' d = d • pb.basis ⟨0, hdeg⟩ := by
      rw [h1, Algebra.algebraMap_eq_smul_one]
    rw [e, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hπI : ∀ n ∈ I', ∀ y : D', π (y * n) ∈ I := by
    intro n hn
    refine Submodule.span_induction (p := fun n _ => ∀ y : D', π (y * n) ∈ I)
      ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨i, hi, rfl⟩ y
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hi
    · intro y; rw [mul_zero, map_zero]; exact zero_mem _
    · intro n₁ n₂ _ _ h₁ h₂ y
      rw [mul_add, map_add]; exact add_mem (h₁ y) (h₂ y)
    · intro z n₁ _ h₁ y
      rw [smul_eq_mul, ← mul_assoc]; exact h₁ _
  have key : ∀ (u w : D') (a a' : D), u - algebraMap D D' a ∈ I' → w - algebraMap D D' a' ∈ I' →
      π (u * w) = π u * π w := by
    intro u w a a' hn hn'
    have hnn : (u - algebraMap D D' a) * (w - algebraMap D D' a') = 0 := by
      have : (u - algebraMap D D' a) * (w - algebraMap D D' a') ∈ I' ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hn hn'
      rwa [hI', Ideal.mem_bot] at this
    have hpp : π (u - algebraMap D D' a) * π (w - algebraMap D D' a') = 0 := by
      have : π (u - algebraMap D D' a) * π (w - algebraMap D D' a') ∈ I ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (by simpa using hπI _ hn 1) (by simpa using hπI _ hn' 1)
      rwa [hI, Ideal.mem_bot] at this
    have e : u * w = algebraMap D D' (a * a') + a • (w - algebraMap D D' a') +
        a' • (u - algebraMap D D' a) +
        (u - algebraMap D D' a) * (w - algebraMap D D' a') := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    rw [e, hnn, add_zero, map_add, map_add, map_smul, map_smul, hπ1, smul_eq_mul, smul_eq_mul]
    rw [map_sub, map_sub, hπ1, hπ1] at hpp ⊢
    linear_combination -hpp
  let F : B →ₐ[k[X]] D :=
    { toFun := fun x => π (G (j x))
      map_one' := by rw [map_one, map_one, ← map_one (algebraMap D D'), hπ1]
      map_mul' := fun x y => by
        obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (g x)
        obtain ⟨cy, hcy⟩ := Ideal.Quotient.mk_surjective (g y)
        rw [map_mul, map_mul]
        exact key _ _ cx cy (hGx x cx hcx) (hGx y cy hcy)
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      commutes' := fun p => by rw [hGalg, hπ1] }
  refine ⟨F, AlgHom.ext fun x => ?_⟩
  obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (g x)
  change Ideal.Quotient.mk I (π (G (j x))) = g x
  rw [← hcx, Ideal.Quotient.eq]
  have := hπI _ (hGx x cx hcx) 1
  rwa [one_mul, map_sub, hπ1] at this

end Abstract

open LaurentPolynomial in
/-- `A″` is formally smooth over `k[τ″]`, `τ″ = T^{-r}`. -/
theorem reesRootFormallySmoothOverTau (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] (r : ℕ) [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]
    (hA : Algebra.Smooth k A) (τ'' : weightedReesAdjoin 𝒜 r)
    (hτ : (τ'' : A[T;T⁻¹]) = T (-(r : ℤ))) :
    (Polynomial.aeval τ'' : Polynomial k →ₐ[k] weightedReesAdjoin 𝒜 r).toRingHom.FormallySmooth := by
  have e : τ'' = reesTauR 𝒜 := Subtype.ext (by rw [hτ]; rfl)
  rw [e]
  let eq := AlgEquiv.ofBijective (reesRootHom (k := k) 𝒜)
    ⟨reesRootHom_injective 𝒜, reesRootHom_surjective 𝒜⟩
  have heq : ∀ z, eq z = reesRootHom (k := k) 𝒜 z := fun _ => rfl
  refine formallySmooth_aeval_of_root (Subalgebra.inclusion (rees_r_le_one 𝒜)) (reesTauR 𝒜)
    (reesTau 𝒜) (NeZero.ne r) ?_ ?_ ((reesSmoothOverTau k A r 𝒜 hA).formallySmooth)
  · apply Subtype.ext
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) ^ r = T (-(r : ℤ))
    rw [T_pow]; simp
  · intro D' _ φ y hy
    have h0 : (Polynomial.X ^ r - Polynomial.C (reesTauR 𝒜) :
        Polynomial (weightedReesAdjoin 𝒜 r)).eval₂ φ y = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hy, sub_self]
    refine ⟨(AdjoinRoot.lift φ y h0).comp (eq.symm : weightedReesAdjoin 𝒜 1 →+* _), ?_, ?_⟩
    · intro x
      have e1 : eq.symm (Subalgebra.inclusion (rees_r_le_one 𝒜) x) = AdjoinRoot.of _ x := by
        rw [AlgEquiv.symm_apply_eq]
        rw [heq, reesRootHom, AdjoinRoot.liftAlgHom_of]
      rw [RingHom.comp_apply]
      change AdjoinRoot.lift φ y h0 (eq.symm _) = _
      rw [e1, AdjoinRoot.lift_of]
    · have e1 : eq.symm (reesTau 𝒜) = AdjoinRoot.root _ := by
        rw [AlgEquiv.symm_apply_eq]
        rw [heq, reesRootHom, AdjoinRoot.liftAlgHom_root]
      rw [RingHom.comp_apply]
      change AdjoinRoot.lift φ y h0 (eq.symm _) = _
      rw [e1, AdjoinRoot.lift_root]

end QHKernels.RationalOmega4

end
