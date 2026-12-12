module

/-
OmegaDuality/CIGraded.lean — `Spec.CompleteIntersectionTopFormGenerator` and
`Spec.CompleteIntersectionOmegaCechIff`: the residue map of a weighted homogeneous complete
intersection has degree `Σ d_j - Σ w_i` and, under the Jacobian condition, is an isomorphism after
inverting any element of the radical of the ideal of bordered minors.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.OmegaDuality.CIResidue
public import QHKernels.OmegaDuality.Bridge
public import QHKernels.RationalOmega2.PolyTop
public import QHKernels.CompleteIntersection.Poly
public import QHKernels.CompleteIntersection.RationalO

@[expose] public section

namespace QHKernels.OmegaDuality

open MvPolynomial QHKernels.Spec QHKernels.CompleteIntersection QHKernels.RationalO

universe u

section

variable {k : Type u} [Field k] {N c : ℕ} {I : Ideal (MvPolynomial (Fin N) k)}
  {f : Fin c → MvPolynomial (Fin N) k}

theorem detSum_eq_mk_det (h : c ≤ N) (g : Fin (N - c) → MvPolynomial (Fin N) k) :
    detSum (ciRowEquiv h) (fun j => gradI I (f j)) (fun j => gradI I (g j)) =
      Ideal.Quotient.mk I (Matrix.det (Matrix.of fun (r l : Fin N) =>
        pderiv l (Sum.elim f g ((ciRowEquiv h).symm r)))) := by
  rw [detSum_apply, detAlt_apply, RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext r l
  change Sum.elim (fun j => gradI I (f j)) (fun j => gradI I (g j)) ((ciRowEquiv h).symm r) l =
    Ideal.Quotient.mk I (pderiv l (Sum.elim f g ((ciRowEquiv h).symm r)))
  rcases (ciRowEquiv h).symm r with j | j <;> rfl

theorem det_mem_wpiece (h : c ≤ N) (w : Fin N → ℕ) (d : Fin c → ℕ)
    (hf : ∀ j, IsWeightedHomogeneous w (f j) (d j)) (g : Fin (N - c) → MvPolynomial (Fin N) k)
    (eg : Fin (N - c) → ℤ) (hg : ∀ j, g j ∈ wpiece (k := k) w (eg j)) :
    Matrix.det (Matrix.of fun (r l : Fin N) =>
        pderiv l (Sum.elim f g ((ciRowEquiv h).symm r))) ∈
      wpiece (k := k) w ((∑ j, (d j : ℤ)) + ∑ j, eg j - ∑ i, (w i : ℤ)) := by
  rw [← Matrix.det_transpose]
  have hF : ∀ r : Fin N, IsWeightedHomogeneous (wz w)
      (Sum.elim f g ((ciRowEquiv h).symm r))
      (Sum.elim (fun j => (d j : ℤ)) eg ((ciRowEquiv h).symm r)) := by
    intro r
    rcases (ciRowEquiv h).symm r with j | j
    · exact isWeightedHomogeneous_wz (hf j)
    · exact hg j
  have h1 := RationalOmega2.det_isWeightedHomogeneous (wz w)
    (Matrix.of fun (r l : Fin N) =>
      pderiv l (Sum.elim f g ((ciRowEquiv h).symm r))).transpose
    (fun r => Sum.elim (fun j => (d j : ℤ)) eg ((ciRowEquiv h).symm r)) (wz w)
    (fun l r => RationalOmega2.pderiv_isWeightedHomogeneous (wz w) l (hF r))
  have h2 : ∑ r, Sum.elim (fun j => (d j : ℤ)) eg ((ciRowEquiv h).symm r) =
      (∑ j, (d j : ℤ)) + ∑ j, eg j := by
    rw [Equiv.sum_comp (ciRowEquiv h).symm (Sum.elim (fun j => (d j : ℤ)) eg),
      Fintype.sum_sum_type]
    simp
  rw [h2] at h1
  exact h1

variable (ρ : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k] →ₗ[
    MvPolynomial (Fin N) k ⧸ I] (MvPolynomial (Fin N) k ⧸ I)) (h : c ≤ N)
  (hρ : ∀ g : Fin (N - c) → MvPolynomial (Fin N) k,
    ρ (exteriorPower.ιMulti (MvPolynomial (Fin N) k ⧸ I) (N - c)
      (fun j => KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I)
        (Ideal.Quotient.mk I (g j)))) =
      detSum (ciRowEquiv h) (fun j => gradI I (f j)) (fun j => gradI I (g j)))

include hρ in
theorem ciResidue_dx (φ : Fin (N - c) → Fin N) :
    ρ (exteriorPower.ιMulti (MvPolynomial (Fin N) k ⧸ I) (N - c)
      (fun j : Fin (N - c) => KaehlerDifferential.D k (MvPolynomial (Fin N) k ⧸ I)
        (Ideal.Quotient.mk I (X (φ j))))) = ciMinor h I f φ := by
  rw [hρ fun j => X (φ j), ciMinor_eq_bminor]
  simp only [gradI_X]
  rfl

include hρ in
/-- The residue map has degree `Σ d_j - Σ w_i`. -/
theorem ciResidue_deg (w : Fin N → ℕ) (d : Fin c → ℕ)
    (hf : ∀ j, IsWeightedHomogeneous w (f j) (d j))
    (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ I)) [GradedAlgebra 𝒜]
    (hx : ∀ i, Ideal.Quotient.mk I (X i) ∈ 𝒜 (w i)) (n : ℤ)
    (y : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k])
    (hy : y ∈ kaehlerTopPieceInt k 𝒜 (N - c) n) :
    ρ y ∈ natPieceInt 𝒜 (n + ((∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ))) := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : y = 0 := by
      simpa [kaehlerTopPieceInt, not_le.mpr hn] using hy
    rw [h0, map_zero]
    exact zero_mem _
  lift n to ℕ using hn
  rw [mem_kaehlerTopPieceInt_natCast] at hy
  refine AddSubgroup.closure_induction (p := fun y _ => ρ y ∈ natPieceInt 𝒜
    ((n : ℤ) + ((∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ)))) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, a, eb, b, ha, hb, hq, rfl⟩
    have ha' : a ∈ qPiece w I (q : ℤ) := by
      rw [qPiece_eq_natPieceInt w I 𝒜 hx, mem_natPieceInt_natCast]
      exact ha
    obtain ⟨pa, hpa, rfl⟩ := AddSubgroup.mem_map.mp ha'
    have hb' : ∀ j, ∃ g ∈ wpiece (k := k) w ((eb j : ℕ) : ℤ),
        Ideal.Quotient.mk I g = b j := by
      intro j
      have h3 : b j ∈ qPiece w I ((eb j : ℕ) : ℤ) := by
        rw [qPiece_eq_natPieceInt w I 𝒜 hx, mem_natPieceInt_natCast]
        exact hb j
      obtain ⟨g, hg, hgb⟩ := AddSubgroup.mem_map.mp h3
      exact ⟨g, hg, hgb⟩
    choose g hg hgb using hb'
    have hb'' : b = fun j => Ideal.Quotient.mk I (g j) := funext fun j => (hgb j).symm
    rw [map_smul, hb'', hρ g, detSum_eq_mk_det, ← qPiece_eq_natPieceInt w I 𝒜 hx]
    change Ideal.Quotient.mk I pa * Ideal.Quotient.mk I _ ∈ _
    rw [← map_mul]
    have hdet := det_mem_wpiece h w d hf g (fun j => ((eb j : ℕ) : ℤ)) hg
    have hmul := IsWeightedHomogeneous.mul hpa hdet
    have hdeg : (q : ℤ) + ((∑ j, (d j : ℤ)) + ∑ j, ((eb j : ℕ) : ℤ) - ∑ i, (w i : ℤ)) =
        (n : ℤ) + ((∑ j, (d j : ℤ)) - ∑ i, (w i : ℤ)) := by
      rw [← hq]
      push_cast
      ring
    rw [hdeg] at hmul
    exact mk_mem_qPiece w I hmul
  · rw [map_zero]
    exact zero_mem _
  · intro y y' _ _ hy hy'
    rw [map_add]
    exact add_mem hy hy'
  · intro y _ hy
    rw [map_neg]
    exact neg_mem hy

variable (hk : ∀ (φ : Fin (N - c) → Fin N)
    (y : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k]),
    ρ y = 0 → ciMinor h I f φ ^ (N - c + 1) • y = 0)

include hk in
/-- The kernel of the residue map is torsion for the radical of the ideal of minors. -/
theorem ciResidue_ker {g : MvPolynomial (Fin N) k ⧸ I}
    (hg : g ∈ (Ideal.span (Set.range (ciMinor h I f))).radical)
    (y : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k])
    (hy : ρ y = 0) : ∃ m : ℕ, g ^ m • y = 0 := by
  set A : Ideal (MvPolynomial (Fin N) k ⧸ I) :=
    LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial (Fin N) k ⧸ I) _ y) with hA
  have hle : Ideal.span (Set.range (ciMinor h I f)) ≤ A.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨φ, rfl⟩
    refine ⟨N - c + 1, ?_⟩
    rw [hA, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact hk φ y hy
  have hg' : g ∈ A.radical := by
    have := Ideal.radical_mono hle hg
    rwa [Ideal.radical_idem] at this
  obtain ⟨m, hm⟩ := hg'
  refine ⟨m, ?_⟩
  rwa [hA, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hm

include hρ in
/-- The residue map is surjective up to the radical of the ideal of minors. -/
theorem ciResidue_coker {g : MvPolynomial (Fin N) k ⧸ I}
    (hg : g ∈ (Ideal.span (Set.range (ciMinor h I f))).radical)
    (r : MvPolynomial (Fin N) k ⧸ I) :
    ∃ m : ℕ, ∃ y : ⋀[MvPolynomial (Fin N) k ⧸ I]^(N - c) Ω[(MvPolynomial (Fin N) k ⧸ I)⁄k],
      ρ y = g ^ m * r := by
  obtain ⟨m, hm⟩ := hg
  have hle : Ideal.span (Set.range (ciMinor h I f)) ≤ LinearMap.range ρ := by
    rw [Ideal.span_le]
    rintro _ ⟨φ, rfl⟩
    exact ⟨_, ciResidue_dx ρ h hρ φ⟩
  obtain ⟨y, hy⟩ := Ideal.mul_mem_right r _ (hle hm)
  exact ⟨m, y, hy⟩

end

theorem completeIntersectionTopFormGenerator : CompleteIntersectionTopFormGenerator.{u} := by
  intro k _ N c w d f hf h I hI 𝒜 _ hx hjac
  obtain ⟨ρ, hρ, hk⟩ := exists_ciResidue h hI
  have hrad : ∀ (e : ℕ) (x : MvPolynomial (Fin N) k ⧸ I), 0 < e → x ∈ 𝒜 e →
      x ∈ (Ideal.span (Set.range (ciMinor h I f))).radical := by
    intro e x he hxe
    have h1 := irrelevant_le_span_classes_ci k N w I 𝒜 hx
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 he hxe)
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨i, rfl⟩
    exact hjac i
  exact ⟨ρ, ciResidue_dx ρ h hρ, ciResidue_deg ρ h hρ w d hf 𝒜 hx,
    fun e x he hxe y hy => ciResidue_ker ρ h hk (hrad e x he hxe) y hy,
    fun e x he hxe r => ciResidue_coker ρ h hρ (hrad e x he hxe) r⟩

theorem completeIntersectionOmegaCechIff : CompleteIntersectionOmegaCechIff.{u} := by
  intro k _ N c w d f hf h I hI 𝒜 _ hx hjac n p hp
  obtain ⟨ρ, hρ, hk⟩ := exists_ciResidue h hI
  exact omegaCechDuality k _ 𝒜 (N - c) _ ρ (Fin N) _ w hx (ciResidue_deg ρ h hρ w d hf 𝒜 hx)
    (fun j y hy => ciResidue_ker ρ h hk (hjac j) y hy)
    (fun j r => ciResidue_coker ρ h hρ (hjac j) r) n p hp

end QHKernels.OmegaDuality

end
