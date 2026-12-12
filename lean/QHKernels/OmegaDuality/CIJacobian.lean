module

/-
OmegaDuality/CIJacobian.lean — `Spec.CompleteIntersectionJacobianOfSmooth`: for a weakly regular
sequence `f_1..f_c` in `P = k[x_1..x_N]`, `R = P/(f)`, if `R[1/g]` is smooth over the field `k`
then a power of `g` lies in the ideal of the bordered Jacobian minors.

Proof.  `Q = P[1/G] → S = R[1/g]` is a surjection of formally smooth `k`-algebras with kernel
`(f)Q`, so `I/I² → S ⊗ Ω_Q` has a retraction; the classes of the `f_j` are a basis of `I/I²` (the
sequence is weakly regular in `Q`: OmegaDuality/Syzygy.lean), which gives a right inverse of the
Jacobian matrix over `S`; then OmegaDuality/MinorUnit.lean.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.OmegaDualityCI
public import QHKernels.OmegaDuality.CIResidue
public import QHKernels.OmegaDuality.MinorUnit
public import QHKernels.OmegaDuality.Syzygy
public import QHKernels.RationalOmega.Jacobian
public import Mathlib.RingTheory.Regular.Flat

@[expose] public section

namespace QHKernels.OmegaDuality

open KaehlerDifferential TensorProduct QHKernels.Spec

universe u

/-- Abstract Jacobian criterion: `Q → S` a surjection of formally smooth `k`-algebras with kernel
`(F_1..F_c)` such that `Σ a_j F_j ∈ I²` forces `a_j ∈ I`, and `D F_j = Σ_i V j i • D (x i)`.
Then the matrix `V` has a right inverse over `S`. -/
theorem exists_rightInverse_of_formallySmooth
    {k Q S ι : Type*} [CommRing k] [CommRing Q] [CommRing S] [Algebra k Q] [Algebra k S]
    [Algebra Q S] [IsScalarTower k Q S] [Algebra.FormallySmooth k Q]
    [Algebra.FormallySmooth k S] [Fintype ι] {c : ℕ}
    (hs : Function.Surjective (algebraMap Q S)) (F : Fin c → Q)
    (hker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range F))
    (hrel : ∀ a : Fin c → Q, ∑ j, a j * F j ∈ Ideal.span (Set.range F) ^ 2 →
      ∀ j, a j ∈ Ideal.span (Set.range F))
    (x : ι → Q) (V : Fin c → ι → Q) (hD : ∀ j, D k Q (F j) = ∑ i, V j i • D k Q (x i)) :
    ∃ C : ι → Fin c → S, ∀ j j',
      ∑ i, algebraMap Q S (V j i) * C i j' = if j = j' then 1 else 0 := by
  classical
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hs).mp inferInstance
  have hFI : ∀ j, F j ∈ RingHom.ker (algebraMap Q S) := fun j => by
    rw [hker]
    exact Ideal.subset_span ⟨j, rfl⟩
  let tc : Fin c → (RingHom.ker (algebraMap Q S)).Cotangent := fun j =>
    (RingHom.ker (algebraMap Q S)).toCotangent ⟨F j, hFI j⟩
  have gen : ∀ z : (RingHom.ker (algebraMap Q S)).Cotangent,
      ∃ b : Fin c → Q, z = ∑ j, b j • tc j := by
    intro z
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun Q).mp (hker ▸ hy)
    refine ⟨b, ?_⟩
    have hsub : (⟨y, hy⟩ : RingHom.ker (algebraMap Q S)) =
        ∑ j, b j • (⟨F j, hFI j⟩ : RingHom.ker (algebraMap Q S)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hb.symm
    rw [hsub, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  choose Cq hC using fun i => gen (l (1 ⊗ₜ D k Q (x i)))
  have h1 : ∀ j, tc j = ∑ j', (∑ i, V j i * Cq i j') • tc j' := by
    intro j
    have h := congr($hl (tc j))
    rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, LinearMap.id_apply, hD,
      tmul_sum, map_sum] at h
    conv_lhs => rw [← h]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_smul, map_smul, hC, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j' _ => (mul_smul _ _ _).symm
  have h2 : ∀ j j', (if j = j' then 1 else 0) - ∑ i, V j i * Cq i j' ∈
      Ideal.span (Set.range F) := by
    intro j
    refine hrel _ ?_
    rw [← hker]
    have hmem : ∑ j', ((if j = j' then 1 else 0) - ∑ i, V j i * Cq i j') * F j' ∈
        RingHom.ker (algebraMap Q S) :=
      sum_mem fun j' _ => Ideal.mul_mem_left _ _ (hFI j')
    rw [← Ideal.toCotangent_eq_zero _ ⟨_, hmem⟩]
    have hsub : (⟨_, hmem⟩ : RingHom.ker (algebraMap Q S)) =
        ∑ j', ((if j = j' then 1 else 0) - ∑ i, V j i * Cq i j') •
          (⟨F j', hFI j'⟩ : RingHom.ker (algebraMap Q S)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      rfl
    rw [hsub, map_sum]
    have h3 : ∀ j', (RingHom.ker (algebraMap Q S)).toCotangent
        (((if j = j' then 1 else 0) - ∑ i, V j i * Cq i j') •
          (⟨F j', hFI j'⟩ : RingHom.ker (algebraMap Q S))) =
        (if j = j' then tc j' else 0) - (∑ i, V j i * Cq i j') • tc j' := by
      intro j'
      rw [map_smul, sub_smul]
      split_ifs
      · rw [one_smul]
      · rw [zero_smul]
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← h1 j, sub_self]
  refine ⟨fun i j' => algebraMap Q S (Cq i j'), fun j j' => ?_⟩
  have h4 := h2 j j'
  rw [← hker, RingHom.mem_ker, map_sub, map_sum, sub_eq_zero] at h4
  simp only [map_mul] at h4
  rw [← h4]
  split_ifs <;> simp

theorem completeIntersectionJacobianOfSmooth : CompleteIntersectionJacobianOfSmooth.{u} := by
  intro k _ N c f hreg h I hI g hsm
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hgu : IsUnit ((algebraMap (MvPolynomial (Fin N) k ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I G))).comp (Ideal.Quotient.mk I) G) :=
    IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I G)
  let _ : Algebra (Localization.Away G) (Localization.Away (Ideal.Quotient.mk I G)) :=
    (IsLocalization.Away.lift (S := Localization.Away G) G hgu).toAlgebra
  have hφ : ∀ p : MvPolynomial (Fin N) k,
      algebraMap (Localization.Away G) (Localization.Away (Ideal.Quotient.mk I G))
        (algebraMap _ (Localization.Away G) p) =
      algebraMap (MvPolynomial (Fin N) k ⧸ I) _ (Ideal.Quotient.mk I p) :=
    fun p => IsLocalization.Away.lift_eq G hgu p
  have : IsScalarTower k (Localization.Away G)
      (Localization.Away (Ideal.Quotient.mk I G)) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin N) k) (Localization.Away G), hφ,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin N) k ⧸ I)
        (Localization.Away (Ideal.Quotient.mk I G))]
    rfl
  have : Algebra.FormallySmooth k (Localization.Away (Ideal.Quotient.mk I G)) :=
    hsm.formallySmooth
  have hGu : IsUnit (algebraMap (MvPolynomial (Fin N) k) (Localization.Away G) G) :=
    IsLocalization.Away.algebraMap_isUnit G
  have hs : Function.Surjective (algebraMap (Localization.Away G)
      (Localization.Away (Ideal.Quotient.mk I G))) := by
    intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk I G) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨u, hu⟩ := hGu.pow n
    refine ⟨algebraMap _ (Localization.Away G) p * ↑u⁻¹, ?_⟩
    have hu' : algebraMap (Localization.Away G)
        (Localization.Away (Ideal.Quotient.mk I G)) ↑u =
        algebraMap _ _ (Ideal.Quotient.mk I G) ^ n := by
      rw [hu, ← map_pow, hφ, map_pow, map_pow]
    apply ((hgu.pow n).mul_left_inj).mp
    rw [RingHom.comp_apply] at *
    rw [ha, ← hu', ← map_mul, mul_assoc, Units.inv_mul, mul_one, hφ]
  let F : Fin c → Localization.Away G := fun j =>
    algebraMap (MvPolynomial (Fin N) k) (Localization.Away G) (f j)
  have hmap : Ideal.span (Set.range F) =
      I.map (algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)) := by
    rw [hI, Ideal.map_span, ← Set.range_comp]
    rfl
  have hker : RingHom.ker (algebraMap (Localization.Away G)
      (Localization.Away (Ideal.Quotient.mk I G))) = Ideal.span (Set.range F) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj G w
      have h0 : algebraMap (MvPolynomial (Fin N) k ⧸ I)
          (Localization.Away (Ideal.Quotient.mk I G)) (Ideal.Quotient.mk I p) = 0 := by
        rw [← hφ, ← hp, map_mul, RingHom.mem_ker.mp hw, zero_mul]
      rw [IsLocalization.map_eq_zero_iff
        (Submonoid.powers (Ideal.Quotient.mk I G))] at h0
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := h0
      change Ideal.Quotient.mk I G ^ m * Ideal.Quotient.mk I p = 0 at hm
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
      rw [← Ideal.mul_unit_mem_iff_mem _ (hGu.pow (n + m))]
      rw [pow_add, ← mul_assoc, hp, mul_comm, ← map_pow, ← map_mul, hmap]
      exact Ideal.mem_map_of_mem _ hm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ,
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_of_span hI j), map_zero]
  have hregQ : RingTheory.Sequence.IsWeaklyRegular (Localization.Away G) (List.ofFn F) := by
    have h1 := RingTheory.Sequence.IsWeaklyRegular.of_isLocalization (Localization.Away G)
      (Submonoid.powers G) hreg
    rw [List.map_ofFn] at h1
    exact h1
  have hD : ∀ j, D k (Localization.Away G) (F j) =
      ∑ l, algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)
          (MvPolynomial.pderiv l (f j)) •
        D k (Localization.Away G) (algebraMap (MvPolynomial (Fin N) k) _ (MvPolynomial.X l)) := by
    intro j
    have h1 := congr(KaehlerDifferential.map k k (MvPolynomial (Fin N) k) (Localization.Away G)
      $(RationalOmega.mvPolynomial_D_eq_sum_pderiv k (f j)))
    simpa only [map_D, map_sum, map_smul, algebraMap_smul] using h1
  obtain ⟨C, hC⟩ := exists_rightInverse_of_formallySmooth (k := k) hs F hker
    (mem_of_sum_mem_sq F (hreg_of_isWeaklyRegular F hregQ))
    (fun l => algebraMap (MvPolynomial (Fin N) k) (Localization.Away G) (MvPolynomial.X l))
    (fun j l => algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)
      (MvPolynomial.pderiv l (f j))) hD
  have htop := span_bminor_eq_top (ciRowEquiv h)
    (fun j l => algebraMap (Localization.Away G) (Localization.Away (Ideal.Quotient.mk I G))
      (algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)
        (MvPolynomial.pderiv l (f j)))) C hC
  refine RationalOmega.exists_pow_mem_of_one_mem_map_away
    (S := Localization.Away (Ideal.Quotient.mk I G)) _ _ ?_
  rw [Ideal.map_span, ← Set.range_comp]
  have hb : (algebraMap (MvPolynomial (Fin N) k ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I G))) ∘ ciMinor h I f =
      bminor (ciRowEquiv h)
        (fun j l => algebraMap (Localization.Away G) (Localization.Away (Ideal.Quotient.mk I G))
          (algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)
            (MvPolynomial.pderiv l (f j)))) := by
    funext φ
    rw [Function.comp_apply, ciMinor, RingHom.map_det]
    refine congrArg Matrix.det ?_
    ext r l
    change algebraMap (MvPolynomial (Fin N) k ⧸ I) (Localization.Away (Ideal.Quotient.mk I G))
        (Sum.elim (fun (j : Fin c) (l : Fin N) =>
            Ideal.Quotient.mk I (MvPolynomial.pderiv l (f j)))
          (fun j : Fin (N - c) => Pi.single (φ j) (1 : MvPolynomial (Fin N) k ⧸ I))
          ((ciRowEquiv h).symm r) l) =
      Sum.elim (fun (j : Fin c) (l : Fin N) =>
          algebraMap (Localization.Away G) (Localization.Away (Ideal.Quotient.mk I G))
            (algebraMap (MvPolynomial (Fin N) k) (Localization.Away G)
              (MvPolynomial.pderiv l (f j))))
        (fun j : Fin (N - c) => Pi.single (φ j)
          (1 : Localization.Away (Ideal.Quotient.mk I G))) ((ciRowEquiv h).symm r) l
    rcases (ciRowEquiv h).symm r with j | j
    · exact (hφ _).symm
    · simp only [Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  rw [hb, htop]
  trivial

end QHKernels.OmegaDuality

end
