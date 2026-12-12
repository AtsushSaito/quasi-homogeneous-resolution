module

/-
Foundations/GradedDuality/Hyp.lean — the top local cohomology of a weighted homogeneous hypersurface
`k[x]/(f)`: `dim [H^{N-1}_m(R)]_n = dim R_{d-σ-n}`, and `a(R) = d - σ`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Argument.  `j = d - σ - n`, `F = polyToLaurent f`, `Q_j` the polynomials of degree `j`.
For a cocycle `g` (`cechTopD g = F * u`, `u` of degree `n - d = -σ - j`) let `ρ g` be the
functional `p ↦ Res (p * u)` on `Q_j`.  Then `ρ g = 0` iff `g` is a coboundary (kernel of the
residue pairing, and exactness of the Čech complex of `P` at the last but one place), and the
image of `ρ` is the annihilator of `f * Q_{j-d}` (surjectivity of the residue pairing in degree
`j`, its kernel in degree `j - d`).  So the cohomology is the dual of `Q_j / f * Q_{j-d}`, which
is the degree-`j` part of `k[x]/(f)`.
-/
public import QHKernels.Foundations.GradedDuality.PolyTop
public import QHKernels.Foundations.GradedDuality.Cech
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

namespace QHKernels.GradedDuality

open QHKernels.Spec

universe u

variable {k : Type u} [Field k] {N : ℕ} {w : Fin N → ℕ}

/-- The weighted homogeneous polynomials of degree `j ∈ ℤ` (zero for `j < 0`). -/
noncomputable def polyPiece (k : Type u) [Field k] {N : ℕ} (w : Fin N → ℕ) (j : ℤ) :
    Submodule k (MvPolynomial (Fin N) k) :=
  if 0 ≤ j then MvPolynomial.weightedHomogeneousSubmodule k w j.toNat else ⊥

theorem isPolyPiece_polyPiece (w : Fin N → ℕ) (j : ℤ) : IsPolyPiece w (polyPiece k w j) j := by
  intro p
  unfold polyPiece
  split_ifs with h
  · rw [(isPolyPiece_weightedHomogeneousSubmodule w j.toNat) p]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    omega
  · rw [Submodule.mem_bot]
    constructor
    · rintro rfl a ha
      simp at ha
    · intro h'
      apply MvPolynomial.ext
      intro a
      by_contra hne
      have := h' a hne
      omega

theorem hypPiece_eq (f : MvPolynomial (Fin N) k) (j : ℤ) :
    hypPiece k w f j =
      Submodule.map (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap (polyPiece k w j) := by
  unfold hypPiece polyPiece
  split_ifs
  · rfl
  · rw [Submodule.map_bot]

theorem finite_polyPiece (hw : ∀ i, 0 < w i) (j : ℤ) : Module.Finite k ↥(polyPiece k w j) := by
  by_cases h : 0 ≤ j
  · have e : polyPiece k w j = MvPolynomial.weightedHomogeneousSubmodule k w j.toNat :=
      ite_eq_left h
    rw [e]
    exact Module.Finite.iff_fg.2
      (MvPolynomial.weightedHomogeneousSubmodule_fg k w (fun i => (hw i).ne') _)
  · have e : polyPiece k w j = ⊥ := ite_eq_right h
    rw [e]
    infer_instance

theorem exists_of_coeff_mul_ne_zero' {f r : MvPolynomial (Fin N) k} {a : Fin N →₀ ℕ}
    (h : (f * r).coeff a ≠ 0) : ∃ b c, b + c = a ∧ f.coeff b ≠ 0 ∧ r.coeff c ≠ 0 := by
  classical
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, Finset.mem_antidiagonal.1 hx, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

theorem mul_mem_polyPiece {d : ℕ} {f q : MvPolynomial (Fin N) k} {j : ℤ}
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hq : q ∈ polyPiece k w (j - d)) :
    f * q ∈ polyPiece k w j := by
  rw [isPolyPiece_polyPiece w j]
  intro a ha
  obtain ⟨b, c, rfl, hb, hc⟩ := exists_of_coeff_mul_ne_zero' ha
  have h1 := hf hb
  have h2 := (isPolyPiece_polyPiece w (j - d) q).1 hq c hc
  rw [map_add]
  push_cast
  omega

/-- A homogeneous multiple of `f` is `f` times a homogeneous polynomial. -/
theorem exists_mul_of_mem_span {d : ℕ} {f p : MvPolynomial (Fin N) k} {j : ℤ}
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hp : p ∈ polyPiece k w j)
    (hpf : p ∈ Ideal.span {f}) : ∃ q ∈ polyPiece k w (j - d), f * q = p := by
  classical
  obtain ⟨q0, rfl⟩ := Ideal.mem_span_singleton'.1 hpf
  let q : MvPolynomial (Fin N) k := AddMonoidAlgebra.ofCoeff
    (q0.coeff.filter fun b => ((Finsupp.weight w b : ℕ) : ℤ) = j - d)
  have hqc : ∀ b, q.coeff b = if ((Finsupp.weight w b : ℕ) : ℤ) = j - d then q0.coeff b else 0 :=
    fun b => Finsupp.filter_apply _ _ _
  have hq : q ∈ polyPiece k w (j - d) := by
    rw [isPolyPiece_polyPiece w (j - d)]
    intro b hb
    rw [hqc] at hb
    by_contra h
    simp [h] at hb
  refine ⟨q, hq, ?_⟩
  have hfq := mul_mem_polyPiece hf hq
  apply MvPolynomial.ext
  intro a
  by_cases ha : ((Finsupp.weight w a : ℕ) : ℤ) = j
  · have h1 : (f * (q0 - q)).coeff a = 0 := by
      by_contra hne
      obtain ⟨b, c, rfl, hb, hc⟩ := exists_of_coeff_mul_ne_zero' hne
      have h1 := hf hb
      rw [map_add] at ha
      push_cast at ha
      have h2 : ((Finsupp.weight w c : ℕ) : ℤ) = j - d := by omega
      apply hc
      change q0.coeff c - q.coeff c = 0
      rw [hqc, ite_eq_left h2, sub_self]
    have h2 : q0 * f = f * q + f * (q0 - q) := by ring
    rw [h2]
    change (f * q).coeff a = (f * q).coeff a + (f * (q0 - q)).coeff a
    rw [h1, add_zero]
  · have h1 : (f * q).coeff a = 0 := by
      by_contra hne
      exact ha ((isPolyPiece_polyPiece w j _).1 hfq a hne)
    have h2 : (q0 * f).coeff a = 0 := by
      by_contra hne
      exact ha ((isPolyPiece_polyPiece w j _).1 hp a hne)
    rw [h1, h2]

/-- The residue pairing as a linear map `L → Hom_k(Q, k)`, `z ↦ (p ↦ Res (p * z))`. -/
noncomputable def pairing (Q : Submodule k (MvPolynomial (Fin N) k)) :
    Laurent k N →ₗ[k] Module.Dual k ↥Q where
  toFun z :=
    { toFun := fun p => laurentResidue (polyToLaurent k N p.1 * z)
      map_add' := fun p q => by simp [laurentResidue, add_mul]
      map_smul' := fun c p => by simp [laurentResidue] }
  map_add' z z' := by ext p; simp [laurentResidue, mul_add]
  map_smul' c z := by ext p; simp [laurentResidue]

theorem pairing_apply (Q : Submodule k (MvPolynomial (Fin N) k)) (z : Laurent k N) (p : ↥Q) :
    pairing Q z p = laurentResidue (polyToLaurent k N p.1 * z) := rfl

theorem cechTopD_mul (F : Laurent k N) (g : Fin N → Laurent k N) :
    cechTopD k N (fun i => F * g i) = F * cechTopD k N g := by
  simp only [cechTopD_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm

section Main

variable {d : ℕ} {f : MvPolynomial (Fin N) k}

/-- The subspace `f * Q_{j-d}` of `Q_j`. -/
noncomputable def mulPiece (w : Fin N → ℕ) (f : MvPolynomial (Fin N) k) (d : ℕ) (j : ℤ) :
    Submodule k ↥(polyPiece k w j) :=
  Submodule.comap (polyPiece k w j).subtype
    (Submodule.map (LinearMap.mulLeft k f) (polyPiece k w (j - d)))

theorem mul_mem_piece {S : Set (Fin N)} {m n : ℤ}
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hm : m + d = n) {z : Laurent k N}
    (hz : z ∈ laurentPiece k w S m) : polyToLaurent k N f * z ∈ laurentPiece k w S n :=
  hm ▸ mul_mem_laurentPiece ((MvPolynomial.mem_weightedHomogeneousSubmodule k w d f).2 hf) hz

theorem mulLeft_polyToLaurent_injective (hf0 : f ≠ 0) :
    Function.Injective (fun u : Laurent k N => polyToLaurent k N f * u) :=
  mul_right_injective₀ ((map_ne_zero_iff _ polyToLaurent_injective).2 hf0)

theorem exists_of_mem_hypCocycles {n : ℤ} {g : Fin N → Laurent k N}
    (hg : g ∈ hypCocycles k w f d n) : ∃ u ∈ laurentPiece k w Set.univ (n - d),
      polyToLaurent k N f * u = cechTopD k N g ∧ ∀ i, g i ∈ laurentPiece k w {i}ᶜ n := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hg
  obtain ⟨u, hu, hFu⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h2)
  exact ⟨u, hu, hFu, fun i => (Submodule.mem_pi.1 h1) i trivial⟩

/-- The pairing with a cocycle kills the multiples of `f`. -/
theorem residue_eq_zero_of_mem_span {n : ℤ} {g : Fin N → Laurent k N}
    (hg : g ∈ hypCocycles k w f d n) {u : Laurent k N}
    (hFu : polyToLaurent k N f * u = cechTopD k N g) {p : MvPolynomial (Fin N) k}
    (hp : p ∈ Ideal.span {f}) : laurentResidue (polyToLaurent k N p * u) = 0 := by
  obtain ⟨_, _, _, hg1⟩ := exists_of_mem_hypCocycles hg
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  have h2 : polyToLaurent k N (q * f) * u = polyToLaurent k N q * cechTopD k N g := by
    rw [map_mul, ← hFu]; ring
  rw [h2]
  exact residue_mul_eq_zero_of_mem_topBoundary q (cechTopD_mem_topBoundary hg1)

/-- The pairing with a cocycle is zero on the polynomials of degree `j = d - σ - n` iff the
cocycle is a coboundary. -/
theorem residue_eq_zero_iff_mem_hypCoboundaries
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0) {n j : ℤ}
    (hj : j = (d : ℤ) - ∑ i, (w i : ℤ) - n) {Q : Submodule k (MvPolynomial (Fin N) k)}
    (hQ : IsPolyPiece w Q j) {g : Fin N → Laurent k N} (hg : g ∈ hypCocycles k w f d n)
    {u : Laurent k N} (hFu : polyToLaurent k N f * u = cechTopD k N g) :
    (∀ p ∈ Q, laurentResidue (polyToLaurent k N p * u) = 0) ↔
      g ∈ hypCoboundaries k w f d n := by
  have hm : n - d + j = -∑ i, (w i : ℤ) := by omega
  obtain ⟨u', hu', hFu', hg1⟩ := exists_of_mem_hypCocycles hg
  have huu : u' = u := mulLeft_polyToLaurent_injective hf0 (hFu'.trans hFu.symm)
  subst huu
  constructor
  · intro hu0
    have huB := mem_topBoundary_of_residue_eq_zero hQ hm hu' hu0
    obtain ⟨g', hg', hg'u⟩ := exists_cechTopD_eq huB
    have hg2 : ∀ i, g i - polyToLaurent k N f * g' i ∈ laurentPiece k w {i}ᶜ n :=
      fun i => sub_mem (hg1 i) (mul_mem_piece hf (by omega) (hg' i))
    have hg20 : cechTopD k N (fun i => g i - polyToLaurent k N f * g' i) = 0 := by
      have : (fun i => g i - polyToLaurent k N f * g' i) =
          g - fun i => polyToLaurent k N f * g' i := rfl
      rw [this, map_sub, cechTopD_mul, hg'u, hFu, sub_self]
    obtain ⟨h, hh, hhg⟩ := cech_exact _ hg2 hg20
    refine Submodule.mem_sup.2 ⟨cechPrevD k N h, Submodule.mem_map_of_mem
      ((Submodule.mem_pi).2 fun i _ => (Submodule.mem_pi).2 fun j _ => hh i j),
      fun i => polyToLaurent k N f * g' i,
      ⟨g', (Submodule.mem_pi).2 fun i _ => hg' i, rfl⟩, ?_⟩
    rw [hhg]
    funext i
    simp
  · intro hB p _
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hB
    obtain ⟨h, -, rfl⟩ := Submodule.mem_map.1 hy1
    obtain ⟨g', hg', rfl⟩ := Submodule.mem_map.1 hy2
    have h1 : polyToLaurent k N f * u' = polyToLaurent k N f * cechTopD k N g' := by
      rw [hFu, map_add, cechTopD_cechPrevD, zero_add]
      exact cechTopD_mul _ _
    rw [mulLeft_polyToLaurent_injective hf0 h1]
    exact residue_mul_eq_zero_of_mem_topBoundary p
      (cechTopD_mem_topBoundary fun i => (Submodule.mem_pi.1 hg') i trivial)

/-- Every functional on the polynomials of degree `j = d - σ - n` that kills the multiples of
`f` is the pairing with a cocycle. -/
theorem exists_cocycle_of_dual (hw : ∀ i, 0 < w i)
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) {n j : ℤ}
    (hj : j = (d : ℤ) - ∑ i, (w i : ℤ) - n) {Q : Submodule k (MvPolynomial (Fin N) k)}
    (hQ : IsPolyPiece w Q j) (φ : Module.Dual k ↥Q)
    (hφ : ∀ p : ↥Q, p.1 ∈ Ideal.span {f} → φ p = 0) :
    ∃ g ∈ hypCocycles k w f d n, ∃ u, polyToLaurent k N f * u = cechTopD k N g ∧
      ∀ p, φ p = laurentResidue (polyToLaurent k N p.1 * u) := by
  have hm : n - d + j = -∑ i, (w i : ℤ) := by omega
  have hm' : n + (j - d) = -∑ i, (w i : ℤ) := by omega
  have hQ' := isPolyPiece_polyPiece (k := k) w (j - d)
  obtain ⟨u, hu, hφu⟩ := duality_surjective hw hQ hm φ
  have hFu : polyToLaurent k N f * u ∈ laurentPiece k w Set.univ n :=
    mul_mem_piece hf (by omega) hu
  have hFuB : polyToLaurent k N f * u ∈ topBoundary k w n := by
    refine mem_topBoundary_of_residue_eq_zero hQ' hm' hFu fun q hq => ?_
    have hfq : f * q ∈ Q :=
      (hQ _).2 ((isPolyPiece_polyPiece w j _).1 (mul_mem_polyPiece hf hq))
    have h1 := hφ ⟨f * q, hfq⟩ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
    rw [hφu] at h1
    have h2 : polyToLaurent k N q * (polyToLaurent k N f * u) =
        polyToLaurent k N (f * q) * u := by rw [map_mul]; ring
    rw [h2]
    exact h1
  obtain ⟨g, hg, hgu⟩ := exists_cechTopD_eq hFuB
  exact ⟨g, Submodule.mem_inf.2 ⟨(Submodule.mem_pi).2 fun i _ => hg i,
    Submodule.mem_comap.2 ⟨u, hu, hgu.symm⟩⟩, u, hgu.symm, hφu⟩

/-- The cohomology is the dual of `Q_j / f * Q_{j-d}`, `j = d - σ - n`. -/
theorem hyp_equiv_dualAnnihilator (hw : ∀ i, 0 < w i)
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hf0 : f ≠ 0) (n j : ℤ)
    (hj : j = (d : ℤ) - ∑ i, (w i : ℤ) - n) :
    Nonempty (HypTopLocalCoh k w f d n ≃ₗ[k] ↥(mulPiece w f d j).dualAnnihilator) := by
  classical
  have hQ := isPolyPiece_polyPiece (k := k) w j
  have hinj := mulLeft_polyToLaurent_injective (k := k) (N := N) hf0
  obtain ⟨Finv, hFinv⟩ := (LinearMap.mulLeft k (polyToLaurent k N f)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have hFinv' : ∀ u, Finv (polyToLaurent k N f * u) = u := fun u => LinearMap.congr_fun hFinv u
  let ρ : (Fin N → Laurent k N) →ₗ[k] Module.Dual k ↥(polyPiece k w j) :=
    (pairing (polyPiece k w j)).comp (Finv.comp (cechTopD k N))
  have hρ : ∀ g u, polyToLaurent k N f * u = cechTopD k N g →
      ρ g = pairing (polyPiece k w j) u := by
    intro g u hFu
    change pairing (polyPiece k w j) (Finv (cechTopD k N g)) = _
    rw [← hFu, hFinv']
  have hker : ∀ g ∈ hypCocycles k w f d n, ρ g = 0 ↔ g ∈ hypCoboundaries k w f d n := by
    intro g hg
    obtain ⟨u, -, hFu, -⟩ := exists_of_mem_hypCocycles hg
    rw [hρ g u hFu, ← residue_eq_zero_iff_mem_hypCoboundaries hf hf0 hj hQ hg hFu]
    constructor
    · intro h0 p hp
      exact LinearMap.congr_fun h0 ⟨p, hp⟩
    · intro h0
      ext p
      exact h0 p.1 p.2
  have hrange : ∀ φ, φ ∈ (mulPiece w f d j).dualAnnihilator ↔
      ∃ g ∈ hypCocycles k w f d n, ρ g = φ := by
    intro φ
    constructor
    · intro hφ
      have hφ' : ∀ p : ↥(polyPiece k w j), p.1 ∈ Ideal.span {f} → φ p = 0 := by
        intro p hp
        obtain ⟨q, hq, hqp⟩ := exists_mul_of_mem_span hf p.2 hp
        exact (Submodule.mem_dualAnnihilator φ).1 hφ p ⟨q, hq, hqp⟩
      obtain ⟨g, hg, u, hFu, hφu⟩ := exists_cocycle_of_dual hw hf hj hQ φ hφ'
      refine ⟨g, hg, ?_⟩
      rw [hρ g u hFu]
      ext p
      rw [pairing_apply, hφu]
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨u, -, hFu, -⟩ := exists_of_mem_hypCocycles hg
      rw [hρ g u hFu, Submodule.mem_dualAnnihilator]
      rintro ⟨p, hp⟩ hpW
      obtain ⟨q, hq, hqp⟩ := hpW
      have hqp' : f * q = p := hqp
      rw [pairing_apply]
      exact residue_eq_zero_of_mem_span hg hFu
        (hqp' ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
  let ρZ := ρ.domRestrict (hypCocycles k w f d n)
  have hkerZ : LinearMap.ker ρZ =
      Submodule.comap (hypCocycles k w f d n).subtype (hypCoboundaries k w f d n) := by
    ext ⟨g, hg⟩
    exact hker g hg
  have hrangeZ : LinearMap.range ρZ = (mulPiece w f d j).dualAnnihilator := by
    ext φ
    rw [hrange φ, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hkerZ.symm).trans ρZ.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ hrangeZ)⟩

/-- `Q_j / f * Q_{j-d}` is the degree-`j` part of `k[x]/(f)`. -/
theorem quot_mulPiece_equiv_hypPiece (hf : MvPolynomial.IsWeightedHomogeneous w f d) (j : ℤ) :
    Nonempty ((↥(polyPiece k w j) ⧸ mulPiece w f d j) ≃ₗ[k] ↥(hypPiece k w f j)) := by
  let μ : ↥(polyPiece k w j) →ₗ[k] (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.comp (polyPiece k w j).subtype
  have hker : LinearMap.ker μ = mulPiece w f d j := by
    ext ⟨p, hp⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {f}) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨q, hq, hqp⟩ := exists_mul_of_mem_span hf hp h
      exact ⟨q, hq, hqp⟩
    · rintro ⟨q, -, hqp⟩
      have hqp' : f * q = p := hqp
      rw [← hqp']
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
  have hrange : LinearMap.range μ = hypPiece k w f j := by
    rw [hypPiece_eq, LinearMap.range_comp, Submodule.range_subtype]
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans μ.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ hrange)⟩

theorem hypersurfaceTopLocalCohDim : HypersurfaceTopLocalCohDim.{u} := by
  intro k _ N w hw d f hf hf0 n
  obtain ⟨E1⟩ := hyp_equiv_dualAnnihilator hw hf hf0 n _ rfl
  obtain ⟨E2⟩ := quot_mulPiece_equiv_hypPiece (k := k) hf ((d : ℤ) - ∑ i, (w i : ℤ) - n)
  have := finite_polyPiece (k := k) hw ((d : ℤ) - ∑ i, (w i : ℤ) - n)
  refine ⟨Module.Finite.equiv E1.symm, Module.Finite.equiv E2, ?_⟩
  rw [E1.finrank_eq, ← E2.finrank_eq,
    ← (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq, Subspace.dual_finrank_eq]

theorem eq_zero_of_mem_polyPiece_neg {j : ℤ} (hj : j < 0) {q : MvPolynomial (Fin N) k}
    (hq : q ∈ polyPiece k w j) : q = 0 := by
  apply MvPolynomial.ext
  intro a
  by_contra hne
  have := (isPolyPiece_polyPiece w j q).1 hq a hne
  omega

theorem one_mem_polyPiece_zero : (1 : MvPolynomial (Fin N) k) ∈ polyPiece k w 0 := by
  have := monomial_mem_of_isPolyPiece (isPolyPiece_polyPiece (k := k) w 0) (a := 0)
    (by simp) (1 : k)
  exact this

/-- For `d > 0` and positive weights the degree-`0` part of `k[x]/(f)` is `k`. -/
theorem finrank_hypPiece_zero (hw : ∀ i, 0 < w i)
    (hf : MvPolynomial.IsWeightedHomogeneous w f d) (hd : 0 < d) :
    Module.finrank k ↥(hypPiece k w f 0) = 1 := by
  have hne : (1 : MvPolynomial (Fin N) k ⧸ Ideal.span {f}) ≠ 0 := by
    intro h
    have h1 : (1 : MvPolynomial (Fin N) k) ∈ Ideal.span {f} :=
      Ideal.Quotient.eq_zero_iff_mem.1 h
    obtain ⟨q, hq, hq1⟩ := exists_mul_of_mem_span hf one_mem_polyPiece_zero h1
    rw [eq_zero_of_mem_polyPiece_neg (by omega) hq, mul_zero] at hq1
    exact zero_ne_one hq1
  have hspan : hypPiece k w f 0 = Submodule.span k {1} := by
    rw [hypPiece_eq]
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      have hpC : p = MvPolynomial.C (p.coeff 0) := by
        classical
        apply MvPolynomial.ext
        intro a
        rw [MvPolynomial.coeff_C]
        split_ifs with h
        · rw [h]
        · by_contra hne'
          have h0 := (isPolyPiece_polyPiece w 0 p).1 hp a hne'
          have h1 : laurentDeg w (up a) = 0 := by rw [laurentDeg_up]; exact h0
          apply h
          ext i
          rw [laurentDeg, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by simp only [up_apply]; positivity)] at h1
          have h2 := h1 i (Finset.mem_univ i)
          have h3 := hw i
          simp only [up_apply] at h2
          have h4 : (w i : ℤ) ≠ 0 := by omega
          have h5 := (mul_eq_zero.1 h2).resolve_left h4
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
      rw [hpC, ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      change Ideal.Quotient.mk (Ideal.span {f}) 1 = 1
      rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨1, one_mem_polyPiece_zero, rfl⟩
  rw [hspan]
  exact finrank_span_singleton hne

theorem hypersurfaceAInvariant : HypersurfaceAInvariant.{u} := by
  intro k _ N w hw d f hf hf0
  refine ⟨fun n hn => ?_, fun hd => ?_⟩
  · obtain ⟨hfin, -, hrank⟩ := hypersurfaceTopLocalCohDim k N w hw d f hf hf0 n
    have h0 : hypPiece k w f ((d : ℤ) - ∑ i, (w i : ℤ) - n) = ⊥ := by
      unfold hypPiece
      exact ite_eq_right (by omega)
    rw [h0, finrank_bot] at hrank
    have hs : Subsingleton (HypTopLocalCoh k w f d n) := Module.finrank_zero_iff.1 hrank
    intro g hg
    have h1 : (Submodule.Quotient.mk ⟨g, hg⟩ : HypTopLocalCoh k w f d n) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero (Submodule.comap (hypCocycles k w f d n).subtype
      (hypCoboundaries k w f d n))).1 h1
  · obtain ⟨-, -, hrank⟩ :=
      hypersurfaceTopLocalCohDim k N w hw d f hf hf0 ((d : ℤ) - ∑ i, (w i : ℤ))
    rw [hrank, sub_self]
    exact finrank_hypPiece_zero hw hf hd

theorem hypersurfaceResidueDuality : HypersurfaceResidueDuality.{u} := by
  intro k _ N w hw d f hf hf0 n e he
  have hQ := isPolyPiece_weightedHomogeneousSubmodule (K := k) w e
  refine ⟨fun g hg => ?_, fun g hg u hFu => ⟨fun p hp => residue_eq_zero_of_mem_span hg hFu hp,
    residue_eq_zero_iff_mem_hypCoboundaries hf hf0 he hQ hg hFu⟩,
    fun φ hφ => exists_cocycle_of_dual hw hf he hQ φ hφ⟩
  obtain ⟨u, -, hFu, -⟩ := exists_of_mem_hypCocycles hg
  exact ⟨u, hFu, fun u' hu' => mulLeft_polyToLaurent_injective hf0 (hu'.trans hFu.symm)⟩

/-- No non-zero polynomial of degree `j` pairs to zero with all Laurent polynomials of degree
`-σ - j`. -/
theorem eq_zero_of_residue_eq_zero {Q : Submodule k (MvPolynomial (Fin N) k)} {j m : ℤ}
    (hQ : IsPolyPiece w Q j) (hm : m + j = -∑ i, (w i : ℤ)) {p : MvPolynomial (Fin N) k}
    (hp : p ∈ Q)
    (h : ∀ z ∈ laurentPiece k w Set.univ m, laurentResidue (polyToLaurent k N p * z) = 0) :
    p = 0 := by
  apply MvPolynomial.ext
  intro a
  change p.coeff a = 0
  by_contra hne
  have h0 := (hQ p).1 hp a hne
  have h1 := h (AddMonoidAlgebra.single ((fun _ => -1) - up a) 1)
    (single_mem_laurentPiece (fun i hi => absurd trivial hi)
      (by rw [laurentDeg_neg_one_sub_up]; omega) _)
  rw [residue_mul_single] at h1
  exact hne h1

theorem hypersurfaceTopCechVanishes : HypersurfaceTopCechVanishes.{u} := by
  intro k _ N w hw d f hf hf0 n z hz
  obtain ⟨e, he⟩ : ∃ e : ℤ, n + e = -∑ i, (w i : ℤ) := ⟨-∑ i, (w i : ℤ) - n, by omega⟩
  have hQ := isPolyPiece_polyPiece (k := k) w e
  have hQ2 := isPolyPiece_polyPiece (k := k) w (e + d)
  have := finite_polyPiece (k := k) hw e
  let Φ : Submodule k (Module.Dual k ↥(polyPiece k w e)) :=
    Submodule.map ((pairing (polyPiece k w e)).comp (LinearMap.mulLeft k (polyToLaurent k N f)))
      (laurentPiece k w Set.univ (n - d))
  have h1 : Φ.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    rw [Submodule.mem_dualCoannihilator] at hp
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hfp : f * p.1 ∈ polyPiece k w (e + d) :=
      mul_mem_polyPiece hf (by rw [add_sub_cancel_right]; exact p.2)
    have h0 : f * p.1 = 0 := by
      refine eq_zero_of_residue_eq_zero hQ2 (m := n - d) (by omega) hfp fun u hu => ?_
      have h2 := hp _ (Submodule.mem_map_of_mem hu)
      have h3 : polyToLaurent k N (f * p.1) * u =
          polyToLaurent k N p.1 * (polyToLaurent k N f * u) := by rw [map_mul]; ring
      rw [h3]
      exact h2
    exact (mul_eq_zero.1 h0).resolve_left hf0
  have hΦ : Φ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ), h1,
      Submodule.dualAnnihilator_bot]
  have hzΦ : pairing (polyPiece k w e) z ∈ Φ := hΦ ▸ Submodule.mem_top
  obtain ⟨u, hu, huz⟩ := Submodule.mem_map.1 hzΦ
  refine ⟨u, hu, ?_⟩
  refine mem_topBoundary_of_residue_eq_zero hQ he
    (sub_mem hz (mul_mem_piece hf (by omega) hu)) fun p hp => ?_
  have h4 := LinearMap.congr_fun huz ⟨p, hp⟩
  change laurentResidue (polyToLaurent k N p * (polyToLaurent k N f * u)) =
    laurentResidue (polyToLaurent k N p * z) at h4
  rw [mul_sub]
  simp only [laurentResidue] at h4 ⊢
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h4, sub_self]

end Main

end QHKernels.GradedDuality
