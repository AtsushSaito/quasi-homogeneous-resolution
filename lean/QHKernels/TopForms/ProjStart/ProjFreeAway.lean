module

/-
TopForms/ProjStart/ProjFreeAway.lean — the local step of `Spec.FreeTopForm`.  For a graded algebra
`B`, `C = B_0`, and `p = ∏ a_i c_i` (`a_i ∈ B_{b i}`, `c_i ∈ B_{-b i}`): the exterior powers of
the differentials of `B_p` and of `(B_p)_0 = C_p` are localisations of those of `B` and `C`; in
`B_p` the `a_i` are homogeneous units, so `Spec.GradedUnitsTopForm` (a hypothesis here) applies
to `B_p`.  Result (`datum_local`): the three facts about the maps
`η ↦ η ∧ c'_1 da'_1 ∧ … ∧ c'_n da'_n` which hold up to a power of `p`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.ProjStart.ProjFreeLocal
public import QHKernels.TopForms.Chain.TopPiece
public import QHKernels.Resolution.M2Graded
public import QHKernels.Foundations.Differentials.Exterior
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v

section Loc

variable (k C R : Type*) [CommRing k] [CommRing C] [CommRing R] [Algebra k C] [Algebra k R]
  [Algebra C R] [IsScalarTower k C R]

/-- `⋀^m Ω_{C/k} → ⋀^m Ω_{R/k}` is a localisation of modules if `C → R` is a localisation. -/
theorem algExtMap_isLocalizedModule (S : Submonoid C) [IsLocalization S R] (m : ℕ) :
    IsLocalizedModule S (algExtMap k C R m) :=
  QHKernels.Omega.isLocalizedModule_exteriorPower_aux S (KaehlerDifferential.map k k C R) m
    (LinearEquiv.refl R (⋀[R]^m Ω[R⁄k])) (algExtMap k C R m) (fun v => algExtMap_ιMulti k C R m v)

/-- `algExtMap` of a degree-preserving map preserves the pieces. -/
theorem algExtMap_mem_piece {ι : Type*} [AddCommMonoid ι] {σ σ' : Type*} [SetLike σ C]
    [SetLike σ' R] (𝒜 : ι → σ) (𝒜' : ι → σ')
    (hmap : ∀ (m : ι) (x : C), x ∈ 𝒜 m → algebraMap C R x ∈ 𝒜' m) (d : ℕ) (e : ι)
    (y : ⋀[C]^d Ω[C⁄k]) (hy : y ∈ kaehlerTopPiece k 𝒜 d e) :
    algExtMap k C R d y ∈ kaehlerTopPiece k 𝒜' d e := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => algExtMap k C R d y ∈ kaehlerTopPiece k 𝒜' d e) ?_ ?_ ?_ ?_ hy
  · rintro y ⟨q, a, e', w, ha, hw, hq, rfl⟩
    rw [algExtMap_gen]
    exact AddSubgroup.subset_closure ⟨q, algebraMap C R a, e', fun j => algebraMap C R (w j),
      hmap _ _ ha, fun j => hmap _ _ (hw j), hq, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]; exact add_mem h h'
  · intro y _ h
    rw [map_neg]; exact neg_mem h

end Loc

section Away

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (ℬ : ι → Submodule k B) [GradedAlgebra ℬ]
  {p : B} (hp : p ∈ ℬ 0)

/-- The map `B_0 → (B_p)_0`. -/
noncomputable def awayZeroHom : SetLike.GradeZero.subalgebra ℬ →ₐ[k]
    SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp) :=
  ((IsScalarTower.toAlgHom k B (Localization.Away p)).comp
    (SetLike.GradeZero.subalgebra ℬ).val).codRestrict _
    (fun x => RouteC.algebraMap_mem_awayPiece ℬ hp x.2)

theorem invSelf_mem_awayPiece :
    (IsLocalization.Away.invSelf p : Localization.Away p) ∈ RouteC.awayPiece ℬ hp 0 := by
  refine ⟨1, 1, by simpa using SetLike.GradedOne.one_mem (A := ℬ), ?_⟩
  rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

/-- `(B_p)_0` is the localisation of `B_0` at `p`. -/
theorem awayZero_isLocalization :
    @IsLocalization.Away (SetLike.GradeZero.subalgebra ℬ) _ ⟨p, hp⟩
      (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) _
      (awayZeroHom ℬ hp).toRingHom.toAlgebra := by
  let _ : Algebra (SetLike.GradeZero.subalgebra ℬ)
      (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) :=
    (awayZeroHom ℬ hp).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, N, rfl⟩
    rw [map_pow]
    refine IsUnit.pow _ ?_
    refine IsUnit.of_mul_eq_one ⟨IsLocalization.Away.invSelf p, invSelf_mem_awayPiece ℬ hp⟩
      (Subtype.ext ?_)
    exact IsLocalization.Away.mul_invSelf p
  · intro z
    obtain ⟨N, a, ha, hza⟩ := z.2
    rw [nsmul_zero, add_zero] at ha
    rw [← map_pow] at hza
    refine ⟨(⟨a, ha⟩, ⟨(⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ) ^ N, N, rfl⟩), Subtype.ext ?_⟩
    exact hza
  · intro x y hxy
    have h : algebraMap B (Localization.Away p) x = algebraMap B (Localization.Away p) y :=
      congrArg Subtype.val hxy
    obtain ⟨⟨_, N, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers p) h
    exact ⟨⟨⟨p, hp⟩ ^ N, N, rfl⟩, Subtype.ext hc⟩

/-- The restriction map `⋀^q Ω_{B_0/k} → ⋀^q Ω_{(B_p)_0/k}`: its values on the generators, its
kernel is `p`-power torsion, and every element times a power of `p` is in the image. -/
theorem awayZero_res (q : ℕ) :
    ∃ res : ⋀[SetLike.GradeZero.subalgebra ℬ]^q Ω[SetLike.GradeZero.subalgebra ℬ⁄k] →+
        ⋀[SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)]^q
          Ω[SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)⁄k],
      (∀ (γ : SetLike.GradeZero.subalgebra ℬ) (cc : Fin q → SetLike.GradeZero.subalgebra ℬ)
        (γ' : SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp))
        (cc' : Fin q → SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)),
        (γ' : Localization.Away p) = algebraMap B (Localization.Away p) γ →
        (∀ j, (cc' j : Localization.Away p) = algebraMap B (Localization.Away p) (cc j)) →
        res (γ • exteriorPower.ιMulti (SetLike.GradeZero.subalgebra ℬ) q
            (fun j => KaehlerDifferential.D k (SetLike.GradeZero.subalgebra ℬ) (cc j))) =
          γ' • exteriorPower.ιMulti (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) q
            (fun j => KaehlerDifferential.D k
              (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (cc' j))) ∧
      (∀ η, res η = 0 → ∃ N : ℕ, (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ) ^ N • η = 0) ∧
      (∀ p' : SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp),
        (p' : Localization.Away p) = algebraMap B (Localization.Away p) p →
        ∀ η', ∃ η, ∃ N : ℕ, res η = p' ^ N • η') := by
  let _ : Algebra (SetLike.GradeZero.subalgebra ℬ)
      (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) :=
    (awayZeroHom ℬ hp).toRingHom.toAlgebra
  have : IsScalarTower k (SetLike.GradeZero.subalgebra ℬ)
      (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((awayZeroHom ℬ hp).commutes x).symm)
  have : IsLocalization (Submonoid.powers (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ))
      (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) := awayZero_isLocalization ℬ hp
  have hL := algExtMap_isLocalizedModule k (SetLike.GradeZero.subalgebra ℬ)
    (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp))
    (Submonoid.powers (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ)) q
  refine ⟨(algExtMap k (SetLike.GradeZero.subalgebra ℬ)
    (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) q).toAddMonoidHom, ?_, ?_, ?_⟩
  · intro γ cc γ' cc' hγ hcc
    have e1 : algebraMap (SetLike.GradeZero.subalgebra ℬ)
        (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) γ = γ' := Subtype.ext hγ.symm
    have e2 : ∀ j, algebraMap (SetLike.GradeZero.subalgebra ℬ)
        (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (cc j) = cc' j :=
      fun j => Subtype.ext (hcc j).symm
    change algExtMap k _ _ q _ = _
    rw [algExtMap_gen, e1]
    simp only [e2]
  · intro η h
    obtain ⟨⟨_, N, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ)) (algExtMap k _ _ q)).mp h
    exact ⟨N, hc⟩
  · intro p' hp' η'
    obtain ⟨⟨η, ⟨_, N, rfl⟩⟩, h⟩ := IsLocalizedModule.surj
      (Submonoid.powers (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ)) (algExtMap k _ _ q) η'
    refine ⟨η, N, ?_⟩
    have e1 : algebraMap (SetLike.GradeZero.subalgebra ℬ)
        (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) ⟨p, hp⟩ = p' :=
      Subtype.ext hp'.symm
    change algExtMap k _ _ q η = _
    rw [← e1, ← map_pow, algebraMap_smul]
    exact h.symm

end Away

section Datum

variable (hA : Spec.GradedUnitsTopForm.{u, v})
  (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B]
  (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (ℬ : ι → Submodule k B) [GradedAlgebra ℬ]
  (n : ℕ) (b : Module.Basis (Fin n) ℤ ι) (D : ℕ)

include hA

/-- (Local step.)  `p = ∏ a_i c_i` for `a_i ∈ B_{b i}`, `c_i ∈ B_{-b i}`, and
`⋀^{D+n+1} Ω_{B/k} = 0`.  Write `Θ_{a',c'} η = η ∧ c'_1 da'_1 ∧ … ∧ c'_n da'_n`.  Then
(1) a power of `p` kills `(∏ a''_i c''_i) · Θ_{a',c'} η - (∏ a'_i c'_i) · Θ_{a'',c''} η`;
(2) `Θ_{a,c} η = 0` implies that a power of `p` kills `η`;
(3) for `y` of degree `0`, a power of `p` times `y` is in the image of `Θ_{a,c}`. -/
theorem datum_local (hv : ∀ y : ⋀[B]^(D + n + 1) Ω[B⁄k], y = 0)
    (a c : Fin n → B) (ha : ∀ i, a i ∈ ℬ (b i))
    (p : B) (hp : p ∈ ℬ 0) (hp₀ : p = ∏ i, a i * c i) :
    (∀ a' c' a'' c'' : Fin n → B, (∀ i, a' i ∈ ℬ (b i)) → (∀ i, a'' i ∈ ℬ (b i)) →
      ∀ η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k],
        ∃ N : ℕ, p ^ N •
          ((∏ i, a'' i * c'' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
              (fun i => c' i • KaehlerDifferential.D k B (a' i)) η -
            (∏ i, a' i * c' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
              (fun i => c'' i • KaehlerDifferential.D k B (a'' i)) η) = 0) ∧
    (∀ η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k],
      wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
        (fun i => c i • KaehlerDifferential.D k B (a i)) η = 0 → ∃ N : ℕ, (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ) ^ N • η = 0) ∧
    (∀ y ∈ kaehlerTopPiece k ℬ (D + n) 0, ∃ (N : ℕ)
      (η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k]),
      p ^ N • y = wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
        (fun i => c i • KaehlerDifferential.D k B (a i)) η) := by
  have hpu : IsUnit (algebraMap B (Localization.Away p) p) :=
    IsLocalization.Away.algebraMap_isUnit p
  have hau : ∀ i, IsUnit (algebraMap B (Localization.Away p) (a i)) := fun i => by
    refine isUnit_of_dvd_unit (map_dvd _ ?_) hpu
    rw [hp₀]
    exact (Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hu : ∀ i, (((hau i).unit : (Localization.Away p)ˣ) : Localization.Away p) ∈
      RouteC.awayPiece ℬ hp (b i) := fun i => RouteC.algebraMap_mem_awayPiece ℬ hp (ha i)
  have hL : ∀ m, IsLocalizedModule (Submonoid.powers p) (algExtMap k B (Localization.Away p) m) :=
    fun m => algExtMap_isLocalizedModule k B (Localization.Away p) (Submonoid.powers p) m
  have hvR : ∀ y : ⋀[Localization.Away p]^(D + n + 1) Ω[Localization.Away p⁄k], y = 0 := by
    intro y
    have := hL (D + n + 1)
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers p)
      (algExtMap k B (Localization.Away p) (D + n + 1)) y
    rw [hv x, map_zero] at h
    exact IsLocalizedModule.smul_injective (algExtMap k B (Localization.Away p) (D + n + 1)) s
      (h.trans (smul_zero s).symm)
  obtain ⟨res, hres, hresinj, hressurj⟩ := awayZero_res (k := k) ℬ hp D
  obtain ⟨hinj, him⟩ := units_wedgeTop hA k (Localization.Away p) ι (RouteC.awayPiece ℬ hp) n b
    (fun i => (hau i).unit) hu D
  have him := him hvR
  have hK : ∀ a' c' : Fin n → B, (∀ i, a' i ∈ ℬ (b i)) →
      ∀ η : ⋀[SetLike.GradeZero.subalgebra ℬ]^D Ω[SetLike.GradeZero.subalgebra ℬ⁄k],
      algExtMap k B (Localization.Away p) (D + n) (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
          (fun i => c' i • KaehlerDifferential.D k B (a' i)) η) =
        algebraMap B (Localization.Away p) (∏ i, a' i * c' i) •
          wedgeTop k (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (Localization.Away p)
            D n (fun i => ((((hau i).unit)⁻¹ : (Localization.Away p)ˣ) : Localization.Away p) •
              KaehlerDifferential.D k (Localization.Away p)
                (((hau i).unit : (Localization.Away p)ˣ) : Localization.Away p)) (res η) := by
    intro a' c' ha' η
    have h1 : algExtMap k B (Localization.Away p) (D + n)
        (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
          (fun i => c' i • KaehlerDifferential.D k B (a' i)) η) =
        wedgeTop k (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (Localization.Away p)
          D n (fun i => algebraMap B (Localization.Away p) (c' i) •
            KaehlerDifferential.D k (Localization.Away p)
              (algebraMap B (Localization.Away p) (a' i))) (res η) := by
      refine addMonoidHom_ext_gen k D
        ((algExtMap k B (Localization.Away p) (D + n)).toAddMonoidHom.comp
          (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c' i • KaehlerDifferential.D k B (a' i))).toAddMonoidHom)
        ((wedgeTop k (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (Localization.Away p)
          D n (fun i => algebraMap B (Localization.Away p) (c' i) •
            KaehlerDifferential.D k (Localization.Away p)
              (algebraMap B (Localization.Away p) (a' i)))).toAddMonoidHom.comp res)
        (fun γ cc => ?_) η
      change algExtMap k B (Localization.Away p) (D + n)
          (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n _ _) =
        wedgeTop k (SetLike.GradeZero.subalgebra (RouteC.awayPiece ℬ hp)) (Localization.Away p)
          D n _ (res _)
      rw [hres γ cc ⟨algebraMap B (Localization.Away p) γ,
          RouteC.algebraMap_mem_awayPiece ℬ hp γ.2⟩
        (fun j => ⟨algebraMap B (Localization.Away p) (cc j),
          RouteC.algebraMap_mem_awayPiece ℬ hp (cc j).2⟩) rfl (fun j => rfl),
        wedgeTop_gen, wedgeTop_gen, smul_ιMulti_append_D, smul_ιMulti_append_D, algExtMap_gen,
        map_mul, map_prod]
      refine congrArg₂ (· • ·) rfl (congrArg _ (funext fun j => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]; rfl
      · simp only [Fin.append_right]
    rw [h1]
    refine (units_wedgeTop_datum hA k (Localization.Away p) ι (RouteC.awayPiece ℬ hp) n b
      (fun i => (hau i).unit) hu D hvR (fun i => algebraMap B (Localization.Away p) (a' i))
      (fun i => algebraMap B (Localization.Away p) (c' i))
      (fun i => RouteC.algebraMap_mem_awayPiece ℬ hp (ha' i)) (res η)).trans ?_
    rw [map_prod]
    simp only [map_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro a' c' a'' c'' ha' ha'' η
    have := hL (D + n)
    have h0 : algExtMap k B (Localization.Away p) (D + n)
        ((∏ i, a'' i * c'' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c' i • KaehlerDifferential.D k B (a' i)) η -
          (∏ i, a' i * c' i) • wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
            (fun i => c'' i • KaehlerDifferential.D k B (a'' i)) η) = 0 := by
      rw [map_sub, map_smul, map_smul, hK a' c' ha' η, hK a'' c'' ha'' η,
        ← algebraMap_smul (Localization.Away p) (∏ i, a'' i * c'' i),
        ← algebraMap_smul (Localization.Away p) (∏ i, a' i * c' i), smul_smul, smul_smul,
        mul_comm, sub_self]
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers p)
      (algExtMap k B (Localization.Away p) (D + n))).mp h0
    exact ⟨N, hN⟩
  · intro η hη
    have h := hK a c ha η
    rw [hη, map_zero, ← hp₀] at h
    have h2 := hpu.smul_eq_zero.mp h.symm
    exact hresinj η (hinj (h2.trans (map_zero _).symm))
  · intro y hy
    have := hL (D + n)
    have h1 : algExtMap k B (Localization.Away p) (D + n) y ∈
        kaehlerTopPiece k (RouteC.awayPiece ℬ hp) (D + n) 0 :=
      algExtMap_mem_piece k B (Localization.Away p) ℬ (RouteC.awayPiece ℬ hp)
        (fun m x hx => RouteC.algebraMap_mem_awayPiece ℬ hp hx) (D + n) 0 y hy
    obtain ⟨η', hη'⟩ := (him _).mp h1
    obtain ⟨η, N, hη⟩ := hressurj ⟨algebraMap B (Localization.Away p) p,
      RouteC.algebraMap_mem_awayPiece ℬ hp hp⟩ rfl η'
    have h2 : algExtMap k B (Localization.Away p) (D + n)
        (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
          (fun i => c i • KaehlerDifferential.D k B (a i)) η) =
        algExtMap k B (Localization.Away p) (D + n) (p ^ (N + 1) • y) := by
      rw [hK a c ha η, hη, map_smul, hη', ← hp₀, map_smul,
        ← algebraMap_smul (Localization.Away p) (p ^ (N + 1)), map_pow, pow_succ', mul_smul]
      congr 1
    have h0 : algExtMap k B (Localization.Away p) (D + n)
        (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
          (fun i => c i • KaehlerDifferential.D k B (a i)) η - p ^ (N + 1) • y) = 0 := by
      rw [map_sub, h2, sub_self]
    obtain ⟨⟨_, N', rfl⟩, hN'⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers p)
      (algExtMap k B (Localization.Away p) (D + n))).mp h0
    refine ⟨N' + (N + 1), (⟨p, hp⟩ : SetLike.GradeZero.subalgebra ℬ) ^ N' • η, ?_⟩
    have hN'' : p ^ N' • (wedgeTop k (SetLike.GradeZero.subalgebra ℬ) B D n
          (fun i => c i • KaehlerDifferential.D k B (a i)) η - p ^ (N + 1) • y) = 0 := hN'
    rw [smul_sub, sub_eq_zero] at hN''
    rw [map_smul, pow_add, mul_smul, ← hN'', ← algebraMap_smul B]
    rfl

end Datum

end QHKernels.RationalOmega3

end
