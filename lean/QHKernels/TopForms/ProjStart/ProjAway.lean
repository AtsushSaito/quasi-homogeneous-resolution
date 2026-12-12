module

/-
TopForms/ProjStart/ProjAway.lean — the top Kähler differentials of a localisation at one element:
`⋀^d Ω_{A/k} → ⋀^d Ω_{A_f/k}` is a localisation of modules (`isLocalizedModule_extKaehlerMap`),
torsion gives vanishing (`away_exteriorPower_kaehler_eq_zero`), and the degree-`0` part of
`⋀^d Ω_{A_f/k}` for a homogeneous `f` (`Spec.AwayKaehlerTopPiece`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega3Proj
public import QHKernels.Resolution.M2Graded
public import QHKernels.Foundations.Differentials.Exterior
public import QHKernels.TopForms.Chain.TopPiece

@[expose] public section

namespace QHKernels.RationalOmega3

open QHKernels.Spec

universe u v

section Map

variable (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
  (B : Type*) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)

/-- The `A`-linear map `⋀^d Ω_{A/k} → ⋀^d Ω_{B/k}`, `ω_1 ∧ … ∧ ω_d ↦ ω_1|_B ∧ … ∧ ω_d|_B`, for an
`A`-algebra `B`. -/
noncomputable def extKaehlerMap : ⋀[A]^d Ω[A⁄k] →ₗ[A] ⋀[B]^d Ω[B⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    { toMultilinearMap :=
        ((exteriorPower.ιMulti B d (M := Ω[B⁄k])).toMultilinearMap.restrictScalars A).compLinearMap
          (fun _ => KaehlerDifferential.map k k A B)
      map_eq_zero_of_eq' := fun v _ _ hv hij =>
        (exteriorPower.ιMulti B d (M := Ω[B⁄k])).map_eq_zero_of_eq
          (fun i => KaehlerDifferential.map k k A B (v i))
          (congrArg (KaehlerDifferential.map k k A B) hv) hij }

theorem extKaehlerMap_ιMulti (m : Fin d → Ω[A⁄k]) :
    extKaehlerMap k A B d (exteriorPower.ιMulti A d m) =
      exteriorPower.ιMulti B d (fun i => KaehlerDifferential.map k k A B (m i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- `a • ιMulti (D v) ↦ (a/1) • ιMulti (D (v/1))`. -/
theorem extKaehlerMap_smul_ιMulti_D (a : A) (v : Fin d → A) :
    extKaehlerMap k A B d
        (a • exteriorPower.ιMulti A d (fun j => KaehlerDifferential.D k A (v j))) =
      algebraMap A B a • exteriorPower.ιMulti B d
        (fun j => KaehlerDifferential.D k B (algebraMap A B (v j))) := by
  rw [map_smul, extKaehlerMap_ιMulti, algebraMap_smul]
  simp only [KaehlerDifferential.map_D]

/-- (L) Exterior powers of Kähler differentials commute with localisation. -/
theorem isLocalizedModule_extKaehlerMap (S : Submonoid A) [IsLocalization S B] :
    IsLocalizedModule S (extKaehlerMap k A B d) :=
  haveI : IsLocalizedModule S (KaehlerDifferential.map k k A B) :=
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := A) (T := B) S
  QHKernels.Omega.isLocalizedModule_exteriorPower_aux S (KaehlerDifferential.map k k A B) d
    (LinearEquiv.refl B (⋀[B]^d Ω[B⁄k])) (extKaehlerMap k A B d)
    (fun m => extKaehlerMap_ιMulti k A B d m)

/-- (L), for one element. -/
theorem isLocalizedModule_extKaehlerMap_away (f : A) :
    IsLocalizedModule (Submonoid.powers f) (extKaehlerMap k A (Localization.Away f) d) :=
  isLocalizedModule_extKaehlerMap k A (Localization.Away f) d (Submonoid.powers f)

/-- (T) If every element of `⋀^d Ω_{A/k}` is killed by a power of `f`, then
`⋀^d Ω_{A_f/k} = 0`. -/
theorem away_exteriorPower_kaehler_eq_zero (f : A)
    (h : ∀ y : ⋀[A]^d Ω[A⁄k], ∃ N : ℕ, f ^ N • y = 0)
    (z : ⋀[Localization.Away f]^d Ω[Localization.Away f⁄k]) : z = 0 := by
  have := isLocalizedModule_extKaehlerMap_away k A d f
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (extKaehlerMap k A (Localization.Away f) d) z
  obtain ⟨N, hN⟩ := h y
  have hy : extKaehlerMap k A (Localization.Away f) d y = 0 :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) _).mpr ⟨⟨f ^ N, N, rfl⟩, hN⟩
  have hs' : s • z = s • (0 : ⋀[Localization.Away f]^d Ω[Localization.Away f⁄k]) := by
    rw [smul_zero]; exact hs.trans hy
  exact (IsLocalizedModule.smul_inj (extKaehlerMap k A (Localization.Away f) d) s z 0).mp hs'

end Map

section Pieces

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]

/-- `F^(n+1) • D x = F • D (x F^n) - n • (x F^n) • D F`. -/
theorem pow_succ_smul_D (x F : A) (n : ℕ) :
    F ^ (n + 1) • KaehlerDifferential.D k A x =
      F • KaehlerDifferential.D k A (x * F ^ n) -
        n • (x * F ^ n) • KaehlerDifferential.D k A F := by
  rcases n with _ | m
  · simp
  · rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, smul_add, smul_smul, ← Nat.cast_smul_eq_nsmul A]
    rw [eq_sub_iff_add_eq]
    have e1 : F * F ^ (m + 1) = F ^ (m + 1 + 1) := by ring
    have e2 : F * (x * ((m + 1 : ℕ) * F ^ m)) = ((m + 1 : ℕ) : A) * (x * F ^ (m + 1)) := by
      push_cast; ring
    rw [e1, e2, add_comm]

variable {ι : Type*} [AddCommMonoid ι] (𝒜 : ι → Submodule k A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- A form `a · θ_1 ∧ … ∧ θ_d` with `a ∈ 𝒜 q` and `θ_j = Σ_c s_{j,c} · d t_{j,c}` homogeneous of
degree `e' j` is in the piece of degree `q + Σ_j e' j`. -/
theorem smul_ιMulti_sum_mem {α : Type*} [Fintype α] {q : ι} {a : A} (ha : a ∈ 𝒜 q)
    (e' : Fin d → ι) (qs et : Fin d → α → ι) (s t : Fin d → α → A)
    (hs : ∀ j c, s j c ∈ 𝒜 (qs j c)) (ht : ∀ j c, t j c ∈ 𝒜 (et j c))
    (hq : ∀ j c, qs j c + et j c = e' j) :
    a • exteriorPower.ιMulti A d (fun j => ∑ c, s j c • KaehlerDifferential.D k A (t j c)) ∈
      kaehlerTopPiece k 𝒜 d (q + ∑ j, e' j) := by
  classical
  have h1 : exteriorPower.ιMulti A d (fun j => ∑ c, s j c • KaehlerDifferential.D k A (t j c)) =
      ∑ r : Fin d → α, (∏ j, s j (r j)) • exteriorPower.ιMulti A d
        (fun j => KaehlerDifferential.D k A (t j (r j))) := by
    have := (exteriorPower.ιMulti A d (M := Ω[A⁄k])).toMultilinearMap.map_sum
      (fun j c => s j c • KaehlerDifferential.D k A (t j c))
    refine this.trans (Finset.sum_congr rfl fun r _ => ?_)
    exact (exteriorPower.ιMulti A d (M := Ω[A⁄k])).toMultilinearMap.map_smul_univ
      (fun j => s j (r j)) (fun j => KaehlerDifferential.D k A (t j (r j)))
  rw [h1, Finset.smul_sum]
  refine sum_mem fun r _ => ?_
  rw [smul_smul]
  have hprod : ∏ j, s j (r j) ∈ 𝒜 (∑ j, qs j (r j)) :=
    SetLike.prod_mem_graded _ _ _ fun j _ => hs j (r j)
  have h2 := QHKernels.RationalOmega2.smul_ιMulti_mem k 𝒜 d (SetLike.mul_mem_graded ha hprod)
    (e := fun j => et j (r j)) (b := fun j => t j (r j)) (fun j => ht j (r j))
  have hdeg : q + ∑ j, qs j (r j) + ∑ j, et j (r j) = q + ∑ j, e' j := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => hq j (r j))
  rw [hdeg] at h2
  exact h2

end Pieces

theorem awayKaehlerTopPiece : Spec.AwayKaehlerTopPiece.{u, v} := by
  intro k _ A _ _ ι _ _ 𝒜 _ δ f hf 𝒜' h𝒜' d
  classical
  obtain rfl : 𝒜' = RouteC.awayPiece 𝒜 hf := by
    funext m
    exact Submodule.ext fun x => (h𝒜' m x).trans (RouteC.mem_awayPiece 𝒜 hf).symm
  set h := extKaehlerMap k A (Localization.Away f) d with hh
  have hloc : IsLocalizedModule (Submonoid.powers f) h :=
    isLocalizedModule_extKaehlerMap_away k A d f
  set lamL : LocalizedModule (Submonoid.powers f) (⋀[A]^d Ω[A⁄k]) ≃ₗ[A]
      ⋀[Localization.Away f]^d Ω[Localization.Away f⁄k] :=
    IsLocalizedModule.iso (Submonoid.powers f) h with hlamL
  have hmk : ∀ y,
      lamL (LocalizedModule.mkLinearMap (Submonoid.powers f) (⋀[A]^d Ω[A⁄k]) y) = h y := fun y =>
    IsLocalizedModule.iso_apply_mk (Submonoid.powers f) h y 1 |>.trans (by simp)
  have hsymm : ∀ y, lamL.symm (h y) =
      LocalizedModule.mkLinearMap (Submonoid.powers f) (⋀[A]^d Ω[A⁄k]) y := fun y =>
    lamL.symm_apply_eq.mpr (hmk y).symm
  -- images of the pieces
  have hpiece : ∀ (m : ι) (y : ⋀[A]^d Ω[A⁄k]), y ∈ kaehlerTopPiece k 𝒜 d m →
      h y ∈ kaehlerTopPiece k (RouteC.awayPiece 𝒜 hf) d m := by
    intro m y hy
    refine AddSubgroup.closure_induction
      (p := fun y _ => h y ∈ kaehlerTopPiece k (RouteC.awayPiece 𝒜 hf) d m) ?_ ?_ ?_ ?_ hy
    · rintro y ⟨q, a, e, b, ha, hb, hq, rfl⟩
      rw [hh, extKaehlerMap_smul_ιMulti_D]
      exact AddSubgroup.subset_closure ⟨q, _, e, _, RouteC.algebraMap_mem_awayPiece 𝒜 hf ha,
        fun j => RouteC.algebraMap_mem_awayPiece 𝒜 hf (hb j), hq, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro y y' _ _ h1 h2
      rw [map_add]; exact add_mem h1 h2
    · intro y _ h1
      rw [map_neg]; exact neg_mem h1
  set T : AddSubgroup (LocalizedModule (Submonoid.powers f) (⋀[A]^d Ω[A⁄k])) :=
    AddSubgroup.closure {w | ∃ (N : ℕ) (y : ⋀[A]^d Ω[A⁄k]),
      y ∈ kaehlerTopPiece k 𝒜 d (N • δ) ∧
      f ^ N • w = LocalizedModule.mkLinearMap (Submonoid.powers f) (⋀[A]^d Ω[A⁄k]) y} with hT
  refine ⟨lamL.symm.toAddEquiv, ?_, ?_, ?_⟩
  · intro a v
    change lamL.symm _ = _
    rw [← extKaehlerMap_smul_ιMulti_D, ← hh, hsymm]
  · intro a z
    change lamL.symm _ = a • lamL.symm z
    rw [algebraMap_smul, map_smul]
  · intro z
    change z ∈ _ ↔ lamL.symm z ∈ T
    constructor
    · -- (⇒)
      intro hz
      refine AddSubgroup.closure_induction (p := fun z _ => lamL.symm z ∈ T) ?_ ?_ ?_ ?_ hz
      · rintro z ⟨q, a', e, x, ha', hx, hq, rfl⟩
        obtain ⟨n₀, a, ha, haeq⟩ := ha'
        choose n b hb hbeq using hx
        set F : Localization.Away f := algebraMap A (Localization.Away f) f with hF
        set θ : Fin d → Ω[A⁄k] := fun j => ∑ c : Bool,
          (if c then f else -(n j • b j)) • KaehlerDifferential.D k A (if c then b j else f)
          with hθ
        have hθmap : ∀ j, KaehlerDifferential.map k k A (Localization.Away f) (θ j) =
            F ^ (n j + 1) • KaehlerDifferential.D k (Localization.Away f) (x j) := by
          intro j
          have hθj : θ j = f • KaehlerDifferential.D k A (b j) -
              n j • b j • KaehlerDifferential.D k A f := by
            simp only [hθ, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, neg_smul,
              smul_assoc, sub_eq_add_neg]
          rw [pow_succ_smul_D k (x j) F (n j), hbeq j, hθj, map_sub, map_nsmul,
            LinearMap.map_smul, LinearMap.map_smul, KaehlerDifferential.map_D,
            KaehlerDifferential.map_D, ← algebraMap_smul (Localization.Away f) f,
            ← algebraMap_smul (Localization.Away f) (b j)]
        set N : ℕ := n₀ + ∑ j, (n j + 1) with hN
        set y : ⋀[A]^d Ω[A⁄k] := a • exteriorPower.ιMulti A d θ with hy
        have hymem : y ∈ kaehlerTopPiece k 𝒜 d (N • δ) := by
          have h1 := smul_ιMulti_sum_mem k 𝒜 d (α := Bool) ha (fun j => e j + (n j + 1) • δ)
            (fun j c => if c then δ else e j + n j • δ)
            (fun j c => if c then e j + n j • δ else δ)
            (fun j c => if c then f else -(n j • b j)) (fun j c => if c then b j else f)
            (by
              intro j c
              cases c
              · simpa using neg_mem (nsmul_mem (hb j) (n j))
              · simpa using hf)
            (by
              intro j c
              cases c
              · simpa using hf
              · simpa using hb j)
            (by
              intro j c
              cases c
              · simp only [Bool.false_eq_true, ite_false]; rw [add_smul, one_smul, add_assoc]
              · simp only [ite_true]; rw [add_smul, one_smul]; abel)
          have hdeg : q + n₀ • δ + ∑ j, (e j + (n j + 1) • δ) = N • δ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul, hN, add_smul]
            calc q + n₀ • δ + (∑ j, e j + (∑ j, (n j + 1)) • δ)
                = (q + ∑ j, e j) + (n₀ • δ + (∑ j, (n j + 1)) • δ) := by abel
              _ = n₀ • δ + (∑ j, (n j + 1)) • δ := by rw [hq, zero_add]
          rw [hdeg] at h1
          exact h1
        have hkey : f ^ N • (a' • exteriorPower.ιMulti (Localization.Away f) d
            (fun j => KaehlerDifferential.D k (Localization.Away f) (x j))) = h y := by
          rw [hy, hh, map_smul, extKaehlerMap_ιMulti]
          simp only [hθmap]
          have h3 : exteriorPower.ιMulti (Localization.Away f) d
              (fun j => F ^ (n j + 1) • KaehlerDifferential.D k (Localization.Away f) (x j)) =
              (∏ j, F ^ (n j + 1)) • exteriorPower.ιMulti (Localization.Away f) d
                (fun j => KaehlerDifferential.D k (Localization.Away f) (x j)) :=
            (exteriorPower.ιMulti (Localization.Away f) d
              (M := Ω[Localization.Away f⁄k])).toMultilinearMap.map_smul_univ
              (fun j => F ^ (n j + 1))
              (fun j => KaehlerDifferential.D k (Localization.Away f) (x j))
          rw [h3, ← algebraMap_smul (Localization.Away f) (f ^ N),
            ← algebraMap_smul (Localization.Away f) a, ← haeq, map_pow, ← hF,
            Finset.prod_pow_eq_pow_sum, smul_smul, smul_smul, hN, pow_add]
          congr 1
          ring
        refine AddSubgroup.subset_closure ⟨N, y, hymem, ?_⟩
        rw [← hsymm, ← hkey]
        exact (lamL.symm.map_smul _ _).symm
      · rw [map_zero]; exact zero_mem _
      · intro z z' _ _ h1 h2
        rw [map_add]; exact add_mem h1 h2
      · intro z _ h1
        rw [map_neg]; exact neg_mem h1
    · -- (⇐)
      intro hz
      have key : ∀ w ∈ T, lamL w ∈ kaehlerTopPiece k (RouteC.awayPiece 𝒜 hf) d 0 := by
        intro w hw
        refine AddSubgroup.closure_induction
          (p := fun w _ => lamL w ∈ kaehlerTopPiece k (RouteC.awayPiece 𝒜 hf) d 0) ?_ ?_ ?_ ?_ hw
        · rintro w ⟨N, y, hy, hw⟩
          have h1 : f ^ N • lamL w = h y := by rw [← map_smul, hw, hmk]
          set g : Localization.Away f := IsLocalization.mk' (Localization.Away f) (1 : A)
            (⟨f ^ N, N, rfl⟩ : Submonoid.powers f) with hg
          have hgf : g * algebraMap A (Localization.Away f) (f ^ N) = 1 := by
            rw [hg]
            exact (IsLocalization.mk'_spec (Localization.Away f) (1 : A)
              (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)).trans
              (map_one _)
          have hgmem : g ∈ RouteC.awayPiece 𝒜 hf (-(N • δ)) :=
            ⟨N, 1, by rw [neg_add_cancel]; exact SetLike.GradedOne.one_mem (A := 𝒜), by
              rw [← map_pow, hgf, map_one]⟩
          have h2 : lamL w = g • h y := by
            rw [← h1, ← algebraMap_smul (Localization.Away f) (f ^ N), smul_smul, hgf, one_smul]
          have h3 := QHKernels.RationalOmega2.kaehlerTopPieceSmul k (Localization.Away f) ι
            (Submodule k (Localization.Away f))
            (RouteC.awayPiece 𝒜 hf) d (-(N • δ)) (N • δ) g hgmem (h y) (hpiece _ y hy)
          rw [neg_add_cancel] at h3
          rw [h2]
          exact h3
        · rw [LinearEquiv.map_zero]; exact zero_mem _
        · intro w w' _ _ h1 h2
          rw [LinearEquiv.map_add]; exact add_mem h1 h2
        · intro w _ h1
          rw [show lamL (-w) = -lamL w from lamL.toLinearMap.map_neg w]; exact neg_mem h1
      have := key _ hz
      rwa [LinearEquiv.apply_symm_apply] at this

end QHKernels.RationalOmega3

end
