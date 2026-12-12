module

/-
TopForms/General/Headline.lean — the existence-form headlines for a general graded ring:
`Spec.GeneralRationalBoth`, `Spec.GeneralRationalO`, `Spec.GeneralRationalOmega`
(Spec/GeneralOmega.lean).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Assembly.  If `R` has a non-zero homogeneous element of positive degree: a starting stage
(`routeCStageStart`), a final stage reachable from it (`routeCReachFinal`), a ray model
(`rayModelExists`), `X′ = Proj ℬ`, `π = rayProjMap ℬ ψ` (`routeCFinalNamedIsoOffVertex`); the O
side is `routeCTheoremO`, the ω side `routeCTheoremOmega` with the torsion of the family from
`PuncturedTopTorsion`.  Otherwise `R = k` (as in Resolution/M5Main.lean): `X′ = Spec R`, `π = 𝟙`;
both cohomology groups vanish (affine vanishing) and every element of the family is `0`, so the
Čech complexes have no non-zero cochains at positions `≥ 1`.
-/
public import QHKernels.TopForms.General.Theorem
public import QHKernels.Resolution.M5Main
public import QHKernels.Foundations.SchemeCoh.Affine
public import QHKernels.TopForms.Hypersurface.Canonical

@[expose] public section

namespace QHKernels.GeneralOmega

open QHKernels.Spec AlgebraicGeometry CategoryTheory

universe u v

/-- The augmented Čech complex on a family of zeros is exact at every position `p ≥ 1`: all
localisations `M[1/x_σ]`, `σ ≠ ∅`, are `0`. -/
theorem locCechExactAt_of_zero {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (x : J → R)
    (hx : ∀ j, x j = 0) {M : Type v} [AddCommGroup M] [Module R M]
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ)) (p : ℕ) (hp : 1 ≤ p) :
    LocCechExactAt x M G p := by
  intro c _ hc _
  refine ⟨0, fun σ => zero_mem _, fun _ _ => rfl, ?_⟩
  rw [map_zero]
  funext σ
  by_cases hσ : σ.card = p
  · obtain ⟨j, hj⟩ : σ.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : (0 : R) ∈ Submonoid.powers (∏ i ∈ σ, x i) := by
      rw [Finset.prod_eq_zero hj (hx j)]
      exact ⟨1, pow_one 0⟩
    exact (LocalizedModule.subsingleton h0).elim _ _
  · exact (hc σ hσ).symm

/-- `PuncturedTopTorsion` gives the torsion of every family of homogeneous elements of positive
degrees. -/
theorem kaehlerTopTorsion_of_punctured {k : Type u} [CommRing k] {R : Type u} [CommRing R]
    [Algebra k R] {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] {D : ℕ}
    (h : PuncturedTopTorsion k 𝒜 D) {J : Type} (f : J → R) (deg : J → ℕ)
    (hf : ∀ j, f j ∈ 𝒜 (deg j)) (hpos : ∀ j, 0 < deg j) : KaehlerTopTorsion k (D + 1) f :=
  fun j y => h (f j) (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (hpos j) (hf j)) y

/-- Torsion on a family generating `R_+` up to radical gives `PuncturedTopTorsion`. -/
theorem puncturedTopTorsion_of_family {k : Type u} [CommRing k] {R : Type u} [CommRing R]
    [Algebra k R] {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] {D : ℕ} {J : Type} (x : J → R)
    (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range x)).radical)
    (htor : KaehlerTopTorsion k (D + 1) x) : PuncturedTopTorsion k 𝒜 D := by
  intro a ha y
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R _ y)
  have hx : Ideal.span (Set.range x) ≤ I.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨N, hN⟩ := htor j y
    exact ⟨N, by simpa [I] using hN⟩
  obtain ⟨N, hN⟩ := (Ideal.radical_le_radical_iff.mpr hx) (hirr ha)
  exact ⟨N, by simpa [I] using hN⟩

/-- The common resolution: `GeneralRationalBoth` with the dimension hypothesis moved inside, after
the family. -/
theorem exists_resolution (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (hQ : QHSetting k R 𝒜) :
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
      Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      IsProper π ∧
      Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
      IsIso (π ∣_ puncturedSpec 𝒜) ∧
      ∀ (J : Type) [LinearOrder J] [Finite J] (f : J → R) (deg : J → ℕ),
        (∀ j, f j ∈ 𝒜 (deg j)) → (∀ j, 0 < deg j) →
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical →
        ∀ i : ℕ,
          (CohomologyVanishesOn (structureModule X') (i + 1) ⊤ ↔
            ∀ n : ℕ, LocCechExactAt f R
              (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ)) (i + 2)) ∧
          ∀ D : ℕ, PuncturedTopTorsion k 𝒜 D →
          (CohomologyVanishesOn (Omega.canonicalModule (π ≫ Spec.map
            (CommRingCat.ofHom (algebraMap k R))) D) (i + 1) ⊤ ↔
            ∀ n : ℤ, 0 < n →
              LocCechExactAt f (⋀[R]^D Ω[R⁄k])
                (locCechPiece f (⋀[R]^D Ω[R⁄k]) (kaehlerTopPieceInt k 𝒜 D)
                  (fun j => (deg j : ℤ)) n) (i + 2)) := by
  by_cases hex : ∃ d : ℕ, 0 < d ∧ ∃ f ∈ 𝒜 d, f ≠ 0
  · obtain ⟨s, hstart, hs⟩ := RouteC.routeCStageStart k R 𝒜 hQ
    obtain ⟨t, hreach, ht, hfree⟩ := RouteC.routeCReachFinal k R _ s hs
    obtain ⟨S, _, _, ℬ, _, φ, ψ, hray, hψ⟩ := ProjCoh.rayModelExists k R _ t ht
    obtain ⟨hsm, hpr, hbir, hiso⟩ :=
      ProjCoh.routeCFinalNamedIsoOffVertex k R 𝒜 t ht hfree hex S ℬ φ ψ hray hψ
    refine ⟨Proj ℬ, rayProjMap ℬ ψ, hsm, hpr, hbir, hiso, ?_⟩
    intro J _ _ f deg hf hpos hirr i
    exact ⟨RationalO.routeCTheoremO k R 𝒜 s t hstart hs hreach hex S ℬ φ hray J f deg hf hpos
        hirr i,
      fun D htor => routeCTheoremOmega k R 𝒜 s t hstart hs hreach hfree hex S ℬ φ ψ hray hψ J f
        deg hf hpos hirr D (kaehlerTopTorsion_of_punctured htor f deg hf hpos) i⟩
  · have h0 : ∀ d : ℕ, 0 < d → ∀ f ∈ 𝒜 d, f = 0 := fun d hd f hf => by
      by_contra hf0
      exact hex ⟨d, hd, f, hf, hf0⟩
    classical
    have hbij : Function.Bijective (algebraMap k R) := by
      refine ⟨(algebraMap k R).injective, fun r => ?_⟩
      have hr : r ∈ 𝒜 0 := by
        rw [← DirectSum.sum_support_decompose 𝒜 r]
        refine sum_mem fun c _ => ?_
        by_cases hc : c = 0
        · subst hc
          exact SetLike.coe_mem _
        · rw [h0 c (Nat.pos_of_ne_zero hc) _ (SetLike.coe_mem _)]
          exact zero_mem _
      exact hQ.2.1 r hr
    have hall : ∀ U : (Spec (CommRingCat.of R)).Opens,
        IsIso (𝟙 (Spec (CommRingCat.of R)) ∣_ U) := fun U => inferInstance
    refine ⟨Spec (CommRingCat.of R), 𝟙 _, ?_, inferInstance, Scheme.BirationalOver.refl _,
      hall _, ?_⟩
    · rw [Category.id_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.Smooth.of_bijective hbij
    · intro J _ _ f deg hf hpos _ i
      have hz : ∀ j, f j = 0 := fun j => h0 _ (hpos j) _ (hf j)
      refine ⟨⟨fun _ _ => locCechExactAt_of_zero f hz _ _ (by omega), fun _ =>
          SchemeCoh.affineVanishingStructure _ ⊤ (isAffineOpen_top _) _ (Nat.succ_pos i)⟩,
        fun D _ => ⟨fun _ _ _ => locCechExactAt_of_zero f hz _ _ (by omega), fun _ =>
          RationalOmega.omegaCanonicalAffineVanishing _ _ _ D ⊤ (isAffineOpen_top _) _
            (Nat.succ_pos i)⟩⟩

/-- `Spec.GeneralRationalBoth`. -/
theorem generalRationalBoth : GeneralRationalBoth.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ D htor
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := exists_resolution k R 𝒜 hQ
  exact ⟨X', π, h1, h2, h3, h4, fun J _ _ f deg hf hpos hirr i =>
    ⟨(h J f deg hf hpos hirr i).1, (h J f deg hf hpos hirr i).2 D htor⟩⟩

/-- `Spec.GeneralRationalOmega`. -/
theorem generalRationalOmega : GeneralRationalOmega.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ D htor
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := exists_resolution k R 𝒜 hQ
  exact ⟨X', π, h1, h2, h3, h4, fun J _ _ f deg hf hpos hirr i =>
    (h J f deg hf hpos hirr i).2 D htor⟩

/-- `Spec.GeneralRationalO`. -/
theorem generalRationalO : GeneralRationalO.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  obtain ⟨X', π, h1, h2, h3, h4, h⟩ := exists_resolution k R 𝒜 hQ
  exact ⟨X', π, h1, h2, h3, h4, fun J _ _ f deg hf hpos hirr i =>
    (h J f deg hf hpos hirr i).1⟩

end QHKernels.GeneralOmega

end
