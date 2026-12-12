module

/-
TopForms/Hypersurface/Quasicoherent.lean — (W-a, general part) a quasi-coherent module satisfies
`Spec.SectionsExtend`; `Spec.AffineVanishing`; the Čech criterion for quasi-coherent modules.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.Spec.RationalOmega
public import QHKernels.Foundations.Differentials.General
public import QHKernels.Foundations.SchemeCoh.Cech

@[expose] public section

namespace QHKernels.RationalOmega

open QHKernels.Spec QHKernels.Omega QHKernels.SchemeCoh AlgebraicGeometry CategoryTheory Opposite

universe u w

variable {X : Scheme.{u}}

/-- A quasi-coherent module on `Spec R`: every section over `D(f)` is, up to a power of `f`, the
restriction of a global section. -/
theorem spec_sections_extend {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (f : R) (y : Γ(N, D f)) :
    ∃ (n : ℕ) (x : Γ(N, ⊤)), f ^ n • y = N.presheaf.map (homOfLE le_top).op x := by
  have h1 : IsIso N.fromTildeΓ := inferInstance
  have h2 := (isIso_fromTildeΓ_iff_isLocalizing N).mp h1 f
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := h2.surj y
  exact ⟨n, x, hx⟩

theorem sectionsExtend_of_isQuasicoherent (M : X.Modules) [M.IsQuasicoherent] :
    SectionsExtend M := by
  intro W hW f s
  let j := hW.fromSpec
  have e : j ''ᵁ D f = X.basicOpen f := hW.fromSpec_image_basicOpen f
  have e' : j ''ᵁ ⊤ = W := j.image_top_eq_opensRange.trans hW.opensRange_fromSpec
  obtain ⟨n, x, hx⟩ := spec_sections_extend (M.restrict j) f
    (M.presheaf.map (homOfLE e.le).op s)
  refine ⟨n, M.presheaf.map (homOfLE e'.ge).op x, ?_⟩
  apply (bijective_presheaf_map_of_eq M e).1
  refine (mres_mres M _ _ _).trans ((mres_mres M _ _ _).trans ?_)
  have h3 := smul_pow_restrict_fromSpec hW M (D f) f n
    (M.presheaf.map (homOfLE e.le).op s)
  refine Eq.trans ?_ ((hx.symm.trans h3).trans ?_)
  · rfl
  · refine Eq.trans ?_ (M.map_smul (homOfLE e.le) _ s).symm
    rw [map_pow, rres_rres]

theorem quasicoherentSectionsExtend : Spec.QuasicoherentSectionsExtend.{u} :=
  fun _ M hM => haveI := hM; sectionsExtend_of_isQuasicoherent M

/-- `Spec.AffineVanishing` of Spec/SchemeCoh.lean (Serre vanishing on affine opens). -/
theorem affineVanishing : Spec.AffineVanishing.{u} := fun X M hM U hU i hi =>
  affineVanishingOfSectionsExtend X M (quasicoherentSectionsExtend X M hM) U hU i hi

theorem quasicoherentCechVanishingIff : Spec.QuasicoherentCechVanishingIff.{u, w} :=
  fun X M hM ι _ U hcov haff n => cechVanishingIff X M ι U hcov
    (fun p s i hi => affineVanishing X M hM _ (haff p s) i hi) n

end QHKernels.RationalOmega


end
