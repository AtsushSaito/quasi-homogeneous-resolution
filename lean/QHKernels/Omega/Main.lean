module

/-
Omega/Main.lean — proofs for work package W1 (task T064): the nine propositions of
Spec/Omega.lean.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Files of the package:
* `Omega/Defs.lean` — the constructions (imported by Spec/Omega.lean).
* `Omega/Local.lean` — a morphism of `𝒪_X`-modules that is locally injective and locally
  surjective is an isomorphism; criterion for `M^~ ⟶ N` on `Spec R` to be an isomorphism.
* `Omega/Sheafify.lean` — the unit `P ⟶ P^sh` is locally injective and locally surjective; a
  presheaf of modules on `Spec R` that is the localisation of `M` on every `D(f)` sheafifies
  to `M^~`.
* `Omega/Kaehler.lean` — `U ↦ Ω_{Γ(U)/k}` on `Spec A` has that property (Kähler differentials
  commute with localisation, Mathlib).
* `Omega/Exterior.lean` — exterior powers commute with localisation; `U ↦ ⋀ⁿ Γ(N^~, U)` has
  that property.
* `Omega/Canonical.lean` — `ω_{Spec A/k} ≅ (⋀^D Ω_{Γ(Spec A, ⊤)/k})^~`.
* `Omega/Affine.lean` — the same with `Ω_{A/k}`; affine space; standard smooth algebras.
* `Omega/General.lean` — for a presheaf of modules `P` on any scheme and an affine open `U` on
  whose basic opens `P` is a localisation of `P(U)`: `P(U) → Γ(P^sh, U)` is bijective (by
  restriction to `Spec Γ(X, U)` and `Omega/Local.lean`); the case of `U ↦ Ω_{Γ(X, U)/k}`.
* `Omega/GeneralCanonical.lean` — the same for `ω`.
-/
public import QHKernels.Spec.Omega
public import QHKernels.Omega.Affine
public import QHKernels.Omega.GeneralCanonical

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite

universe u

theorem omegaSpecSections : Spec.OmegaSpecSections.{u} :=
  fun _ _ π ↦ bijective_toSheafifyApp_kaehler π

theorem omegaSpecIsoTilde : Spec.OmegaSpecIsoTilde.{u} :=
  fun k A _ _ _ ↦ nonempty_differentials_iso_tilde k A

theorem omegaExteriorPowerTilde : Spec.OmegaExteriorPowerTilde.{u} :=
  fun _ N n ↦ ⟨(asIso (tildeExteriorPowerToExteriorPowerTilde N n)).symm⟩

theorem omegaCanonicalSpecIsoTilde : Spec.OmegaCanonicalSpecIsoTilde.{u} :=
  fun k A _ _ _ D ↦ nonempty_canonicalModule_iso_tilde k A D

theorem omegaCanonicalSpecSections : Spec.OmegaCanonicalSpecSections.{u} :=
  fun k A _ _ _ D ↦ nonempty_canonicalModule_sections_iso k A D

theorem omegaCanonicalAffineSpaceTrivial : Spec.OmegaCanonicalAffineSpaceTrivial.{u} :=
  fun k _ n ↦ nonempty_canonicalModule_affineSpace_iso_unit k n

theorem omegaCanonicalStandardSmoothTrivial : Spec.OmegaCanonicalStandardSmoothTrivial.{u} :=
  fun k A _ _ _ D _ _ ↦ nonempty_canonicalModule_iso_unit_of_isStandardSmooth k A D

theorem omegaAffineOpenSections : Spec.OmegaAffineOpenSections.{u} :=
  fun _ _ π _ hU ↦ bijective_toSheafifyApp_kaehler_of_isAffineOpen hU π

theorem omegaCanonicalAffineOpenSections : Spec.OmegaCanonicalAffineOpenSections.{u} :=
  fun _ _ π D _ hU ↦ bijective_canonical_of_isAffineOpen π D hU

end QHKernels.Omega
