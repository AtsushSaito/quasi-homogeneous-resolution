module

public import QHKernels.Spec.OmegaDefs

/-!
# Simp lemmas for the constructions of `Spec/OmegaDefs.lean`

The definitions themselves (exterior powers of presheaves of modules, `differentials`,
`canonicalModule`, …) are in the statement layer, `QHKernels/Spec/OmegaDefs.lean`.
-/

@[expose] public section

namespace QHKernels.Omega

open AlgebraicGeometry CategoryTheory Opposite

universe u

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

@[simp]
lemma restrictScalarsAlternating_apply {N P : ModuleCat.{u} B} {n : ℕ} (g : N.AlternatingMap P n)
    (x : Fin n → N) : restrictScalarsAlternating φ g x = g x := rfl

@[simp]
lemma exteriorPowerSemilinearMap_mk {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (g : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ) (x : Fin n → M) :
    exteriorPowerSemilinearMap φ g n (ModuleCat.exteriorPower.mk x) =
      ModuleCat.exteriorPower.mk (M := N) (fun i ↦ g (x i)) :=
  (ModuleCat.exteriorPower.desc_mk _ x).trans rfl

end Algebra

end QHKernels.Omega
