module

/-
TopForms/ProjStart/StepEtaleBasis.lean — for an algebra `S` formally étale over a polynomial ring
`k[X_i : i ∈ κ]`, the differentials `d X_i` are a basis of `Ω_{S/k}`, and the coordinates of
`d(p)` for a polynomial `p` are the images of its partial derivatives ((T6-b) of
docs/notes-ja/rationality-route-c-2026-12-10.md for a polynomial ring).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section

namespace QHKernels.RationalOmega3

open MvPolynomial KaehlerDifferential

universe u v w

variable (k : Type u) [CommRing k] (κ : Type v) (S : Type w) [CommRing S] [Algebra k S]
  [Algebra (MvPolynomial κ k) S] [IsScalarTower k (MvPolynomial κ k) S]
  [Algebra.FormallyEtale (MvPolynomial κ k) S]

/-- The basis `d X_i` of `Ω_{S/k}` for `S` formally étale over `k[X]`. -/
noncomputable def etaleBasis : Module.Basis κ S Ω[S⁄k] :=
  (Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis k κ)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial κ k) S)

theorem etaleBasis_apply (i : κ) :
    etaleBasis k κ S i = D k S (algebraMap (MvPolynomial κ k) S (X i)) := by
  simp [etaleBasis, Algebra.TensorProduct.basis_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]

theorem etaleBasis_repr_D (p : MvPolynomial κ k) (i : κ) :
    (etaleBasis k κ S).repr (D k S (algebraMap (MvPolynomial κ k) S p)) i =
      algebraMap (MvPolynomial κ k) S (pderiv i p) := by
  rw [etaleBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Algebra.TensorProduct.basis_repr_tmul]
  simp [mvPolynomialBasis_repr_apply]

end QHKernels.RationalOmega3

end
