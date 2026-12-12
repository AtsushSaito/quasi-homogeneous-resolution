module

/-
TopForms/Chain/MonoOmega.lean — `Spec.KOmegaMonoExact`: the monomial model of Lemma K-ω, from
`KMonoExact` (lemma K, monomial model), the free generator of the top differentials of a
polynomial ring (`polyTopFormEquiv`) and the transport `locCechExactOfLinearEquiv`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.Chain.PolyTop
public import QHKernels.TopForms.Chain.Transfer
public import QHKernels.Foundations.CechRees.Monomial

@[expose] public section

namespace QHKernels.RationalOmega2

open QHKernels.Spec QHKernels.CechRees

universe u

theorem kOmegaMonoExact : KOmegaMonoExact.{u} := by
  intro k _ n wt J _ _ ι hι hpos hneg m hm p
  obtain ⟨Φ, -, h1, h2⟩ := polyTopFormEquiv k n wt
  rw [locCechExactOfLinearEquiv (MvPolynomial (Fin n) k) J
    (fun j => (MvPolynomial.X (ι j) : MvPolynomial (Fin n) k)) _ _ Φ
    (kaehlerTopPiece k (MvPolynomial.weightedHomogeneousSubmodule k wt) n)
    (fun m' => (MvPolynomial.weightedHomogeneousSubmodule k wt (m' - ∑ i, wt i)).toAddSubgroup)
    (fun j => wt (ι j)) (fun m' y hy => h1 m' y hy) (fun m' g hg => h2 m' g hg) m p]
  have heq : locCechPiece (fun j => (MvPolynomial.X (ι j) : MvPolynomial (Fin n) k))
      (MvPolynomial (Fin n) k)
      (fun m' => (MvPolynomial.weightedHomogeneousSubmodule k wt (m' - ∑ i, wt i)).toAddSubgroup)
      (fun j => wt (ι j)) m =
    locCechPiece (fun j => (MvPolynomial.X (ι j) : MvPolynomial (Fin n) k))
      (MvPolynomial (Fin n) k)
      (fun m' => (MvPolynomial.weightedHomogeneousSubmodule k wt m').toAddSubgroup)
      (fun j => wt (ι j)) (m - ∑ i, wt i) := by
    funext σ
    unfold locCechPiece
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, q, hq, h⟩
      refine ⟨c, q, ?_, h⟩
      rwa [show m - ∑ i, wt i + c * ∑ i ∈ σ, wt (ι i) =
        m + c * ∑ i ∈ σ, wt (ι i) - ∑ i, wt i from by ring]
    · rintro ⟨c, q, hq, h⟩
      refine ⟨c, q, ?_, h⟩
      rwa [show m - ∑ i, wt i + c * ∑ i ∈ σ, wt (ι i) =
        m + c * ∑ i ∈ σ, wt (ι i) - ∑ i, wt i from by ring] at hq
  rw [heq]
  exact kMonoExact k (Fin n) wt J ι hι hpos hneg (m - ∑ i, wt i) (by linarith) p

end QHKernels.RationalOmega2

end
