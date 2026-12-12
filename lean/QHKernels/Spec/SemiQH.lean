module

/-
Spec/SemiQH.lean — task T012: the polynomial identity behind Statement M′ (semi-quasi-homogeneous
case), docs/notes-ja/proof-gaps-2026-12-06.md Section 5:
  `f(s^w u) = s^d · F(u, s)`,  `F(u, 0) = f_d(u)`,  `∂F/∂u_i (u, 0) = ∂f_d/∂u_i (u)`,
for `f = f_d + (terms of weighted degree > d)`.

STATUS 2026-12-09: drafted by an AI assistant; compiles; NOT reviewed by a human; not in spec.lock.

Choice of formulation.
* Coefficients: any commutative ring `K` (no field, no characteristic assumption).
* `f ∈ MvPolynomial σ K`, weights `w : σ → ℕ` (zero weights allowed), `d : ℕ`.
  The weighted degree of a monomial `m : σ →₀ ℕ` is Mathlib's `Finsupp.weight w m = Σ m i * w i`;
  `f_d` is Mathlib's `MvPolynomial.weightedHomogeneousComponent w d f`.
* `(u, s)` live in `MvPolynomial (Option σ) K`: `X (some i)` is `u_i` and `X none` is `s`.
* `f(s^w u)` is `weightedSubst w f` (substitute `x_i ↦ s^{w_i} u_i`); "put `s = 0`" is `setSZero`.
* The hypothesis "every monomial of `f` has weighted degree `≥ d`" is not assumed in SemiQH2–5:
  it follows from the existence of `F` (this is one direction of SemiQH1).
Only `def`s; no proofs.
-/
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace QHKernels.Spec

universe u v w

/-- The substitution `x_i ↦ s^{w_i} · u_i`, i.e. `f ↦ f(s^w u)`, as a `K`-algebra homomorphism
`K[x_i : i ∈ σ] → K[s, u_i : i ∈ σ]` (`s = X none`, `u_i = X (some i)`). -/
noncomputable def weightedSubst {K : Type u} {σ : Type v} [CommRing K] (w : σ → ℕ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (Option σ) K :=
  MvPolynomial.aeval fun i => MvPolynomial.X none ^ w i * MvPolynomial.X (some i)

/-- "Put `s = 0`": the `K`-algebra homomorphism `K[s, u] → K[u]`, `s ↦ 0`, `u_i ↦ x_i`. -/
noncomputable def setSZero {K : Type u} {σ : Type v} [CommRing K] :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval fun o => Option.elim o 0 MvPolynomial.X

/-- SemiQH1 (divisibility by `s^d`): every monomial of `f` has weighted degree `≥ d` if and only
if `f(s^w u) = s^d · F(u, s)` for some polynomial `F`.
NOT stated: that `f_d ≠ 0`; anything about (A4) or smoothness. -/
def SemiQH1 : Prop :=
  ∀ (K : Type u) (σ : Type v) [CommRing K] (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K),
    (∀ m ∈ f.support, d ≤ Finsupp.weight w m) ↔
      ∃ F : MvPolynomial (Option σ) K,
        weightedSubst w f = MvPolynomial.X none ^ d * F

/-- SemiQH2 (`F(u, 0) = f_d(u)`): if `f(s^w u) = s^d · F`, then `F` at `s = 0` is the weighted
homogeneous component of `f` of degree `d`.
NOT stated: that `V(F)` is the strict transform (that needs `f_d ≠ 0` and geometry). -/
def SemiQH2 : Prop :=
  ∀ (K : Type u) (σ : Type v) [CommRing K] (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K)
    (F : MvPolynomial (Option σ) K),
    weightedSubst w f = MvPolynomial.X none ^ d * F →
      setSZero F = MvPolynomial.weightedHomogeneousComponent w d f

/-- SemiQH3 (`∂F/∂u_i` at `s = 0` equals `∂f_d/∂u_i`): if `f(s^w u) = s^d · F`, then for every
variable `i`, the partial derivative of `F` in `u_i`, at `s = 0`, is the partial derivative of
`f_d` in `x_i`.  NOT stated: anything about `∂F/∂s`; the Jacobian criterion; smoothness of
`V(F)` along `s = 0` (the consequence drawn in Section 5 of the note). -/
def SemiQH3 : Prop :=
  ∀ (K : Type u) (σ : Type v) [CommRing K] (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K)
    (F : MvPolynomial (Option σ) K),
    weightedSubst w f = MvPolynomial.X none ^ d * F →
      ∀ i : σ, setSZero (MvPolynomial.pderiv (some i) F) =
        MvPolynomial.pderiv i (MvPolynomial.weightedHomogeneousComponent w d f)

/-- SemiQH4 (`F` is unique): `s^d` can be cancelled in `K[s, u]`, for any commutative ring `K`. -/
def SemiQH4 : Prop :=
  ∀ (K : Type u) (σ : Type v) [CommRing K] (d : ℕ) (F G : MvPolynomial (Option σ) K),
    MvPolynomial.X none ^ d * F = MvPolynomial.X none ^ d * G → F = G

/-- SemiQH5 (point form of SemiQH2 and SemiQH3): for every `K`-algebra `A` and every point
`u : σ → A`, the values of `F` and of `∂F/∂u_i` at the point `(u, s = 0)` are the values of `f_d`
and of `∂f_d/∂x_i` at `u`.  In particular, if some `∂f_d/∂x_i (u)` is a unit then so is
`∂F/∂u_i (u, 0)`.  NOT stated: that this makes `V(F)` smooth at `(u, 0)`. -/
def SemiQH5 : Prop :=
  ∀ (K : Type u) (σ : Type v) [CommRing K] (A : Type w) [CommRing A] [Algebra K A]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K) (F : MvPolynomial (Option σ) K),
    weightedSubst w f = MvPolynomial.X none ^ d * F →
      ∀ u : σ → A,
        MvPolynomial.aeval (fun o => Option.elim o 0 u) F =
            MvPolynomial.aeval u (MvPolynomial.weightedHomogeneousComponent w d f) ∧
          ∀ i : σ, MvPolynomial.aeval (fun o => Option.elim o 0 u)
              (MvPolynomial.pderiv (some i) F) =
            MvPolynomial.aeval u
              (MvPolynomial.pderiv i (MvPolynomial.weightedHomogeneousComponent w d f))

end QHKernels.Spec

end
