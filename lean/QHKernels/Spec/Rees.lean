module

/-
Spec/Rees.lean — task T005: the extended Rees algebra `B = R[s]` of an `ℕ`-graded ring `R`,
with `s` of weight `-1`, and the statement `B_n ≅ R_{≥ max(n,0)}` (docs/MATH.md Section 1,
docs/notes-ja/proof-gaps-2026-12-06.md "記号").

STATUS 2026-12-09: drafted by an AI assistant; compiles; NOT reviewed by a human; not in spec.lock.

Choice of formulation (documented as the task asks).
* `R` is a commutative ring with a Mathlib `GradedRing 𝒜`, `𝒜 : ℕ → σ` (any `SetLike` carrier of
  additive submonoids, e.g. `Submodule k R` or `AddSubgroup R`).
* `B` is modelled by the Mathlib polynomial ring `Polynomial R`; the variable `X` plays the role
  of `s`.  No new ring is constructed.
* The `ℤ`-grading of `B` (`wt (r s^a) = deg r - a`) is NOT given as a Mathlib `GradedRing`
  instance.  It is given by the explicit sets `reesPiece 𝒜 n ⊆ Polynomial R`; the three facts
  that make them a grading (unit, products, unique decomposition) are the proposition `Rees2`.
* `R_{≥ max(n,0)}` is the set `truncGE 𝒜 n ⊆ R` of elements whose components in degrees `m < n`
  vanish (for `n ≤ 0` this is all of `R`).
* The isomorphism `B_n ≅ R_{≥ max(n,0)}` is "evaluate at `s = 1`" (`Polynomial.eval 1`), which is
  a ring homomorphism `B → R`; the statement `Rees1` says it restricts to a bijection
  `B_n → R_{≥ max(n,0)}`.  Additivity and multiplicativity are then inherited from `eval 1`.
Only `def`s; no proofs.
-/
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace QHKernels.Spec

universe u v

/-- The degree-`n` piece `B_n` of `B = R[s]` (`s = Polynomial.X`, weight `-1`), `n : ℤ`:
polynomials `Σ r_a s^a` with `r_a ∈ R_{n+a}` for every `a` (and `r_a = 0` when `n + a < 0`).
This is a set, not a submodule; closure under addition is not part of the definition. -/
def reesPiece {R : Type u} {σ : Type v} [CommRing R] [SetLike σ R] (𝒜 : ℕ → σ) (n : ℤ) :
    Set (Polynomial R) :=
  {p | ∀ a : ℕ, (0 ≤ n + a → p.coeff a ∈ 𝒜 (n + a).toNat) ∧ (n + a < 0 → p.coeff a = 0)}

/-- `R_{≥ max(n,0)}` for `n : ℤ`: the elements of `R` whose homogeneous components of degree
`m < n` are all zero.  For `n ≤ 0` the condition is empty and the set is all of `R`. -/
def truncGE {R : Type u} {σ : Type v} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) : Set R :=
  {r | ∀ m : ℕ, (m : ℤ) < n → GradedRing.proj 𝒜 m r = 0}

/-- Rees1 (`B_n ≅ R_{≥ max(n,0)}`): for every `n : ℤ`, evaluation at `s = 1` maps `B_n` into
`R_{≥ max(n,0)}`, injectively and onto.  Since `Polynomial.eval 1` is a ring homomorphism, the
bijection is additive and compatible with products `B_m × B_n → B_{m+n}`.
NOT stated: that `B` with these pieces is a Mathlib `GradedRing` (see `Rees2` for the content),
that `R_{≥ n}` is an ideal, anything about `Proj B_{≥0}` (task T006). -/
def Rees1 : Prop :=
  ∀ (R : Type u) (σ : Type v) [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ),
    Set.BijOn (Polynomial.eval (1 : R)) (reesPiece 𝒜 n) (truncGE 𝒜 n)

/-- Rees2 (the pieces `B_n` form a `ℤ`-grading of `B = R[s]`): `1 ∈ B_0`; `B_m · B_n ⊆ B_{m+n}`;
and every polynomial is, in exactly one way, a finite sum of elements `f n ∈ B_n`.
NOT stated: a `GradedRing` instance on `Polynomial R` (the pieces are bare sets here). -/
def Rees2 : Prop :=
  ∀ (R : Type u) (σ : Type v) [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    (1 : Polynomial R) ∈ reesPiece 𝒜 0 ∧
    (∀ (m n : ℤ) (p q : Polynomial R),
      p ∈ reesPiece 𝒜 m → q ∈ reesPiece 𝒜 n → p * q ∈ reesPiece 𝒜 (m + n)) ∧
    (∀ p : Polynomial R, ∃! f : ℤ →₀ Polynomial R,
      (∀ n, f n ∈ reesPiece 𝒜 n) ∧ (f.sum fun _ q => q) = p)

/-- Rees3 (weights of the generators): `s` has weight `-1`, and a homogeneous `r ∈ R_d`, seen as
a constant polynomial, has weight `d`.  NOT stated: that these generate `B` (they do, trivially,
but it is not needed). -/
def Rees3 : Prop :=
  ∀ (R : Type u) (σ : Type v) [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    (Polynomial.X : Polynomial R) ∈ reesPiece 𝒜 (-1) ∧
    ∀ (d : ℕ) (r : R), r ∈ 𝒜 d → Polynomial.C r ∈ reesPiece 𝒜 d

end QHKernels.Spec

end
