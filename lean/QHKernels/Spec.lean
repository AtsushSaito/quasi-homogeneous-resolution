module

/-
Spec.lean — the statements, and nothing else.

Rules for this file (see docs/HANDOFF.md):
* Only `def … : Prop` declarations.  No proofs, no tactics, no notation, no instances, no macros.
* A human reviews this file line by line against docs/MATH.md.  After review its SHA-256 is
  pinned in spec.lock; any later change makes verification fail until re-reviewed.
* Solution.lean must prove exactly these propositions (`theorem k1 : Spec.K1 := …`).

STATUS 2026-12-06: drafted by an AI assistant; compiles; NOT yet reviewed by a human.
K2–K4 were strengthened to A-points (any K-algebra A) after the first statement audit.
-/
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Algebra.Defs

@[expose] public section

namespace QHKernels.Spec

universe u v w

/-- K1 (Lemma 2.1, functor-of-points form of `μ_a ∩ μ_b = μ_gcd(a,b)`):
in any monoid, `t^a = 1` and `t^b = 1` hold together iff `t^gcd(a,b) = 1`. -/
def K1 : Prop :=
  ∀ (M : Type u) [Monoid M] (t : M) (a b : ℕ),
    (t ^ a = 1 ∧ t ^ b = 1) ↔ t ^ Nat.gcd a b = 1

/-- K2 (Lemma 2.1, the stabiliser at `s = 0`, on `A`-points): let `u` be a `K`-point with
coordinates `c i` of weights `d i`.  For every `K`-algebra `A` and every unit `t ∈ Aˣ`, `t` fixes
the image of `u` in `A` iff `t^r = 1`, where `r` is the gcd of the weights of the non-vanishing
coordinates.  Holding for all `A`, this is the functor-of-points form of `Stab(u) = μ_r`
(it sees non-reduced `μ_r`, e.g. `1 + ε` in `F_2[ε]` for `r = 2`).  It does not state that the
action is the one on the weighted blow-up; it is the coordinate computation only. -/
def K2 : Prop :=
  ∀ (K : Type u) [Field K] [DecidableEq K] (A : Type v) [CommRing A] [Algebra K A]
    (ι : Type w) (s : Finset ι) (c : ι → K) (d : ι → ℕ) (t : Aˣ),
    (∀ i ∈ s, (t : A) ^ d i * algebraMap K A (c i) = algebraMap K A (c i)) ↔
      (t : A) ^ ((s.filter fun i => c i ≠ 0).gcd d) = 1

/-- K3 (Lemma 2.1, `s ≠ 0`, on `A`-points): for every `K`-algebra `A`, if a unit `t ∈ Aˣ`
fixes the image of a non-zero `s ∈ K` under the weight `-1` action (`t⁻¹ * s = s`), then
`t = 1`.  Holding for all `A`, the stabiliser group scheme of a point with `s ≠ 0` is trivial. -/
def K3 : Prop :=
  ∀ (K : Type u) [Field K] (A : Type v) [CommRing A] [Algebra K A] (s : K) (t : Aˣ),
    s ≠ 0 → ((t⁻¹ : Aˣ) : A) * algebraMap K A s = algebraMap K A s → t = 1

/-- K4 (Section 4, the identity behind the invariance of `ρ`): for a commutative monoid `M`
acting on `X`, a unit `t` and any `s ∈ M` (including `s = 0` when `M` has a zero),
`(t⁻¹ s) · (t · u) = s · u`.  Only the algebraic identity; that `ρ` exists as a morphism is
not stated. -/
def K4 : Prop :=
  ∀ (M : Type u) [CommMonoid M] (X : Type v) [MulAction M X] (t : Mˣ) (s : M) (u : X),
    (((t⁻¹ : Mˣ) : M) * s) • ((t : M) • u) = s • u

/-- K5 (an arithmetic fact used in Section 5.3): the class `-1` generates `ℤ/r`.  That the
character of `E` is `-1` and that the divisorial index is therefore 0 is NOT stated here. -/
def K5 : Prop :=
  ∀ (r : ℕ) (x : ZMod r), ∃ n : ℤ, n • (-1 : ZMod r) = x

/-- K6 (the degree bookkeeping used in Section 1): a monomial `r s^a` with `deg r = d` has
weight `n` iff `n ≤ d` and `a = d - n`.  The isomorphism `B_n ≅ R_{≥ max(n,0)}` itself is NOT
stated here (planned as task T005). -/
def K6 : Prop :=
  ∀ (d a : ℕ) (n : ℤ), (d : ℤ) - a = n ↔ (n ≤ d ∧ (a : ℤ) = d - n)

end QHKernels.Spec

end
