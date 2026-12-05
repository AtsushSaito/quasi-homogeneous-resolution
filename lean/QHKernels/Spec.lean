/-
Spec.lean — the statements, and nothing else.

Rules for this file (see docs/HANDOFF.md):
* Only `def … : Prop` declarations.  No proofs, no tactics, no notation, no instances, no macros.
* A human reviews this file line by line against docs/MATH.md.  After review its SHA-256 is
  pinned in scripts/verify.sh; any later change makes verification fail until re-reviewed.
* Solution.lean must prove exactly these propositions (`theorem k1 : Spec.K1 := …`).

STATUS 2026-12-06: drafted by an AI assistant, NOT yet compiled, NOT yet reviewed by a human.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic

namespace QHKernels.Spec

universe u v

/-- K1 (Lemma 2.1, functor-of-points form of `μ_a ∩ μ_b = μ_gcd(a,b)`):
in any monoid, `t^a = 1` and `t^b = 1` hold together iff `t^gcd(a,b) = 1`. -/
def K1 : Prop :=
  ∀ (M : Type u) [Monoid M] (t : M) (a b : ℕ),
    (t ^ a = 1 ∧ t ^ b = 1) ↔ t ^ Nat.gcd a b = 1

/-- K2 (Lemma 2.1, the stabiliser at `s = 0`): over a field, `t` fixes the point with
coordinates `c i` of degrees `d i` iff `t^r = 1`, where `r` is the gcd of the degrees of the
non-vanishing coordinates. -/
def K2 : Prop :=
  ∀ (K : Type u) [Field K] [DecidableEq K] (ι : Type v) (s : Finset ι) (c : ι → K) (d : ι → ℕ) (t : K),
    (∀ i ∈ s, t ^ d i * c i = c i) ↔
      t ^ ((s.filter fun i => c i ≠ 0).gcd d) = 1

/-- K3 (Lemma 2.1, `s ≠ 0`): if `t⁻¹ * s = s` with `s ≠ 0` then `t = 1`. -/
def K3 : Prop :=
  ∀ (K : Type u) [Field K] (t s : K), s ≠ 0 → t⁻¹ * s = s → t = 1

/-- K4 (Section 4, invariance of `ρ`): `(t⁻¹ s) · (t · u) = s · u`. -/
def K4 : Prop :=
  ∀ (G : Type u) [CommGroup G] (X : Type v) [MulAction G X] (t s : G) (u : X),
    (t⁻¹ * s) • (t • u) = s • u

/-- K5 (Section 5.3, divisorial index 0): the character `-1` generates `ℤ/r`. -/
def K5 : Prop :=
  ∀ (r : ℕ) (x : ZMod r), ∃ n : ℤ, n • (-1 : ZMod r) = x

/-- K6 (Section 1, `B_n ≅ R_{≥ max(n,0)}`): a monomial `r s^a` with `deg r = d` has weight `n`
iff `n ≤ d` and `a = d - n`. -/
def K6 : Prop :=
  ∀ (d a : ℕ) (n : ℤ), (d : ℤ) - a = n ↔ (n ≤ d ∧ (a : ℤ) = d - n)

end QHKernels.Spec
