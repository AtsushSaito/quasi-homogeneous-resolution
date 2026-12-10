module

/-
Spec/SchemeCoh.lean — statement drafts for work package A of lean/PLAN-rationality.md
(cohomology of schemes: localisation Čech complex, affine vanishing, Čech comparison).

STATUS 2026-12-10: drafted by AI, unreviewed.
-/
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace QHKernels.Spec

universe u v w x

/-- The Čech differential of a family of modules `N s` indexed by `p`-tuples and `N' t` indexed
by `(p + 1)`-tuples (unordered cochains: all tuples, no alternation condition), for given face
maps `r j t : N (t ∘ j.succAbove) → N' t`:
`(d c) t = ∑ j, (-1) ^ j • r j t (c (t ∘ j.succAbove))`. -/
def locCechD {R : Type u} [CommRing R] {ι : Type w} {p : ℕ} {N : (Fin p → ι) → Type x}
    {N' : (Fin (p + 1) → ι) → Type x} [∀ s, AddCommGroup (N s)] [∀ s, Module R (N s)]
    [∀ t, AddCommGroup (N' t)] [∀ t, Module R (N' t)]
    (r : ∀ (j : Fin (p + 1)) (t : Fin (p + 1) → ι), N (t ∘ j.succAbove) →ₗ[R] N' t)
    (c : ∀ s, N s) : ∀ t, N' t :=
  fun t => ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • r j t (c (t ∘ j.succAbove))

/-- (A5) Exactness of the localisation Čech complex
`0 → M → ∏ᵢ M_{fᵢ} → ∏ᵢⱼ M_{fᵢfⱼ} → …` for finitely many `f i` generating the unit ideal.

The localisations are not constructed: the statement is for EVERY family `N p s`
(`s : Fin p → ι`) of modules with maps `ℓ p s : M → N p s` that are localisations of `M` at the
powers of `∏ k, f (s k)` (`IsLocalizedModule`; for `p = 0` this is a localisation at `1`, i.e.
`ℓ 0 s` is an isomorphism), and every family of linear face maps `r` compatible with the `ℓ`
(such maps are then unique).  Conclusion: the unordered Čech complex with `N 0 = M` in degree
`-1` is exact everywhere: a cochain of `N 0` killed by `d` is zero, and for every `p` a cocycle
in `∏ N (p + 1)` is `d` of a cochain in `∏ N p`.

Not stated: the same for the alternating (ordered) subcomplex; any statement for infinitely many
`f i`. -/
def LocalizationCechExact : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (ι : Type w) [Finite ι]
    (f : ι → R), Ideal.span (Set.range f) = ⊤ →
    ∀ (N : ∀ p : ℕ, (Fin p → ι) → Type x) [∀ p s, AddCommGroup (N p s)]
      [∀ p s, Module R (N p s)] (ℓ : ∀ p s, M →ₗ[R] N p s),
      (∀ p s, IsLocalizedModule (Submonoid.powers (∏ k, f (s k))) (ℓ p s)) →
      ∀ (r : ∀ (p : ℕ) (j : Fin (p + 1)) (t : Fin (p + 1) → ι),
          N p (t ∘ j.succAbove) →ₗ[R] N (p + 1) t),
        (∀ p j t, r p j t ∘ₗ ℓ p (t ∘ j.succAbove) = ℓ (p + 1) t) →
        (∀ c : ∀ s : Fin 0 → ι, N 0 s, locCechD (r 0) c = 0 → c = 0) ∧
        ∀ (p : ℕ) (c : ∀ t : Fin (p + 1) → ι, N (p + 1) t), locCechD (r (p + 1)) c = 0 →
          ∃ b : ∀ s : Fin p → ι, N p s, locCechD (r p) b = c

end QHKernels.Spec
