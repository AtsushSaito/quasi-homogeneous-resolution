module

/-
Spec/CechGeneral.lean — statement drafts for the general facts on alternating Čech complexes used
in the proof of lemma K (docs/notes-ja/rationality-route-c-2026-12-10.md §2 T1-a, T1-b, T1-c and
§4.3), in the "ambient" form: all the terms of the complex are subgroups of one abelian group.

STATUS: drafted by AI, unreviewed.  Compiles.  Proof drafts are in QHKernels/Foundations/CechRees/General*.lean
(they compile locally; draft).

The complex.  `K` an abelian group, `J` a linearly ordered index type, `A σ ⊆ K` a subgroup for
every finite subset `σ ⊆ J` (to be read: `K` contains all the localisations `M[1/x_σ]`, or a
graded piece of them, compatibly; `A σ` is the image of `M[1/x_σ]`; the restriction maps are the
inclusions).  A cochain is a function `c : Finset J → K`;
`(ambCechD c) τ = Σ_{i ∈ τ} (-1)^{#{j ∈ τ : j < i}} · c (τ ∖ {i})` (the signs of `locCechD`).
`AmbCechExactOn U A p`, for a finite subset `U ⊆ J`: the complex of the family restricted to the
subsets of `U` (the Čech complex on the elements `x_j`, `j ∈ U`) is exact at the position `p`:
a cochain `c` with values in `A`, zero outside `{σ ⊆ U, #σ = p}`, with `(d c) τ = 0` for all
`τ ⊆ U`, is `d b` on the subsets of `U` for a cochain `b` with values in `A`, zero outside
`{σ ⊆ U, #σ + 1 = p}`.  The values of `A` outside the subsets of `U` play no role.
That `d` preserves the family (`A σ ⊆ A τ` for `σ ⊆ τ`) is NOT part of the definition.

Statements.
* `LocCechExactIffAmb` — the complex of Spec/CechRees.lean (`LocCechExactAt`, localised modules)
  is exact iff an ambient complex is, when compatible injective maps `M[1/x_σ] → K′` are given
  for `σ ⊆ U`, the `M[1/x_σ]` with `σ ⊄ U` are zero, and the pieces correspond.
* `AmbCechExactOfLocal` — exactness is local on `Spec R₀` for a ring `R₀` acting on `K` and
  preserving the family.
* `AmbCechUnitHomotopy` — (T1-a, one element) if `u^k · A(σ ∪ {i}) ⊆ A σ` for large `k`
  ("`u` is a multiple of a power of `x_i`"), every cocycle becomes a coboundary after
  multiplication by a power of `u`.
* `AmbCechExactOfUnitIdeal` — (T1-a) the same for elements `u_i` generating the unit ideal of
  `R₀`: the complex is exact at every position.
* `AmbCechInsert`, `AmbCechErase` — (T1-b, the cone) the complex on `U ∪ {j₀}` is the cone of
  the complex on `U` and the complex on `U` of the family `ρ ↦ A (ρ ∪ {j₀})`.
* `AmbCechInsertIff` — (T1-b, one step of "exactness depends only on the radical") in a
  commutative ring `K` with a multiplicative increasing family: if elements `u_i ∈ A {j₀}`
  (`i ∈ U`) have sum `1` and `u_i^k · A({j₀, i} ∪ ρ) ⊆ A({j₀} ∪ ρ)` for large `k`, then the
  complexes on `U ∪ {j₀}` and on `U` are exact at the same positions.
* `AmbCechReindex` — reindexing along a strictly monotone map.
* `AmbCechFlatBaseChange` — (T1-c) flat base change of exactness.

Not stated: cohomology groups, quasi-isomorphisms, the statement "the complexes on two families
generating ideals with the same radical are quasi-isomorphic" for a module (only the step above,
for families of subgroups), the product cover (T3).
-/
public import QHKernels.Spec.CechRees
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Order.Hom.Basic

@[expose] public section

namespace QHKernels.Spec

open TensorProduct

universe u v w w'

section Amb

variable {K : Type v} [AddCommGroup K] {J : Type} [LinearOrder J]

/-- The alternating Čech differential on functions `Finset J → K`:
`(d c) τ = Σ_{i ∈ τ} (-1)^{#{j ∈ τ : j < i}} · c (τ ∖ {i})`. -/
def ambCechD (c : Finset J → K) : Finset J → K :=
  fun τ => ∑ i ∈ τ, locCechSign i τ • c (τ.erase i)

/-- Exactness at the position `p` of the complex of the family `A`, restricted to the subsets
of `U`.  See the header. -/
def AmbCechExactOn (U : Finset J) (A : Finset J → AddSubgroup K) (p : ℕ) : Prop :=
  ∀ c : Finset J → K, (∀ σ, c σ ∈ A σ) → (∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c σ = 0) →
    (∀ τ, τ ⊆ U → ambCechD c τ = 0) →
    ∃ b : Finset J → K, (∀ σ, b σ ∈ A σ) ∧ (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
      ∀ τ, τ ⊆ U → ambCechD b τ = c τ

end Amb

/-- Comparison of the complex of localised modules with an ambient complex.  `U ⊆ J` finite;
`φ σ : M[1/x_σ] → K′` additive, injective for `σ ⊆ U` and compatible with the restriction maps
between subsets of `U`; `M[1/x_σ] = 0` for `σ ⊄ U`; `ψ : K → K′` additive injective; for
`σ ⊆ U` the image of `G σ` under `φ σ` is the image of `S σ` under `ψ`.  Then the complex of the
`G σ` is exact at the position `p` iff the complex of the `S σ` on `U` is. -/
def LocCechExactIffAmb : Prop :=
  ∀ (R : Type u) [CommRing R] (J : Type) [LinearOrder J] (x : J → R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (G : ∀ σ : Finset J, AddSubgroup (LocCechObj x M σ))
    (K : Type w) [AddCommGroup K] (K' : Type w') [AddCommGroup K'] (U : Finset J)
    (φ : ∀ σ : Finset J, LocCechObj x M σ →+ K') (ψ : K →+ K') (S : Finset J → AddSubgroup K),
    (∀ σ, σ ⊆ U → Function.Injective (φ σ)) →
    (∀ σ τ : Finset J, σ ⊆ τ → τ ⊆ U → ∀ z, φ τ (locCechRes x M σ τ z) = φ σ z) →
    (∀ σ : Finset J, ¬ σ ⊆ U → ∀ z : LocCechObj x M σ, z = 0) →
    Function.Injective ψ →
    (∀ σ, σ ⊆ U → (G σ).map (φ σ) = (S σ).map ψ) →
    ∀ p : ℕ, LocCechExactAt x M G p ↔ AmbCechExactOn U S p

/-- Local-to-global for exactness (the ambient form of `LocCechExactOfLocal`).  `R₀` a
commutative ring acting on `K` and preserving the subgroups `A σ`.  If for every prime `q` of
`R₀` some `u ∉ q` has the property "every cocycle `c` of position `p` on `U` becomes a
coboundary after multiplication by a power of `u`", the complex on `U` is exact at `p`. -/
def AmbCechExactOfLocal : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] (K : Type v) [AddCommGroup K] [Module R₀ K]
    (J : Type) [LinearOrder J] (U : Finset J) (A : Finset J → AddSubgroup K) (p : ℕ),
    (∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ) →
    (∀ q : Ideal R₀, q.IsPrime → ∃ u : R₀, u ∉ q ∧
      ∀ c : Finset J → K, (∀ σ, c σ ∈ A σ) → (∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c σ = 0) →
        (∀ τ, τ ⊆ U → ambCechD c τ = 0) →
        ∃ (m : ℕ) (b : Finset J → K), (∀ σ, b σ ∈ A σ) ∧
          (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
          ∀ τ, τ ⊆ U → ambCechD b τ = u ^ m • c τ) →
    AmbCechExactOn U A p

/-- (T1-a for one element.)  `R₀` acts on `K` and preserves the `A σ`; `i ∈ U`, `u ∈ R₀`, and
for every `σ ⊆ U` not containing `i` every element of `A (σ ∪ {i})` is carried into `A σ` by a
power of `u`.  Then every cocycle `c` of position `p` on `U` satisfies `u^m • c = d b` on `U`
for some `m` and some cochain `b` of position `p - 1` on `U`. -/
def AmbCechUnitHomotopy : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] (K : Type v) [AddCommGroup K] [Module R₀ K]
    (J : Type) [LinearOrder J] [Fintype J] (U : Finset J) (A : Finset J → AddSubgroup K)
    (p : ℕ) (i : J) (u : R₀), i ∈ U →
    (∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ) →
    (∀ σ : Finset J, σ ⊆ U → i ∉ σ → ∀ z ∈ A (insert i σ), ∃ k : ℕ, u ^ k • z ∈ A σ) →
    ∀ c : Finset J → K, (∀ σ, c σ ∈ A σ) → (∀ σ, ¬ (σ ⊆ U ∧ σ.card = p) → c σ = 0) →
      (∀ τ, τ ⊆ U → ambCechD c τ = 0) →
      ∃ (m : ℕ) (b : Finset J → K), (∀ σ, b σ ∈ A σ) ∧
        (∀ σ, ¬ (σ ⊆ U ∧ σ.card + 1 = p) → b σ = 0) ∧
        ∀ τ, τ ⊆ U → ambCechD b τ = u ^ m • c τ

/-- (T1-a.)  `R₀` acts on `K` and preserves the `A σ`; elements `u i ∈ R₀` (`i ∈ U`) generate
the unit ideal of `R₀`, and for `i ∈ U`, `σ ⊆ U` not containing `i`, every element of
`A (σ ∪ {i})` is carried into `A σ` by a power of `u i`.  Then the complex on `U` is exact at
every position. -/
def AmbCechExactOfUnitIdeal : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] (K : Type v) [AddCommGroup K] [Module R₀ K]
    (J : Type) [LinearOrder J] [Fintype J] (U : Finset J) (A : Finset J → AddSubgroup K)
    (u : J → R₀),
    (∀ (r : R₀) (σ : Finset J), ∀ z ∈ A σ, r • z ∈ A σ) →
    Ideal.span (u '' (U : Set J)) = ⊤ →
    (∀ i ∈ U, ∀ σ : Finset J, σ ⊆ U → i ∉ σ → ∀ z ∈ A (insert i σ),
      ∃ k : ℕ, u i ^ k • z ∈ A σ) →
    ∀ p : ℕ, AmbCechExactOn U A p

/-- (T1-b, the cone, first half.)  `j₀ ∉ U`, `A ρ ⊆ A (ρ ∪ {j₀})` for `ρ ⊆ U`.  If the complex
on `U` is exact at `p` and the complex on `U` of the family `ρ ↦ A (ρ ∪ {j₀})` is exact at
`p - 1` (no condition for `p = 0`), the complex on `U ∪ {j₀}` is exact at `p`. -/
def AmbCechInsert : Prop :=
  ∀ (K : Type v) [AddCommGroup K] (J : Type) [LinearOrder J] (U : Finset J)
    (A : Finset J → AddSubgroup K) (j₀ : J) (p : ℕ), j₀ ∉ U →
    (∀ ρ : Finset J, ρ ⊆ U → A ρ ≤ A (insert j₀ ρ)) →
    AmbCechExactOn U A p →
    (∀ q : ℕ, q + 1 = p → AmbCechExactOn U (fun ρ => A (insert j₀ ρ)) q) →
    AmbCechExactOn (insert j₀ U) A p

/-- (T1-b, the cone, second half.)  `j₀ ∉ U`, `A ρ ⊆ A (ρ ∪ {j₀})` for `ρ ⊆ U`.  If the complex
on `U ∪ {j₀}` is exact at `p` and the complex on `U` of the family `ρ ↦ A (ρ ∪ {j₀})` is exact
at `p`, the complex on `U` is exact at `p`. -/
def AmbCechErase : Prop :=
  ∀ (K : Type v) [AddCommGroup K] (J : Type) [LinearOrder J] (U : Finset J)
    (A : Finset J → AddSubgroup K) (j₀ : J) (p : ℕ), j₀ ∉ U →
    (∀ ρ : Finset J, ρ ⊆ U → A ρ ≤ A (insert j₀ ρ)) →
    AmbCechExactOn (insert j₀ U) A p →
    AmbCechExactOn U (fun ρ => A (insert j₀ ρ)) p →
    AmbCechExactOn U A p

/-- (T1-b, one step: adding to the family an element of the radical of the ideal it generates
does not change exactness.)  `K` a commutative ring, the family `A` increasing and multiplicative
(`A σ · A τ ⊆ A (σ ∪ τ)`, `1 ∈ A ∅`; so `A {j₀}` is a subring), `j₀ ∉ U`, `u i ∈ A {j₀}`
(`i ∈ U`) with `Σ_{i ∈ U} u i = 1`, and for `i ∈ U`, `ρ ⊆ U` not containing `i`, every element
of `A ({j₀, i} ∪ ρ)` is carried into `A ({j₀} ∪ ρ)` by a power of `u i`.  Then for every `p` the
complex on `U ∪ {j₀}` is exact at `p` iff the complex on `U` is.

Reading: `A σ` = a graded piece of `M[1/x_σ]`, `x_{j₀}^m = Σ_{i ∈ U} c_i x_i`,
`u i = c_i x_i / x_{j₀}^m`. -/
def AmbCechInsertIff : Prop :=
  ∀ (K : Type v) [CommRing K] (J : Type) [LinearOrder J] [Fintype J] (U : Finset J)
    (A : Finset J → AddSubgroup K) (j₀ : J) (u : J → K), j₀ ∉ U →
    (∀ σ τ : Finset J, σ ⊆ τ → A σ ≤ A τ) →
    (∀ σ τ : Finset J, ∀ z ∈ A σ, ∀ z' ∈ A τ, z * z' ∈ A (σ ∪ τ)) → (1 : K) ∈ A ∅ →
    (∀ i ∈ U, u i ∈ A {j₀}) → ∑ i ∈ U, u i = 1 →
    (∀ i ∈ U, ∀ ρ : Finset J, ρ ⊆ U → i ∉ ρ → ∀ z ∈ A (insert j₀ (insert i ρ)),
      ∃ k : ℕ, u i ^ k * z ∈ A (insert j₀ ρ)) →
    ∀ p : ℕ, AmbCechExactOn (insert j₀ U) A p ↔ AmbCechExactOn U A p

/-- Reindexing along a strictly monotone map `f : J → J′`: the complex on `f(U)` of a family `A`
indexed by the finite subsets of `J′` is exact at `p` iff the complex on `U` of the family
`σ ↦ A (f(σ))` is. -/
def AmbCechReindex : Prop :=
  ∀ (K : Type v) [AddCommGroup K] (J J' : Type) [LinearOrder J] [LinearOrder J'] (f : J → J'),
    StrictMono f → ∀ (U : Finset J) (A : Finset J' → AddSubgroup K) (p : ℕ),
    AmbCechExactOn (U.image f) A p ↔ AmbCechExactOn U (fun σ => A (σ.image f)) p

/-- (T1-c, flat base change of exactness.)  `B` a flat `R`-algebra, `KP` an `R`-module, `KB` a
`B`-module, `Φ : KP → KB` an `R`-linear map such that `B ⊗_R KP → KB`, `b ⊗ x ↦ b • Φ x`, is
injective; `SP σ ⊆ KP` `R`-submodules and `SB σ ⊆ KB` the `B`-submodules generated by their
images.  If the complex of the `SP σ` on `U` is exact at `p`, so is the complex of the `SB σ`. -/
def AmbCechFlatBaseChange : Prop :=
  ∀ (R : Type u) [CommRing R] (B : Type u) [CommRing B] [Algebra R B] [Module.Flat R B]
    (KP : Type v) [AddCommGroup KP] [Module R KP]
    (KB : Type w) [AddCommGroup KB] [Module B KB] [Module R KB] [IsScalarTower R B KB]
    (Φ : KP →ₗ[R] KB) (J : Type) [LinearOrder J]
    (SP : Finset J → Submodule R KP) (SB : Finset J → Submodule B KB),
    Function.Injective (Φ.liftBaseChange B) →
    (∀ σ, SB σ = Submodule.span B (Φ '' (SP σ : Set KP))) →
    ∀ (U : Finset J) (p : ℕ), AmbCechExactOn U (fun σ => (SP σ).toAddSubgroup) p →
      AmbCechExactOn U (fun σ => (SB σ).toAddSubgroup) p

end QHKernels.Spec

end
