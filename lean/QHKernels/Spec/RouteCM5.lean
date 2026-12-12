module

/-
Spec/RouteCM5.lean — statement drafts for task T057 (= milestones M5 and M6 of
lean/PLAN-scheme-M.md): the invariants (I1)–(I4) of "route C", the bridge between M3 and M4, the
loop and the end, after docs/notes-ja/route-c-proof-2026-12-10.md §1–§3, §5.6–§5.7, §6.

STATUS 2026-12-10: drafted by AI, unreviewed.  Compiles.  No proofs in this file.
A proof draft of a statement, if one exists, is registered in `lean/targets.txt`; nothing counts
as verified until the gate passes in CI on main.

Content (in the order of the dependency graph).
* Lattices: `StepLatticeFree` (`M″` has a finite ℤ-basis), `CyclicQuotientExists` (the choice of
  `ω̄`), `SubgroupsOfIndexFinite` (finitely many subgroups of a given index).
* Facts G3 and Lemma 1 of the note: `StabDegreesGenerated`, `SemistableSubsetGood`.
* Bridge M3 ↔ M4 and S1(7): `StepAwaySmooth` (`A″_{h^r}` is smooth when `A_h` is).
* The invariants: `RouteCInv` (a structure in `Prop`), the conclusion `RouteCModel`.
* `RouteCStart` (§3), `RouteCStepInv` (§5.7), `ProjIsoOverUnitLocusRestrict` (M6, local form),
  `RouteCEnd` (§6), `RouteCLoop` (the iteration).
The final statements are `StatementMScheme` and `StatementMSchemeIsoOffVertex` of
Spec/StatementM.lean; they are not restated here.

Design notes (for the reviewer).
* The loop is not a sequence of rings.  `RouteCLoop` is a statement about every datum satisfying
  `RouteCInv`; its conclusion `RouteCModel k R Ρ` mentions only the base `R` and the set `Ρ ⊆ R`,
  which do not change in a step.  The proof is an induction on the measure of `StepTermination`.
* Universes.  The rings `k`, `R`, `A` live in one universe `u`; the grading group `ι` and the index
  type `J` of the generators live in `Type` (universe 0).  This is what keeps the loop in one
  universe: the model of `StepExists` lives in `max u 0 = u`, and the new grading group
  `stepLattice ω` and the new index type `Option J` are again in `Type`.
* `RouteCInv` bundles, for a field `k`, a `k`-algebra `R` and a set `Ρ ⊆ R` (the elements `ρ` of
  (I4)): a domain `A` of finite type over `k`, graded by a group `ι` that is a free ℤ-module of
  finite rank; a finite family of homogeneous generators `x i ∈ A_{d i}`; a set `G` of
  homogeneous primes (the good set); a finite set `Λ` of homomorphisms `ι → ℤ` (certificates);
  `χ ∈ ι`; and a `k`-algebra map `θ : R → A` that is an isomorphism onto `A_0`.
* Differences from the note.  (1) `Ρ` is any set, not a finite one, and its elements are not
  required to cover the punctured cone (that is a property of `(R, Ρ)` used only at the very end).
  (2) (I2) only says that every index is finite; the bound `r_max` is a separate hypothesis where
  it is needed (it exists because the lattices are determined by subsets of the finite family of
  generators).  (3) `χ ≠ 0` is a field of `RouteCInv` (in the note it follows from `Λ ≠ ∅`).
  (4) The finiteness of `𝒩` is obtained from the generators (`StabDegreesGenerated`), not from
  `SubgroupsOfIndexFinite`; the latter is stated and proved as well.
-/
public import QHKernels.Spec.StatementM
public import QHKernels.Spec.RouteCFree
public import QHKernels.Spec.RouteCStep
public import QHKernels.Spec.RouteCM2
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.AlgebraicGeometry.Restrict

@[expose] public section

namespace QHKernels.Spec

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial
open LaurentPolynomial

universe u v w

/-! ### Lattices -/

/-- (b) of the task: the grading group `M″ = stepLattice ω` of the step is again a free
ℤ-module of finite rank when `ι` is.  (A subgroup of `ℤ^n × ℤ`.)

It does NOT state the rank (it is `rank ι + 1`), nor an explicit basis. -/
def StepLatticeFree : Prop :=
  ∀ (ι : Type v) [AddCommGroup ι] (r : ℕ) (ω : ι →+ ZMod r),
    Module.Free ℤ ι → Module.Finite ℤ ι →
    Module.Free ℤ (stepLattice ω) ∧ Module.Finite ℤ (stepLattice ω)

/-- The choice of `ω̄` in §4 of the note: a subgroup `N` of a commutative group `ι` of finite
index `≠ 1` is contained in the kernel of a surjective homomorphism `ι → ℤ/r` for some `r > 1`.
(A non-trivial finite abelian group has a non-trivial cyclic quotient.)

It does NOT state that `r` is prime or that `r` is the index (neither is needed). -/
def CyclicQuotientExists : Prop :=
  ∀ (ι : Type v) [AddCommGroup ι] (N : AddSubgroup ι), N.index ≠ 0 → N.index ≠ 1 →
    ∃ (r : ℕ) (ω : ι →+ ZMod r), 1 < r ∧ Function.Surjective ω ∧ N ≤ ω.ker

/-- (c) of the task: a finitely generated commutative group has only finitely many subgroups of a
given finite index `n ≠ 0`.

It does NOT cover `n = 0` (infinite index; false for `ℤ`).  The loop does not use this statement
(see the file header, difference (4)). -/
def SubgroupsOfIndexFinite : Prop :=
  ∀ (ι : Type v) [AddCommGroup ι], Module.Finite ℤ ι → ∀ n : ℕ, n ≠ 0 →
    {N : AddSubgroup ι | N.index = n}.Finite

/-! ### Fact G3 and Lemma 1 -/

/-- Fact G3 of the note.  Let homogeneous elements `x i ∈ A_{d i}` generate the graded
`k`-algebra `A`, and let `P` be a prime ideal.  If some element of `A_m` lies outside `P`, then
`m` is a sum of degrees `d i` of generators `x i ∉ P`.

`P` need not be homogeneous.  It does NOT state the converse inclusion (true for prime `P`,
immediate). -/
def StabDegreesGenerated : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (J : Type w) (x : J → A) (d : J → ι), (∀ i, x i ∈ 𝒜 (d i)) →
    Algebra.adjoin k (Set.range x) = ⊤ →
    ∀ P : Ideal A, P.IsPrime → ∀ m : ι, (∃ a ∈ 𝒜 m, a ∉ P) →
      m ∈ AddSubmonoid.closure {e | ∃ i, x i ∉ P ∧ d i = e}

/-- Lemma 1 of the note (`U_χ ⊆ G`).  Let `x i ∈ A_{d i}` generate `A`, `G` a set of ideals, `Λ`
a set of homomorphisms `ι → ℤ` that are positive on `χ`, and suppose (I3): every homogeneous
prime outside `G` has a certificate in `Λ`.  Then every homogeneous prime `P` that is
`χ`-semistable — some `f ∈ A_{jχ}`, `j > 0`, lies outside `P` — belongs to `G`.

It does NOT state `U_χ = G` (not needed; not claimed in the note). -/
def SemistableSubsetGood : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (J : Type w) (x : J → A) (d : J → ι), (∀ i, x i ∈ 𝒜 (d i)) →
    Algebra.adjoin k (Set.range x) = ⊤ →
    ∀ (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι), (∀ lam ∈ Λ, 0 < lam χ) →
      (∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → P ∉ G →
        ∃ lam ∈ Λ, ∀ i, x i ∉ P → lam (d i) ≤ 0) →
      ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 →
        ∀ (j : ℕ) (f : A), 0 < j → f ∈ 𝒜 (j • χ) → f ∉ P → P ∈ G

/-! ### The bridge between M3 and M4 -/

/-- (a) of the task = Proposition (i) of the note §5.6 (with S1(7)): smoothness passes to the
step.  Let `k` be Noetherian, `(B, ℬ, φ)` a graded model of the step of `(A, 𝒜, ω)` (`IsStep`),
`h ∈ A_m` homogeneous and `h″ ∈ B` the element `h^r` (`φ h″ = C (h ^ r)`).  If the localisation
`A_h` is smooth over `k`, then so is `B_{h″}`.

In the proof `B_{h″}` is identified with `weightedReesAdjoin 𝒢 r` for the `ZMod r`-grading `𝒢` of
`A_h` induced by `ω`, to which `WeightedReesSmooth` (M3) applies.
It does NOT state smoothness of `B` (false in general), nor anything for an element of `B` that
is not an `r`-th power from `A`. -/
def StepAwaySmooth : Prop :=
  ∀ (k : Type u) [CommRing k] [IsNoetherianRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (r : ℕ) [NeZero r] (ω : ι →+ ZMod r)
    (B : Type w) [CommRing B] [Algebra k B] (ℬ : stepLattice ω → Submodule k B)
    [GradedAlgebra ℬ] (φ : B →ₐ[k] A[T;T⁻¹]), IsStep 𝒜 ω ℬ φ →
    ∀ (m : ι) (h : A) (h'' : B), h ∈ 𝒜 m → φ h'' = C (h ^ r) →
      Algebra.Smooth k (Localization.Away h) → Algebra.Smooth k (Localization.Away h'')

/-! ### The invariants -/

/-- The invariants (I1)–(I4) of the note (§1), for a field `k`, a `k`-algebra `R` (the base; it
is `A_0`), a set `Ρ ⊆ R`, and the data of a "pair": a `k`-algebra `A` graded by `ι` (pieces
`𝒜`), homogeneous generators `x i ∈ A_{d i}`, a good set `G`, certificates `Λ`, a character `χ`
and the identification `θ : R → A_0`.

It does NOT say that the action is free on `G`, that the `D(ρ)`, `ρ ∈ Ρ`, cover anything, or
that `Ρ` is non-empty; it does NOT bound the index on `G`. -/
structure RouteCInv {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] (Ρ : Set R)
    {A : Type u} [CommRing A] [Algebra k A] {ι : Type} [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] {J : Type} (x : J → A) (d : J → ι)
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A) : Prop where
  /-- `A` is a domain. -/
  isDomain : IsDomain A
  /-- `A` is of finite type over `k`. -/
  finiteType : Algebra.FiniteType k A
  /-- The grading group is a free ℤ-module … -/
  free : Module.Free ℤ ι
  /-- … of finite rank. -/
  finite : Module.Finite ℤ ι
  /-- The family of generators is finite. -/
  finite_gen : Finite J
  /-- The generators are homogeneous. -/
  gen_mem : ∀ i, x i ∈ 𝒜 (d i)
  /-- The generators generate `A` as a `k`-algebra. -/
  gen_top : Algebra.adjoin k (Set.range x) = ⊤
  /-- The good set consists of homogeneous primes. -/
  good_prime : ∀ P ∈ G, P.IsPrime ∧ P.IsHomogeneous 𝒜
  /-- (I1): near every point of the good set `A` is smooth: some homogeneous `h ∉ P` has `A_h`
  smooth over `k`. -/
  smooth : ∀ P ∈ G, ∃ m, ∃ h ∈ 𝒜 m, h ∉ P ∧ Algebra.Smooth k (Localization.Away h)
  /-- (I2): on the good set the stabilisers are finite. -/
  index_ne_zero : ∀ P ∈ G, (stabLattice 𝒜 P).index ≠ 0
  /-- The set of certificates is finite. -/
  cert_finite : Λ.Finite
  /-- Every certificate is positive on `χ`. -/
  cert_pos : ∀ lam ∈ Λ, 0 < lam χ
  /-- `χ ≠ 0`. -/
  char_ne_zero : χ ≠ 0
  /-- (I3): every homogeneous prime outside the good set has a certificate. -/
  cert : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → P ∉ G →
    ∃ lam ∈ Λ, ∀ i, x i ∉ P → lam (d i) ≤ 0
  /-- (I4), first part: `θ` is injective … -/
  base_injective : Function.Injective θ
  /-- … with image `A_0`. -/
  base_range : ∀ a : A, a ∈ 𝒜 0 ↔ ∃ ρ : R, θ ρ = a
  /-- (I4), second part: for `ρ ∈ Ρ`, the localisation `A_ρ` has a homogeneous unit in every
  degree of `ι`. -/
  units : ∀ ρ ∈ Ρ, ∀ m : ι, ∃ a ∈ 𝒜 m, ∃ c ∈ 𝒜 (-m), ∃ N : ℕ, a * c = θ ρ ^ N

/-- The conclusion of the loop, for a field `k`, a `k`-algebra `R` and a set `Ρ ⊆ R`: there are
a scheme `X'` and `π : X' → Spec R` with `X'` smooth over `k`, `π` proper, `π` birational, and
`π` an isomorphism over each basic open set `D(ρ)`, `ρ ∈ Ρ`.

For `Ρ` = the non-zero homogeneous elements of positive degree of an ℕ-graded `R`, the first
three clauses are the conclusion of `StatementMScheme`, and the last one gives the fourth clause
of `StatementMSchemeIsoOffVertex` (the union of the `D(ρ)` is the punctured cone). -/
def RouteCModel (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (Ρ : Set R) :
    Prop :=
  ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
    Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
    IsProper π ∧
    Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
    ∀ ρ ∈ Ρ, IsIso (π ∣_ (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of R)).Opens))

/-- §3 of the note: the starting pair.  In the setting `QHSetting k R 𝒜` with `R` a domain there
is a datum satisfying `RouteCInv` for the set `Ρ` of the non-zero homogeneous elements of positive
degree of `R`.  (In the proof: `B = R[s]`, `deg s = −1`, graded by `ℤ`; `χ = 1`; `Λ = {id}`;
`G` = the homogeneous primes not containing some generator of positive degree; `θ ρ = ρ s^d` for
`ρ ∈ R_d`.)

It does NOT say that `Ρ` is non-empty (it is empty iff `R = k`), and it does NOT say which datum
is chosen. -/
def RouteCStart : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜], QHSetting k R 𝒜 →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (ι : Type) (_ : AddCommGroup ι)
      (_ : DecidableEq ι) (ℬ : ι → Submodule k B) (_ : GradedAlgebra ℬ) (J : Type)
      (x : J → B) (d : J → ι) (G : Set (Ideal B)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] B),
      RouteCInv {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} ℬ x d G Λ χ θ

/-- §5.7 of the note: one step preserves the invariants and decreases the measure.  Given a
datum satisfying `RouteCInv`, a bound `n` for the index on the good set `G` that is attained at
some `P₀ ∈ G`, and `n > 1`, there is a new datum (ring `B`, grading group `ι'`, …) satisfying
`RouteCInv` for the same `k`, `R`, `Ρ`, on whose good set `G'` the index is at most `n`, and such
that for every value `n'` of the index on `G'` the pair `(n', |𝒩'_{n'}|)` is smaller than
`(n, |𝒩_n|)` in the lexicographic order (`𝒩 = stepExtremal`).

It does NOT say which datum is chosen (in the proof: a model of the step for a surjective
`ω : ι → ℤ/r`, `r > 1`, vanishing on the lattice of `P₀`), and it does NOT cover the case in which
`G'` is empty beyond the invariants (then there is no `n'`). -/
def RouteCStepInv : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (Ρ : Set R)
    (A : Type u) [CommRing A] [Algebra k A] (ι : Type) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (J : Type) (x : J → A) (d : J → ι)
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A),
    RouteCInv Ρ 𝒜 x d G Λ χ θ →
    ∀ (n : ℕ) (P₀ : Ideal A), P₀ ∈ G → (∀ P ∈ G, (stabLattice 𝒜 P).index ≤ n) →
      (stabLattice 𝒜 P₀).index = n → 1 < n →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (ι' : Type) (_ : AddCommGroup ι')
      (_ : DecidableEq ι') (ℬ : ι' → Submodule k B) (_ : GradedAlgebra ℬ) (J' : Type)
      (x' : J' → B) (d' : J' → ι') (G' : Set (Ideal B)) (Λ' : Set (ι' →+ ℤ)) (χ' : ι')
      (θ' : R →ₐ[k] B),
      RouteCInv Ρ ℬ x' d' G' Λ' χ' θ' ∧
      (∀ P' ∈ G', (stabLattice ℬ P').index ≤ n) ∧
      ∀ n' : ℕ, (∃ P' ∈ G', (stabLattice ℬ P').index = n') →
        Prod.Lex (· < ·) (· < ·) (n', (stepExtremal ℬ G' n').ncard)
          (n, (stepExtremal 𝒜 G n).ncard)

/-- M6, local form (the form of L10 left open in Spec/RouteCM2.lean).  Under the hypotheses of
`ProjIsoOverUnitLocus` — `(S, ℬ)` an ℕ-graded domain, `d > 0`, `g ∈ S_d`, `ρ ∈ S_0`,
`F = g ρ ≠ 0`, and every `a ∈ S_{n d}` can be moved to degree 0 along `g` — the structure
morphism `Proj ℬ → Spec S_0` restricts to an isomorphism over the basic open set `D(ρ)`.

It does NOT state that the morphism is an isomorphism over a larger open set. -/
def ProjIsoOverUnitLocusRestrict : Prop :=
  ∀ (S : Type u) [CommRing S] [IsDomain S] (τ : Type v) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (d : ℕ), 0 < d → ∀ (g : S) (ρ : ℬ 0) (F : S), F ∈ ℬ d →
    g ∈ ℬ d → F = g * ρ → F ≠ 0 →
    (∀ (n : ℕ), ∀ a ∈ ℬ (n * d), ∃ b ∈ ℬ 0, b * g ^ n = a * (ρ : S) ^ n) →
    IsIso (Proj.toSpecZero ℬ ∣_
      (PrimeSpectrum.basicOpen ρ : (Spec (CommRingCat.of (ℬ 0))).Opens))

/-- §6 of the note: the end.  If a datum satisfies `RouteCInv` and the action is free on the
good set (`stabLattice 𝒜 P = ⊤` for all `P ∈ G`, i.e. `r_max = 1`), `R` is a domain, and `Ρ` is
non-empty and does not contain `0`, then the conclusion `RouteCModel k R Ρ` holds.  (In the
proof: `X' = Proj ⊕_{j ≥ 0} A_{jχ}`.)

It does NOT cover `Ρ = ∅` (then `Proj` can be empty; the case `R = k` of the note). -/
def RouteCEnd : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R] (Ρ : Set R)
    (A : Type u) [CommRing A] [Algebra k A] (ι : Type) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (J : Type) (x : J → A) (d : J → ι)
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A),
    RouteCInv Ρ 𝒜 x d G Λ χ θ → (∀ P ∈ G, stabLattice 𝒜 P = ⊤) →
    Ρ.Nonempty → (∀ ρ ∈ Ρ, ρ ≠ 0) → RouteCModel k R Ρ

/-- The loop (§5.7, corollary, and §6): every datum satisfying `RouteCInv`, over a domain `R`
and with `Ρ` non-empty and not containing `0`, gives the conclusion `RouteCModel k R Ρ`.

No hypothesis on the stabilisers: the proof iterates `RouteCStepInv` (well-founded induction on
the measure) until `RouteCEnd` applies. -/
def RouteCLoop : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R] (Ρ : Set R)
    (A : Type u) [CommRing A] [Algebra k A] (ι : Type) [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (J : Type) (x : J → A) (d : J → ι)
    (G : Set (Ideal A)) (Λ : Set (ι →+ ℤ)) (χ : ι) (θ : R →ₐ[k] A),
    RouteCInv Ρ 𝒜 x d G Λ χ θ → Ρ.Nonempty → (∀ ρ ∈ Ρ, ρ ≠ 0) → RouteCModel k R Ρ

end QHKernels.Spec

end
