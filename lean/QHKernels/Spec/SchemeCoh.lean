module

/-
Spec/SchemeCoh.lean — statement drafts for work package A of lean/PLAN-rationality.md
(cohomology of schemes: localisation Čech complex, affine vanishing, Čech comparison).

STATUS 2026-12-10: drafted by AI, unreviewed.
-/
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

namespace QHKernels.Spec

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u v w x

/-- The Čech differential of a family of modules `N s` indexed by `p`-tuples and `N' t` indexed
by `(p + 1)`-tuples (unordered cochains: all tuples, no alternation condition), for given face
maps `r j t : N (t ∘ j.succAbove) → N' t`:
`(d c) t = ∑ j, (-1) ^ j • r j t (c (t ∘ j.succAbove))`. -/
def locTupleCechD {R : Type u} [CommRing R] {ι : Type w} {p : ℕ} {N : (Fin p → ι) → Type x}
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
        (∀ c : ∀ s : Fin 0 → ι, N 0 s, locTupleCechD (r 0) c = 0 → c = 0) ∧
        ∀ (p : ℕ) (c : ∀ t : Fin (p + 1) → ι, N (p + 1) t), locTupleCechD (r (p + 1)) c = 0 →
          ∃ b : ∀ s : Fin p → ι, N p s, locTupleCechD (r p) b = c

/-! ### Cohomology of schemes (Mathlib's `Sheaf.H'` on the site of opens) -/

/-- The structure sheaf as an `X.Modules`. -/
noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The abelian sheaf underlying an `O_X`-module, on the site of opens of `X`. -/
noncomputable def abSheaf {X : Scheme.{u}} (M : X.Modules) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩

/-- `H^i(U, M) = 0`, with Mathlib's `Sheaf.H'`: `Ext^i` in abelian sheaves on `X` from the free
abelian sheaf on `U` to the abelian sheaf underlying `M`.  (That this agrees with `Ext` in
`X.Modules`, or with the cohomology of the restriction of `M` to `U`, is not stated.) -/
def CohomologyVanishesOn {X : Scheme.{u}} (M : X.Modules) (i : ℕ) (U : X.Opens) : Prop :=
  Limits.IsZero (Sheaf.H'.{u} (abSheaf M) i U)

/-- One half of quasi-coherence, in elementary form: on every affine open `W`, a section of `M`
over a basic open `D(f)` extends to `W` after multiplication by a power of `f`.
(The other half, "a section on `W` that vanishes on `D(f)` is killed by a power of `f`", is not
needed for the vanishing and is not part of this predicate.) -/
def SectionsExtend {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ (W : X.Opens), IsAffineOpen W → ∀ (f : Γ(X, W)) (s : Γ(M, X.basicOpen f)),
    ∃ (n : ℕ) (t : Γ(M, W)), M.presheaf.map (homOfLE (X.basicOpen_le f)).op t =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • s

/-- (A6, engine) Affine vanishing for every `O_X`-module whose sections extend from basic opens
of affine opens up to powers (`SectionsExtend`): `H^i(U, M) = 0` for `U` affine, `i > 0`.
No Noetherian hypothesis, no separatedness. -/
def AffineVanishingOfSectionsExtend : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), SectionsExtend M → ∀ U : X.Opens, IsAffineOpen U →
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn M i U

/-- (A6, structure sheaf) `H^i(U, O_X) = 0` for every affine open `U` of a scheme and `i > 0`. -/
def AffineVanishingStructure : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens), IsAffineOpen U → ∀ i : ℕ, 0 < i →
    CohomologyVanishesOn (structureModule X) i U

/-- (A6) Serre vanishing: `H^i(U, M) = 0` for `M` quasi-coherent (Mathlib's
`SheafOfModules.IsQuasicoherent`), `U` an affine open, `i > 0`. -/
def AffineVanishing : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), M.IsQuasicoherent → ∀ U : X.Opens, IsAffineOpen U →
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn M i U

/-! ### Čech cochains of an abelian presheaf (elementary form) -/

/-- The Čech differential of an abelian presheaf `P` on a topological space, for a family of
opens `U : ι → Opens X`, on unordered cochains: a `p`-cochain is a family
`c s ∈ P(⋂ₖ U (s k))` indexed by ALL tuples `s : Fin (p + 1) → ι` (no alternation condition), and
`(d c) t = ∑ j, (-1) ^ j • (c (t ∘ j.succAbove))|_{⋂ₖ U (t k)}`. -/
def sheafCechD {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type w}
    (U : ι → Opens X) {p : ℕ} (c : ∀ s : Fin (p + 1) → ι, P.obj (op (⨅ k, U (s k)))) :
    ∀ t : Fin (p + 2) → ι, P.obj (op (⨅ k, U (t k))) :=
  fun t => ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
    P.map (homOfLE (le_iInf fun k => iInf_le (fun k => U (t k)) (j.succAbove k))).op
      (c (t ∘ j.succAbove))

/-- The unordered Čech complex of `P` for the family `U` is exact in degree `p + 1`: every
`(p + 1)`-cocycle is the differential of a `p`-cochain.  (Unordered Čech cohomology `Ȟ^{p+1}`
vanishes.  For a finite family it has the same cohomology as the alternating complex; that
comparison is not stated here.) -/
def SheafCechExactAt {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type w}
    (U : ι → Opens X) (p : ℕ) : Prop :=
  ∀ c : (∀ t : Fin (p + 2) → ι, P.obj (op (⨅ k, U (t k)))), sheafCechD P U c = 0 →
    ∃ b : (∀ s : Fin (p + 1) → ι, P.obj (op (⨅ k, U (s k)))), sheafCechD P U b = c

/-- (A3, vanishing form of Leray's theorem) `X` a scheme, `M` an `O_X`-module, `U` a finite
family of opens covering `X` such that `M` has no higher cohomology on every finite intersection
`⋂ₖ U (s k)`.  Then for every `n`: Čech `Ȟ^{n+1}(U, M) = 0` ⇔ `H^{n+1}(X, M) = 0`.

Not stated: an isomorphism `Ȟ^n ≅ H^n` (the plan's `CechComparison`); only the equivalence of
vanishing, degree by degree.  The family may have repetitions and empty members. -/
def CechVanishingIff : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (ι : Type w) [Finite ι] (U : ι → X.Opens), (⨆ i, U i) = ⊤ →
    (∀ (p : ℕ) (s : Fin (p + 1) → ι) (i : ℕ), 0 < i → CohomologyVanishesOn M i (⨅ k, U (s k))) →
    ∀ n : ℕ, (SheafCechExactAt M.presheaf U n ↔ CohomologyVanishesOn M (n + 1) ⊤)

/-- (A3 + A6 for the structure sheaf) for a finite cover of a scheme by opens all of whose finite
intersections are affine (e.g. affine opens of a separated scheme, or the `D₊(f)` of a `Proj`):
`H^{n+1}(X, O_X) = 0` ⇔ the unordered Čech complex of the rings `Γ(⋂ₖ U (s k), O_X)` is exact in
degree `n + 1`. -/
def CechVanishingIffStructure : Prop :=
  ∀ (X : Scheme.{u}) (ι : Type w) [Finite ι] (U : ι → X.Opens), (⨆ i, U i) = ⊤ →
    (∀ (p : ℕ) (s : Fin (p + 1) → ι), IsAffineOpen (⨅ k, U (s k))) →
    ∀ n : ℕ, (SheafCechExactAt (structureModule X).presheaf U n ↔
      CohomologyVanishesOn (structureModule X) (n + 1) ⊤)

end QHKernels.Spec
