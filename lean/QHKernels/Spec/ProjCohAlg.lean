module

/-
Spec/ProjCohAlg.lean — statement drafts for packages P1 (algebra side), P2 and P3 of
lean/PLAN-rationality.md §7 and docs/notes-ja/rationality-route-c-2026-12-10.md §4 ((S-Proj),
(S-Start)): the degree-0 Čech complex of an ℕ-graded ring, written with `LocCechExactAt` and
`locCechPiece` of Spec/CechRees.lean; its transport from the ray subring to the multigraded ring;
the start `B = R[s]`.

STATUS: drafted by AI, unreviewed.  Compiles.

This file does not import Spec/ProjCoh.lean or Spec/SchemeCoh.lean.  (When it was written both
Spec/SchemeCoh.lean and Spec/CechRees.lean declared `QHKernels.Spec.locCechD`; the declaration of
Spec/SchemeCoh.lean is now `locTupleCechD`, so that obstruction is gone.)  It meets the sheaf
side in `AwayCechExactAt` of Spec/CechCompare.lean:
`ProjCohVanishingIffAway` (Spec/ProjCoh.lean): `H^{n+1}(Proj S, O) = 0 ↔ AwayCechExactAt … (n + 2)`;
`AwayCechIffLocCech` (here): `AwayCechExactAt … p ↔ LocCechExactAt …  p`.
The composite is not stated in this file (it needs both files).

Only `def`s.  The only definition that is not a `Prop` is `natPieceInt` (no proof inside).

Content.
* `natPieceInt ℬ : ℤ → AddSubgroup S`: an ℕ-grading read as a family indexed by `ℤ` (`⊥` in
  negative degrees), the format of `locCechPiece`.
* `AwayCechIffLocCechOfEmbedding` — the common form of the next two: `(S, ℬ)` ℕ-graded,
  `φ : S → A` an injective ring map, `𝒜' : ℤ → AddSubgroup A` with `𝒜' j = φ(ℬ j)` for `j ≥ 0`;
  then the Čech complex of the `(S_{F_σ})_0` and the complex of the pieces of degree `0` of the
  `A[1/φ(F_σ)]` are exact at the same positions.
* `AwayCechIffLocCech` — (P1, algebra side) `φ = id`.
* `RayCechIffMultigraded` — (P2) for a ray subring `(S, ℬ, φ)` of a graded ring `(A, 𝒜)` and the
  ray `χ`: degree-0 Čech exactness of `S` on the `F j` iff multidegree-0 Čech exactness of `A`
  on the `φ (F j)`.
* `ReesStartCechDegreeZero` — (P3, (S-Start)) for `B = R[s]`: the degree-0 Čech complex of `B`
  on the `f i` is exact at a position iff the degree-`n` Čech complexes of `R` are, for all
  `n ≥ 0`.

Not stated: that the `φ (F j)` generate `rayIrrelevant 𝒜 χ` up to radical iff the `F j`
generate `S_+` up to radical (not needed for the equivalences here; needed to apply
`ProjCohVanishingIffAway`); independence of the generators up to radical (T1-b); any
statement with cohomology groups; the comparison with `Spec.cechD` of Spec/GradedCech.lean and
with Spec/GradedDuality.lean (see the report of the run: the Čech complexes there are complexes
of subgroups of a Laurent polynomial ring or of a fraction field, indexed by all tuples; a bridge
"`LocCechExactAt` of the pieces ⇔ their exactness" is needed and is not written).
-/
public import QHKernels.Spec.CechRees
public import QHKernels.Spec.CechCompare
public import QHKernels.Spec.RouteCRay
public import QHKernels.Spec.Rees

@[expose] public section

namespace QHKernels.Spec

universe u v w

/-- An ℕ-grading `ℬ` read as a family of additive subgroups indexed by `ℤ`: `ℬ d` for `d ≥ 0`
and `⊥` for `d < 0`. -/
def natPieceInt {S : Type u} [AddGroup S] {τ : Type*} [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) (d : ℤ) : AddSubgroup S :=
  if 0 ≤ d then AddSubgroup.ofClass (ℬ d.toNat) else ⊥

/-- Common form of `AwayCechIffLocCech` and `RayCechIffMultigraded`.  `(S, ℬ)` an ℕ-graded
commutative ring, `F j ∈ ℬ (m j)` a family of homogeneous elements (any degrees `m j ≥ 0`,
`J` any linearly ordered type), `φ : S → A` an injective ring map, `𝒜' : ℤ → AddSubgroup A` a
family with `𝒜' j = φ(ℬ j)` for all `j : ℕ` (nothing is assumed about `𝒜' d`, `d < 0`, and
`𝒜'` is not assumed to be a grading).  Then for every position `p`: the alternating Čech
complex of the rings `(S_{F_σ})_0` is exact at `p` iff the complex of the degree-0 pieces
`locCechPiece … 0 σ ⊆ A[1/∏_{i ∈ σ} φ (F i)]` is exact at `p` (`LocCechExactAt`).

Positions `0` and `1` (the augmentation `(S_1)_0 = S_0`) are included. -/
def AwayCechIffLocCechOfEmbedding : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type v) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (J : Type) [LinearOrder J] (F : J → S) (m : J → ℕ)
    (hF : ∀ j, F j ∈ ℬ (m j)) (A : Type w) [CommRing A] (φ : S →+* A)
    (𝒜' : ℤ → AddSubgroup A), Function.Injective φ →
    (∀ (j : ℕ) (a : A), a ∈ 𝒜' (j : ℤ) ↔ ∃ b ∈ ℬ j, φ b = a) →
    ∀ p : ℕ, AwayCechExactAt ℬ F m hF p ↔
      LocCechExactAt (fun j => φ (F j)) A
        (locCechPiece (fun j => φ (F j)) A 𝒜' (fun j => (m j : ℤ)) 0) p

/-- (P1, algebra side.)  `(S, ℬ)` an ℕ-graded commutative ring, `F j ∈ ℬ (m j)`.  For every
position `p`: the alternating Čech complex of Mathlib's homogeneous localisations
`(S_{F_σ})_0` (`AwayCechExactAt`) is exact at `p` iff the degree-0 part of the augmented
alternating Čech complex of `S` on the `F j` (`LocCechExactAt` with `locCechPiece … 0`, the format
of Spec/CechRees.lean) is exact at `p`. -/
def AwayCechIffLocCech : Prop :=
  ∀ (S : Type u) [CommRing S] (τ : Type v) [SetLike τ S] [AddSubgroupClass τ S]
    (ℬ : ℕ → τ) [GradedRing ℬ] (J : Type) [LinearOrder J] (F : J → S) (m : J → ℕ)
    (hF : ∀ j, F j ∈ ℬ (m j)) (p : ℕ),
    AwayCechExactAt ℬ F m hF p ↔
      LocCechExactAt F S (locCechPiece F S (natPieceInt ℬ) (fun j => (m j : ℤ)) 0) p

/-- (P2.)  `(A, 𝒜)` a `k`-algebra graded by a commutative group `ι`, `χ : ι`, `(S, ℬ, φ)` a ray
subring (`IsRaySubring 𝒜 χ ℬ φ`: `φ` injective, `φ(ℬ j) = A_{jχ}`), `F j ∈ ℬ (m j)`.  For every
position `p`: the degree-0 part of the Čech complex of `S` on the `F j` is exact at `p` iff the
multidegree-0 part of the Čech complex of `A` on the `φ (F j)` is exact at `p`.

The multidegree-0 part of `A[1/x_σ]`, `x_σ = ∏_{i ∈ σ} φ (F i)` of degree `(Σ m i) χ`, is written
`locCechPiece … 𝒜' m 0 σ` with `𝒜' n = A_{nχ}` (`n : ℤ`): the subgroup generated by the `a / x_σ^k`,
`a ∈ A_{(k Σ m i) χ}`.

No hypothesis on `χ` (if `j ↦ j • χ` is not injective, `IsRaySubring` forces pieces to vanish,
see Spec/RouteCRay.lean), none on the `F j` (they need not generate `S_+`). -/
def RayCechIffMultigraded : Prop :=
  ∀ (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    (ι : Type v) [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]
    (χ : ι) (S : Type u) [CommRing S] [Algebra k S] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    (φ : S →ₐ[k] A), IsRaySubring 𝒜 χ ℬ (φ : S →+* A) →
    ∀ (J : Type) [LinearOrder J] (F : J → S) (m : J → ℕ), (∀ j, F j ∈ ℬ (m j)) → ∀ p : ℕ,
      LocCechExactAt F S (locCechPiece F S (natPieceInt ℬ) (fun j => (m j : ℤ)) 0) p ↔
      LocCechExactAt (fun j => φ (F j)) A
        (locCechPiece (fun j => φ (F j)) A (fun n : ℤ => (𝒜 (n • χ)).toAddSubgroup)
          (fun j => (m j : ℤ)) 0) p

/-- (P3, (S-Start).)  `(R, 𝒜)` an ℕ-graded commutative ring, `f j ∈ 𝒜 (deg j)`, `B = R[s]`
(`Polynomial R`, `s = X`) with the pieces `reesPiece 𝒜 n` (`deg (a s^e) = deg a − e`).  For
every position `p`: the degree-0 part of the Čech complex of `B` on the constants `f j` is exact
at `p` iff for every `n ≥ 0` the degree-`n` part of the Čech complex of `R` on the `f j` is exact
at `p`.  (The degree-0 part of `B[1/f_σ]` is `⊕_{n ≥ 0} [R[1/f_σ]]_n s^n`.)

THIS STATEMENT IS FALSE when the index set `J` is infinite (counterexample: header of
Spec/RationalO.lean), and it has no line in `lean/targets.txt`.  The version for a finite index
set is `ReesStartCechDegreeZeroFinite` of Spec/RationalO.lean.

`reesPiece 𝒜 n` is a set; `AddSubgroup.closure` of it is used (it is
closed under addition when the `𝒜 i` are subgroups; not stated). -/
def ReesStartCechDegreeZero : Prop :=
  ∀ (R : Type u) [CommRing R] (τ : Type v) [SetLike τ R] [AddSubgroupClass τ R]
    (𝒜 : ℕ → τ) [GradedRing 𝒜] (J : Type) [LinearOrder J] (f : J → R) (deg : J → ℕ),
    (∀ j, f j ∈ 𝒜 (deg j)) → ∀ p : ℕ,
      LocCechExactAt (fun j => Polynomial.C (f j)) (Polynomial R)
        (locCechPiece (fun j => Polynomial.C (f j)) (Polynomial R)
          (fun n : ℤ => AddSubgroup.closure (reesPiece 𝒜 n)) (fun j => (deg j : ℤ)) 0) p ↔
      ∀ n : ℕ, LocCechExactAt f R
        (locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ)) p

end QHKernels.Spec

end
