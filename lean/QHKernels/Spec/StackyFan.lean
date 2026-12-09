module

/-
Spec/StackyFan.lean — task T008: stacky fans, star subdivision, root construction, and the
statement shape of Bergh's Algorithms A and B (toric, purely combinatorial).
Sources: docs/notes-ja/bergh-algorithm.md (Bergh, arXiv:1409.5713, Def 3.2, 3.5, 3.6, 3.8,
Section 3.5, Algorithms A and B) and package/ToricDestackification.m2.

STATUS 2026-12-09: drafted by an AI assistant; compiles; NOT reviewed by a human; not in spec.lock.
The definitions were written from the Japanese working note, not from Bergh's PDF.
2026-12-10 (task T034): compared by an AI assistant with arXiv:1409.5713v1, Def 2.6, 3.2, 3.5,
3.6, 3.8, Section 3.5, Algorithms A and B (pp. 8-16).  No definition or statement was changed;
two comments were corrected (the lattice, and the reading of "independent" in StackyFanAlgA).
Still NOT reviewed by a human.

Choice of formulation.
* The lattice is `N = ℤ^n` (`Lat n = Fin n → ℤ`), as in the Macaulay2 package.  This agrees with
  Bergh, Def 3.2 (v1), where `N` is a finitely generated free abelian group.
* A ray `ρ` with its stacky structure is recorded by the single non-zero vector `β(ρ) ∈ ℤ^n`.
  The primitive generator is `primPart (β ρ)`, the label (`ℓ_ρ` in the package) is
  `content (β ρ)`, and `β ρ = ℓ_ρ · u_ρ`.
* A stacky fan is a finite set `cones` of cones, each cone a finite set of such vectors.  The
  fan it describes consists of these cones and all their faces (subsets).  `cones` need not be
  the set of maximal cones.
* Bergh orders the rays (needed to make the algorithms deterministic and functorial).  The order
  is NOT modelled: the statements below only say that a suitable finite sequence exists.
* Bergh requires the support to span `N_ℝ`; this is NOT required here.
* The multiplicity of a cone is the number of lattice points of the half-open parallelotope
  spanned by the primitive generators (Bergh, Section 3.5), not a gcd of minors.
Only definitions and `def … : Prop`; no proofs.
-/
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace QHKernels.Spec

/-- The lattice `N = ℤ^n`. -/
abbrev Lat (n : ℕ) : Type := Fin n → ℤ

/-- The content of a lattice vector: the gcd of its coordinates (`0` for the zero vector).
For `v = β(ρ)` this is the label `ℓ_ρ` of the ray. -/
def content {n : ℕ} (v : Lat n) : ℕ := Finset.univ.gcd fun i => (v i).natAbs

/-- The primitive part `v / content v` (the zero vector if `v = 0`).  For `v = β(ρ)` this is the
primitive generator `u_ρ` of the ray. -/
def primPart {n : ℕ} (v : Lat n) : Lat n := fun i => v i / (content v : ℤ)

/-- A lattice vector seen in `ℚ^n`. -/
def toQ {n : ℕ} (v : Lat n) : Fin n → ℚ := fun i => (v i : ℚ)

/-- The rational cone spanned by a finite set of lattice vectors. -/
def coneQ {n : ℕ} (c : Finset (Lat n)) : Set (Fin n → ℚ) :=
  {x | ∃ a : Lat n → ℚ, (∀ ρ ∈ c, 0 ≤ a ρ) ∧ x = ∑ ρ ∈ c, a ρ • toQ ρ}

/-- Raw data of a stacky fan in `ℤ^n`: a finite set of cones, each given by the vectors `β(ρ)`
of its rays.  No condition is imposed here; see `IsStackyFan`. -/
structure StackyFan (n : ℕ) where
  /-- The generating cones; all their subsets are the cones of the fan. -/
  cones : Finset (Finset (Lat n))

/-- The rays of a stacky fan (as vectors `β(ρ)`). -/
def StackyFan.rays {n : ℕ} (F : StackyFan n) : Finset (Lat n) := F.cones.biUnion id

/-- Well-formedness: every cone is simplicial (its vectors are linearly independent over `ℚ`),
and two cones meet along the cone of their common rays.  The second condition also forces two
vectors of the fan on the same ray to be equal, so `β` is well defined on rays.
NOT required: completeness, or that the support spans `ℚ^n`. -/
def StackyFan.IsStackyFan {n : ℕ} (F : StackyFan n) : Prop :=
  (∀ c ∈ F.cones, LinearIndependent ℚ fun ρ : {ρ // ρ ∈ c} => toQ ρ.1) ∧
  (∀ c₁ ∈ F.cones, ∀ c₂ ∈ F.cones, coneQ c₁ ∩ coneQ c₂ ⊆ coneQ (c₁ ∩ c₂))

/-- The lattice points of the half-open parallelotope `P_σ = {Σ λ_u u | 0 ≤ λ_u < 1}`, `u`
running over the primitive generators of the rays of `σ`.  The labels play no part. -/
def boxPoints {n : ℕ} (σ : Finset (Lat n)) : Set (Lat n) :=
  {x | ∃ a : Lat n → ℚ, (∀ u ∈ σ.image primPart, 0 ≤ a u ∧ a u < 1) ∧
    toQ x = ∑ u ∈ σ.image primPart, a u • toQ u}

/-- The multiplicity of a cone: the number of lattice points of `P_σ` (Bergh, Section 3.5).
Meaningful for simplicial cones; for other finite sets of vectors the value has no meaning. -/
noncomputable def mult {n : ℕ} (σ : Finset (Lat n)) : ℕ := Nat.card (boxPoints σ)

/-- Bergh Def 3.8: the ray `ρ` is independent in the cone `σ` if removing it does not change
the multiplicity. -/
def Independent {n : ℕ} (ρ : Lat n) (σ : Finset (Lat n)) : Prop := mult (σ.erase ρ) = mult σ

/-- A stacky fan is smooth if every generating cone has multiplicity 1.  (This is smoothness of
the coarse space; the labels need not be 1.) -/
def StackyFan.Smooth {n : ℕ} (F : StackyFan n) : Prop := ∀ c ∈ F.cones, mult c = 1

/-- Bergh Def 3.5, stacky star subdivision at the cone `σ`: the new ray is `v = Σ_{ρ ∈ σ} β(ρ)`
(not divided by its content), and every generating cone `c ⊇ σ` is replaced by the cones
`(c ∖ {ρ}) ∪ {v}`, `ρ ∈ σ`. -/
def StackyFan.star {n : ℕ} (F : StackyFan n) (σ : Finset (Lat n)) : StackyFan n where
  cones := (F.cones.filter fun c => ¬ σ ⊆ c) ∪
    (F.cones.filter fun c => σ ⊆ c).biUnion fun c =>
      σ.image fun ρ => insert (∑ τ ∈ σ, τ) (c.erase ρ)

/-- Multiply the vector `ρ₀` by `d`, leave every other vector unchanged. -/
def scaleRay {n : ℕ} (ρ₀ : Lat n) (d : ℕ) (ρ : Lat n) : Lat n := if ρ = ρ₀ then d • ρ else ρ

/-- Bergh Def 3.6, root construction of order `d` along one ray `ρ₀`: `β(ρ₀)` is multiplied by
`d`.  (Bergh's root construction along several rays with weights is a composition of these.) -/
def StackyFan.root {n : ℕ} (F : StackyFan n) (ρ₀ : Lat n) (d : ℕ) : StackyFan n where
  cones := F.cones.image fun c => c.image (scaleRay ρ₀ d)

/-- One stacky modification: a star subdivision at a non-empty face of a generating cone, or a
root construction of order `d ≥ 1` along a ray of the fan. -/
def StackyFan.Step {n : ℕ} (F F' : StackyFan n) : Prop :=
  (∃ σ : Finset (Lat n), σ.Nonempty ∧ (∃ c ∈ F.cones, σ ⊆ c) ∧ F' = F.star σ) ∨
  (∃ ρ ∈ F.rays, ∃ d : ℕ, 0 < d ∧ F' = F.root ρ d)

/-- One modification of a stacky fan with a distinguished set of rays `D` (Bergh Def 2.6) in
which only the distinguished part is touched: a star subdivision at a cone containing at least
one distinguished ray (the new ray becomes distinguished), or a root construction along a
distinguished ray. -/
def StackyFan.DistStep {n : ℕ} (P P' : StackyFan n × Finset (Lat n)) : Prop :=
  (∃ σ : Finset (Lat n), (∃ c ∈ P.1.cones, σ ⊆ c) ∧ (σ ∩ P.2).Nonempty ∧
    P' = (P.1.star σ, insert (∑ τ ∈ σ, τ) P.2)) ∨
  (∃ ρ ∈ P.2, ρ ∈ P.1.rays ∧ ∃ d : ℕ, 0 < d ∧
    P' = (P.1.root ρ d, P.2.image (scaleRay ρ d)))

/-- StackyFan1 (Bergh, Section 3.5: "the multiplicity of a cone is preserved by the root
construction"): scaling one vector of a cone by `d ≥ 1` does not change its multiplicity. -/
def StackyFan1 : Prop :=
  ∀ (n : ℕ) (σ : Finset (Lat n)) (ρ₀ : Lat n) (d : ℕ), 0 < d →
    mult (σ.image (scaleRay ρ₀ d)) = mult σ

/-- StackyFan2 (sanity of the definition of multiplicity): the zero cone has multiplicity 1, and
so has every cone with one non-zero ray, whatever its label. -/
def StackyFan2 : Prop :=
  ∀ (n : ℕ), mult (∅ : Finset (Lat n)) = 1 ∧ ∀ v : Lat n, v ≠ 0 → mult {v} = 1

/-- StackyFan3 (the stopping test B1 of Algorithm B is the right one): every non-zero cone of
the fan has at least one independent ray if and only if the fan is smooth.
NOT stated: that Algorithm B reaches this situation. -/
def StackyFan3 : Prop :=
  ∀ (n : ℕ) (F : StackyFan n),
    (∀ c ∈ F.cones, ∀ σ ⊆ c, σ.Nonempty → ∃ ρ ∈ σ, Independent ρ σ) ↔ F.Smooth

/-- StackyFan4 (the two modifications are well defined): a stacky modification of a well-formed
stacky fan is a well-formed stacky fan with the same support.
NOT stated: that the modification is a morphism of toric stacks, or birational. -/
def StackyFan4 : Prop :=
  ∀ (n : ℕ) (F F' : StackyFan n), F.IsStackyFan → F.Step F' →
    F'.IsStackyFan ∧ (⋃ c ∈ F'.cones, coneQ c) = ⋃ c ∈ F.cones, coneQ c

/-- StackyFanAlgB (statement shape of Bergh's Algorithm B, existence only): every well-formed
stacky fan becomes smooth after finitely many star subdivisions and root constructions.
NOT stated: that the sequence is the one Algorithm B computes, functoriality, the order of the
rays, or any statement about toric stacks.  Termination of Algorithm B implies this. -/
def StackyFanAlgB : Prop :=
  ∀ (n : ℕ) (F : StackyFan n), F.IsStackyFan →
    ∃ F' : StackyFan n, Relation.ReflTransGen StackyFan.Step F F' ∧
      F'.IsStackyFan ∧ F'.Smooth

/-- StackyFanAlgA (statement shape of Bergh's Algorithm A, existence only): for a well-formed
stacky fan with a set `D` of distinguished rays, finitely many modifications touching only the
distinguished part lead to a fan in which every distinguished ray is independent in every cone
containing it.
NOT stated: the choice of the formal sum `ψ` in step A2, the invariant `β(ψ)`, functoriality.
Reading of "all distinguished rays are independent": independent at every cone of the fan (every
face of a generating cone) that contains the ray.  This is the reading used in Bergh's proof of
correctness of Algorithm A (v1, p. 15: "If σ is a cone containing a distinguished,
non-independent ray δ, then there is a face σ′ of σ containing δ with P_σ′ containing a lattice
point in its relative interior") and in the stopping test of Algorithm B. -/
def StackyFanAlgA : Prop :=
  ∀ (n : ℕ) (F : StackyFan n) (D : Finset (Lat n)), F.IsStackyFan → D ⊆ F.rays →
    ∃ P' : StackyFan n × Finset (Lat n),
      Relation.ReflTransGen StackyFan.DistStep (F, D) P' ∧ P'.1.IsStackyFan ∧
      ∀ c ∈ P'.1.cones, ∀ σ ⊆ c, ∀ ρ ∈ σ, ρ ∈ P'.2 → Independent ρ σ

end QHKernels.Spec

end
