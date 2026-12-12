module

/-
TopForms/ProjStart/StepHomDiff.lean — "homogeneous differentials" in coordinates.  `S` a `k`-algebra,
`b` a basis of `Ω_{S/k}`, `𝒮 : ℤ → AddSubgroup S` a multiplicative family, `wt` the degrees of
the basis.  `goodSub b 𝒮 wt e`: the elements `x ∈ 𝒮 e` whose differential has coordinates in
`𝒮 (e - wt i)`.  These subgroups are multiplicative (Leibniz rule).  Also: the coordinates of
`d(ι β)` for a ring homomorphism `ι : B → S` in terms of a basis of `Ω_{B/k}`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

namespace QHKernels.RationalOmega3

open KaehlerDifferential

universe u v w

section Good

variable {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S] {κ : Type w}
  (b : Module.Basis κ S Ω[S⁄k]) (𝒮 : ℤ → AddSubgroup S) (wt : κ → ℤ)

/-- The elements of degree `e` whose differential has homogeneous coordinates. -/
def goodSub (e : ℤ) : AddSubgroup S where
  carrier := {x | x ∈ 𝒮 e ∧ ∀ i, b.repr (D k S x) i ∈ 𝒮 (e - wt i)}
  zero_mem' := ⟨zero_mem _, fun i => by simp⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun i => by
    rw [map_add, map_add, Finsupp.add_apply]
    exact add_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' := fun {x} hx => ⟨neg_mem hx.1, fun i => by
    rw [map_neg, map_neg, Finsupp.neg_apply]
    exact neg_mem (hx.2 i)⟩

theorem mem_goodSub {e : ℤ} {x : S} :
    x ∈ goodSub b 𝒮 wt e ↔ x ∈ 𝒮 e ∧ ∀ i, b.repr (D k S x) i ∈ 𝒮 (e - wt i) := Iff.rfl

theorem goodSub_mul (hmul : ∀ (a c : ℤ) (x y : S), x ∈ 𝒮 a → y ∈ 𝒮 c → x * y ∈ 𝒮 (a + c))
    {a c : ℤ} {x y : S} (hx : x ∈ goodSub b 𝒮 wt a) (hy : y ∈ goodSub b 𝒮 wt c) :
    x * y ∈ goodSub b 𝒮 wt (a + c) := by
  refine ⟨hmul _ _ _ _ hx.1 hy.1, fun i => ?_⟩
  rw [Derivation.leibniz, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  refine add_mem ?_ ?_
  · have h := hmul _ _ _ _ hx.1 (hy.2 i)
    rwa [show a + (c - wt i) = a + c - wt i by ring] at h
  · have h := hmul _ _ _ _ hy.1 (hx.2 i)
    rwa [show c + (a - wt i) = a + c - wt i by ring] at h

end Good

/-- The coordinates of `d(ι β)`, `ι : B → S` a homomorphism of `k`-algebras, in terms of a basis
`d(g j)` of `Ω_{B/k}`. -/
theorem repr_D_ringHom {k : Type u} [CommRing k] {B : Type v} [CommRing B] [Algebra k B]
    {S : Type w} [CommRing S] [Algebra k S] (ι : B →+* S)
    (hι : ∀ c : k, ι (algebraMap k B c) = algebraMap k S c)
    {κ' : Type*} [Fintype κ'] (bB : Module.Basis κ' B Ω[B⁄k]) (g : κ' → B)
    (hg : ∀ j, bB j = D k B (g j)) {κ : Type*} (b : Module.Basis κ S Ω[S⁄k]) (β : B) (i : κ) :
    b.repr (D k S (ι β)) i = ∑ j, ι (bB.repr (D k B β) j) * b.repr (D k S (ι (g j))) i := by
  let _ : Algebra B S := ι.toAlgebra
  have : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun c => (hι c).symm
  have hmap : ∀ x : B, KaehlerDifferential.map k k B S (D k B x) = D k S (ι x) :=
    fun x => KaehlerDifferential.map_D k k B S x
  have h := congrArg (KaehlerDifferential.map k k B S) (bB.sum_repr (D k B β))
  rw [map_sum, hmap] at h
  rw [← h, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hg, hmap, ← algebraMap_smul S (bB.repr (D k B β) j) (D k S (ι (g j))), map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  rfl

end QHKernels.RationalOmega3

end
