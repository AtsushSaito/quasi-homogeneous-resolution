module

/-
TopForms/StepFine/HIffMid.lean — the group-theoretic core of the termwise identification in
Proposition 5.5 of docs/notes-ja/rationality-route-c-2026-12-10.md: from an injective `Ψ` onto a
piece, an injective `ψ`, "`y` is in the piece iff `t y ∈ ψ(PA)`", divisibility of the image of
`ψ` by `t`, and `t`-torsion-freeness on the piece, an additive bijection `PC ≃ PA`,
`w ↔ η` iff `t (Ψ w) = ψ η`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Equiv.Basic

@[expose] public section

namespace QHKernels.RationalOmega5

theorem midEquiv {MC MB MA : Type*} [AddCommGroup MC] [AddCommGroup MB] [AddCommGroup MA]
    (Ψ : MC →+ MB) (ψ : MA →+ MB) (t : MB →+ MB)
    (PC : AddSubgroup MC) (PB : AddSubgroup MB) (PA : AddSubgroup MA)
    (hΨinj : Function.Injective Ψ) (hΨmem : ∀ w ∈ PC, Ψ w ∈ PB)
    (hΨsurj : ∀ y ∈ PB, ∃ w ∈ PC, Ψ w = y)
    (hψinj : Function.Injective ψ) (hiff : ∀ y, y ∈ PB ↔ ∃ η ∈ PA, t y = ψ η)
    (hdiv : ∀ η ∈ PA, ∃ y, t y = ψ η) (htf : ∀ y ∈ PB, t y = 0 → y = 0) :
    ∃ F : PC ≃+ PA, ∀ (w : PC) (η : PA), F w = η ↔ t (Ψ w) = ψ η := by
  classical
  have hex : ∀ w : PC, ∃ η : PA, t (Ψ w) = ψ η := fun w => by
    obtain ⟨η, hη, e⟩ := (hiff _).mp (hΨmem w w.2)
    exact ⟨⟨η, hη⟩, e⟩
  choose F0 hF0 using hex
  have huniq : ∀ (w : PC) (η : PA), F0 w = η ↔ t (Ψ w) = ψ η := fun w η =>
    ⟨fun h => h ▸ hF0 w, fun h => Subtype.ext (hψinj ((hF0 w).symm.trans h))⟩
  let F1 : PC →+ PA :=
    { toFun := F0
      map_zero' := (huniq 0 0).mpr (by simp)
      map_add' := fun a b => (huniq (a + b) (F0 a + F0 b)).mpr (by
        rw [AddSubgroup.coe_add, map_add, map_add, hF0, hF0, AddSubgroup.coe_add, map_add]) }
  have hinj : Function.Injective F1 := by
    refine (injective_iff_map_eq_zero F1).mpr fun w hw => ?_
    have h1 : t (Ψ w) = 0 := by
      have := (huniq w 0).mp hw
      simpa using this
    exact Subtype.ext (hΨinj ((htf _ (hΨmem w w.2) h1).trans (map_zero Ψ).symm))
  have hsurj : Function.Surjective F1 := by
    intro η
    obtain ⟨y, hy⟩ := hdiv η η.2
    obtain ⟨w, hw, rfl⟩ := hΨsurj y ((hiff y).mpr ⟨η, η.2, hy⟩)
    exact ⟨⟨w, hw⟩, (huniq ⟨w, hw⟩ η).mpr hy⟩
  exact ⟨AddEquiv.ofBijective F1 ⟨hinj, hsurj⟩, fun w η => huniq w η⟩

/-- A bijective additive map matching two subgroups restricts to an isomorphism of them. -/
theorem exists_subgroupEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (hf : Function.Bijective f) (G : AddSubgroup M) (P : AddSubgroup N)
    (h : ∀ z, z ∈ G ↔ f z ∈ P) : ∃ E : G ≃+ P, ∀ z : G, (E z : N) = f z := by
  let E0 : G →+ P :=
    { toFun := fun z => ⟨f (z : M), (h (z : M)).mp z.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f (a : M) (b : M)) }
  have hinj : Function.Injective E0 := fun a b hab =>
    Subtype.ext (hf.1 (show f (a : M) = f (b : M) from congrArg Subtype.val hab))
  have hsurj : Function.Surjective E0 := fun y => by
    obtain ⟨z, hz⟩ := hf.2 y
    exact ⟨⟨z, (h z).mpr (hz ▸ y.2)⟩, Subtype.ext hz⟩
  exact ⟨AddEquiv.ofBijective E0 ⟨hinj, hsurj⟩, fun z => rfl⟩

end QHKernels.RationalOmega5

end
