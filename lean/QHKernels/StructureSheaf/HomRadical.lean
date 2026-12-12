module

/-
StructureSheaf/HomRadical.lean — a criterion for containment in the radical of a homogeneous ideal.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `le_radical_of_homogeneous_primes`: for a ring graded by a free abelian group and a homogeneous
  ideal `I`, an ideal `I'` contained in every homogeneous prime above `I` is contained in the
  radical of `I`.  (Mathlib's `Ideal.IsHomogeneous.radical_eq` needs a linear order on the grading
  group; it is put on the group inside the proof, as in `isPrime_of_homogeneous_of_basis`.)
-/
public import QHKernels.Resolution.StepBelow

@[expose] public section

namespace QHKernels.RationalO

/-- An ideal contained in every homogeneous prime above a homogeneous ideal `I` is contained in
the radical of `I`, when the grading group is a free ℤ-module. -/
theorem le_radical_of_homogeneous_primes {A ι σ : Type*} [CommRing A] [AddCommGroup ι]
    [inst : DecidableEq ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    [Module.Free ℤ ι] {I I' : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (h : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → I ≤ P → I' ≤ P) : I' ≤ I.radical := by
  classical
  let b := Module.Free.chooseBasis ℤ ι
  let _ : LinearOrder (Module.Free.ChooseBasisIndex ℤ ι) := linearOrderOfSTO WellOrderingRel
  let f : ι → Lex (Module.Free.ChooseBasisIndex ℤ ι →₀ ℤ) := fun m => toLex (b.repr m)
  have hf : Function.Injective f := fun x y h => b.repr.injective (toLex.injective h)
  let lo : LinearOrder ι := LinearOrder.lift' f hf
  have : IsOrderedCancelAddMonoid ι :=
    Function.Injective.isOrderedCancelAddMonoid f (fun x y => by simp [f]) Iff.rfl
  obtain rfl : inst = lo.toDecidableEq := Subsingleton.elim _ _
  rw [hI.radical_eq]
  exact le_sInf fun P hP => h P hP.2.2 hP.1 hP.2.1

end QHKernels.RationalO

end
