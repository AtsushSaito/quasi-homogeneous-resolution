module

/-
Witness/ModelLaurent.lean — non-vacuity witnesses (gate step 8 of scripts/verify.sh) for the
statements of Spec/RouteCFree.lean and Spec/RouteCUnits.lean.

STATUS 2026-12-11: drafted by an AI assistant; compiles locally (draft).

The instance is the one named in the doc-strings of these statements: the Laurent polynomial
ring `A = ℚ[T, T⁻¹]` with its ℤ-grading (`AddMonoidAlgebra.grade ℚ`, `deg T^n = n`).  It is
smooth over `ℚ`, `T^n` is a homogeneous unit of degree `n`, so every proper ideal has stabiliser
lattice `ℤ` (the action of `𝔾ₘ` on itself is free), and `A_0 = ℚ` is a retract of `A`
(`T ↦ 1`).  The statements quantify over ALL homogeneous primes of `A`, which excludes the
stages of route C (free only on the good set).  No degenerate instance; in
`stabMonoidNegMem`, `stabMonoidIsGroup` the prime is `P = 0` and the degree is `m = 1`.

Auxiliary facts are in the namespace `QHKernels.Witness.Model`.
-/
public import QHKernels.Spec.RouteCFree
public import QHKernels.Spec.RouteCUnits
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

namespace QHKernels.Witness

open QHKernels.Spec
open scoped LaurentPolynomial
open LaurentPolynomial

namespace Model

/-- The ℤ-grading of `ℚ[T, T⁻¹]`, `deg T^n = n`. -/
noncomputable abbrev lauGrade : ℤ → Submodule ℚ ℚ[T;T⁻¹] := AddMonoidAlgebra.grade ℚ

theorem T_mem_lauGrade (n : ℤ) : (T n : ℚ[T;T⁻¹]) ∈ lauGrade n :=
  AddMonoidAlgebra.single_mem_grade n 1

theorem lau_stabLattice_eq_top (P : Ideal ℚ[T;T⁻¹]) (hP : P ≠ ⊤) : stabLattice lauGrade P = ⊤ :=
  eq_top_iff.mpr fun n _ => AddSubgroup.subset_closure
    ⟨T n, T_mem_lauGrade n, fun h => hP (Ideal.eq_top_of_isUnit_mem _ h (isUnit_T n))⟩

theorem lau_free (P : Ideal ℚ[T;T⁻¹]) (hP : P.IsPrime) (_ : P.IsHomogeneous lauGrade) :
    stabLattice lauGrade P = ⊤ :=
  lau_stabLattice_eq_top P hP.ne_top

theorem lau_smooth : Algebra.Smooth ℚ ℚ[T;T⁻¹] := by
  have h1 : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
  have h2 : Algebra.Smooth (Polynomial ℚ) ℚ[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℚ)
  have : IsScalarTower ℚ (Polynomial ℚ) ℚ[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun a => by
    simp [LaurentPolynomial.algebraMap_apply, algebraMap_eq_toLaurent]
  exact Algebra.Smooth.comp ℚ (Polynomial ℚ) ℚ[T;T⁻¹]

theorem T_one_notMem_bot : (T 1 : ℚ[T;T⁻¹]) ∉ (⊥ : Ideal ℚ[T;T⁻¹]) := fun h =>
  (isUnit_T (R := ℚ) 1).ne_zero (Ideal.mem_bot.mp h)

/-- The units `T^n`, as a homomorphism. -/
noncomputable def lauUnits : Multiplicative ℤ →* ℚ[T;T⁻¹]ˣ :=
  (AddMonoidAlgebra.of ℚ ℤ).toHomUnits

theorem lauUnits_mem (m : ℤ) :
    ((lauUnits (Multiplicative.ofAdd m) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ∈ lauGrade m :=
  AddMonoidAlgebra.single_mem_grade m 1

/-- `T ↦ 1`. -/
noncomputable def lauEvalOne : ℚ[T;T⁻¹] →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ 1

theorem lauEvalOne_comp : lauEvalOne.comp (Algebra.ofId ℚ ℚ[T;T⁻¹]) = AlgHom.id ℚ ℚ := by
  ext

end Model

open Model

/-! ### Spec/RouteCFree.lean -/

theorem stabMonoidNegMem : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (P : Ideal A) (_ : P.IsPrime)
    (_ : P.IsHomogeneous 𝒜) (m : ι)
    (_ : ∀ Q : Ideal A, Q.IsPrime → Q.IsHomogeneous 𝒜 → P ≤ Q →
      ∃ n : ℕ, 0 < n ∧ n • m ∈ stabLattice 𝒜 Q)
    (_ : ∃ a ∈ 𝒜 m, a ∉ P), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, ⊥, Ideal.isPrime_bot, Ideal.IsHomogeneous.bot _, 1,
    fun Q hQ hQh _ => ⟨1, one_pos, lau_free Q hQ hQh ▸ AddSubgroup.mem_top _⟩,
    ⟨T 1, T_mem_lauGrade 1, T_one_notMem_bot⟩, trivial⟩⟩

theorem stabMonoidIsGroup : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type) (_ : CommRing A)
    (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜)
    (_ : ∀ Q : Ideal A, Q.IsPrime → Q.IsHomogeneous 𝒜 → (stabLattice 𝒜 Q).FiniteIndex)
    (P : Ideal A) (_ : P.IsPrime) (_ : P.IsHomogeneous 𝒜) (m : ι) (_ : ∃ a ∈ 𝒜 m, a ∉ P),
    True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, fun Q hQ hQh => lau_free Q hQ hQh ▸ inferInstance, ⊥,
    Ideal.isPrime_bot, Ideal.IsHomogeneous.bot _, 1, ⟨T 1, T_mem_lauGrade 1, T_one_notMem_bot⟩,
    trivial⟩⟩

theorem homogeneousPrimeOverGradeZero : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (κ : Type) (_ : Module.Basis κ ℤ ι)
    (I : Ideal (SetLike.GradeZero.subalgebra 𝒜)) (_ : I ≠ ⊤), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, PUnit, Module.Basis.singleton PUnit ℤ, ⊥, bot_ne_top, trivial⟩⟩

theorem freeLocalHomogeneousUnits : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (κ : Type) (_ : Finite κ)
    (_ : Module.Basis κ ℤ ι)
    (_ : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → stabLattice 𝒜 P = ⊤)
    (𝔮 : Ideal (SetLike.GradeZero.subalgebra 𝒜)) (_ : 𝔮.IsPrime), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, PUnit, inferInstance, Module.Basis.singleton PUnit ℤ, lau_free, ⊥,
    Ideal.isPrime_bot, trivial⟩⟩

theorem freeQuotientSmoothAway : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (κ : Type) (b : Module.Basis κ ℤ ι)
    (h : SetLike.GradeZero.subalgebra 𝒜)
    (_ : ∀ j : κ, ∃ a ∈ 𝒜 (b j), ∃ c ∈ 𝒜 (-(b j)), ∃ N : ℕ, a * c = (h : A) ^ N)
    (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, PUnit, Module.Basis.singleton PUnit ℤ, 1,
    fun j => ⟨T _, T_mem_lauGrade _, T _, T_mem_lauGrade _, 0, by
      rw [← T_add, add_neg_cancel, T_zero, pow_zero]⟩,
    lau_smooth, trivial⟩⟩

theorem freeQuotientSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (κ : Type) (_ : Finite κ)
    (_ : Module.Basis κ ℤ ι) (_ : Algebra.Smooth k A)
    (_ : ∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → stabLattice 𝒜 P = ⊤), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, PUnit, inferInstance, Module.Basis.singleton PUnit ℤ, lau_smooth,
    lau_free, trivial⟩⟩

/-! ### Spec/RouteCUnits.lean -/

theorem routeCFormallySmoothOfRetract : Nonempty (Σ' (k : Type) (_ : CommRing k) (C : Type)
    (_ : CommRing C) (_ : Algebra k C) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (i : C →ₐ[k] A) (r : A →ₐ[k] C) (_ : r.comp i = AlgHom.id k C)
    (_ : Algebra.FormallySmooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ, inferInstance, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance,
    Algebra.ofId ℚ ℚ[T;T⁻¹], lauEvalOne, lauEvalOne_comp, lau_smooth.1, trivial⟩⟩

theorem routeCSmoothOfRetract : Nonempty (Σ' (k : Type) (_ : CommRing k) (C : Type)
    (_ : CommRing C) (_ : Algebra k C) (A : Type) (_ : CommRing A) (_ : Algebra k A)
    (i : C →ₐ[k] A) (r : A →ₐ[k] C) (_ : r.comp i = AlgHom.id k C)
    (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ, inferInstance, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance,
    Algebra.ofId ℚ ℚ[T;T⁻¹], lauEvalOne, lauEvalOne_comp, lau_smooth, trivial⟩⟩

theorem routeCGradedUnitsFormallySmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (u : Multiplicative ι →* Aˣ)
    (_ : ∀ m : ι, ((u (Multiplicative.ofAdd m) : Aˣ) : A) ∈ 𝒜 m)
    (_ : Algebra.FormallySmooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, lauUnits, lauUnits_mem, lau_smooth.1, trivial⟩⟩

theorem routeCGradedUnitsSmooth : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (u : Multiplicative ι →* Aˣ)
    (_ : ∀ m : ι, ((u (Multiplicative.ofAdd m) : Aˣ) : A) ∈ 𝒜 m)
    (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, lauUnits, lauUnits_mem, lau_smooth, trivial⟩⟩

theorem routeCGradedUnitsSmoothOfBasis : Nonempty (Σ' (k : Type) (_ : CommRing k) (A : Type)
    (_ : CommRing A) (_ : Algebra k A) (ι : Type) (_ : AddCommGroup ι) (_ : DecidableEq ι)
    (𝒜 : ι → Submodule k A) (_ : GradedAlgebra 𝒜) (κ : Type) (b : Module.Basis κ ℤ ι)
    (_ : ∀ j : κ, ∃ a ∈ 𝒜 (b j), IsUnit a) (_ : Algebra.Smooth k A), True) :=
  ⟨⟨ℚ, inferInstance, ℚ[T;T⁻¹], inferInstance, inferInstance, ℤ, inferInstance, inferInstance,
    lauGrade, inferInstance, PUnit, Module.Basis.singleton PUnit ℤ,
    fun _ => ⟨T _, T_mem_lauGrade _, isUnit_T _⟩, lau_smooth, trivial⟩⟩

end QHKernels.Witness

end
