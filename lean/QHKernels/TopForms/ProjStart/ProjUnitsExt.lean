module

/-
TopForms/ProjStart/ProjUnitsExt.lean — exterior algebra tools for `Spec.GradedUnitsTopForm`:
the ring homomorphism of exterior algebras induced by a semilinear map, and the removal of a
factor `l_1 ∧ … ∧ l_n` by contractions with a dual family.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

@[expose] public section

namespace QHKernels.RationalOmega3

universe u v

section ExtMap

variable {R S : Type*} [CommRing R] [CommRing S] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- The ring homomorphism `⋀_R M → ⋀_S N` induced by a map `f : M → N` that is semilinear over
a ring homomorphism `r : R → S`. -/
noncomputable def extMap (r : R →+* S) (f : M →ₛₗ[r] N) :
    ExteriorAlgebra R M →+* ExteriorAlgebra S N :=
  letI : Algebra R (ExteriorAlgebra S N) := Algebra.compHom (ExteriorAlgebra S N) r
  (ExteriorAlgebra.lift R (A := ExteriorAlgebra S N)
    ⟨{ toFun := fun m => ExteriorAlgebra.ι S (f m)
       map_add' := fun x y => by rw [map_add, map_add]
       map_smul' := fun a m => by
        rw [f.map_smulₛₗ, map_smul]
        rfl },
      fun m => ExteriorAlgebra.ι_sq_zero (f m)⟩ : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra S N)

theorem extMap_ι (r : R →+* S) (f : M →ₛₗ[r] N) (m : M) :
    extMap r f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι S (f m) := by
  let _ : Algebra R (ExteriorAlgebra S N) := Algebra.compHom (ExteriorAlgebra S N) r
  exact ExteriorAlgebra.lift_ι_apply (R := R) (A := ExteriorAlgebra S N) _ _ m

theorem extMap_algebraMap (r : R →+* S) (f : M →ₛₗ[r] N) (a : R) :
    extMap r f (algebraMap R (ExteriorAlgebra R M) a) =
      algebraMap S (ExteriorAlgebra S N) (r a) := by
  let _ : Algebra R (ExteriorAlgebra S N) := Algebra.compHom (ExteriorAlgebra S N) r
  unfold extMap
  rw [RingHom.coe_coe]
  exact (AlgHom.commutes _ a).trans rfl

theorem extMap_smul (r : R →+* S) (f : M →ₛₗ[r] N) (a : R) (x : ExteriorAlgebra R M) :
    extMap r f (a • x) = r a • extMap r f x := by
  rw [Algebra.smul_def, map_mul, extMap_algebraMap, Algebra.smul_def]

theorem extMap_ιMulti (r : R →+* S) (f : M →ₛₗ[r] N) (n : ℕ) (v : Fin n → M) :
    extMap r f (ExteriorAlgebra.ιMulti R n v) = ExteriorAlgebra.ιMulti S n (fun i => f (v i)) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact extMap_ι r f (v i)

theorem extMap_mem (r : R →+* S) (f : M →ₛₗ[r] N) (n : ℕ) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : extMap r f x ∈ ⋀[S]^n N := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [extMap_ιMulti]
    exact ExteriorAlgebra.ιMulti_range S n ⟨_, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [extMap_smul]; exact Submodule.smul_mem _ _ hx

/-- If `g ∘ f = id` then `extMap s g ∘ extMap r f = id`. -/
theorem extMap_leftInverse (r : R →+* S) (f : M →ₛₗ[r] N) (s : S →+* R) (g : N →ₛₗ[s] M)
    (hsr : ∀ a, s (r a) = a) (hgf : ∀ m, g (f m) = m) (x : ExteriorAlgebra R M) :
    extMap s g (extMap r f x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [extMap_algebraMap, extMap_algebraMap, hsr]
  | ι m => rw [extMap_ι, extMap_ι, hgf]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end ExtMap

section Strip

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The elements `y` such that right multiplication by `y` preserves the kernel of the right
contraction with `ε`.  (Products of vectors killed by `ε` are of this kind.) -/
def KerR (ε : Module.Dual R M) : Set (ExteriorAlgebra R M) :=
  {y | ∀ z : ExteriorAlgebra R M, CliffordAlgebra.contractRight z ε = 0 →
    CliffordAlgebra.contractRight (z * y) ε = 0}

theorem kerR_algebraMap (ε : Module.Dual R M) (a : R) :
    algebraMap R (ExteriorAlgebra R M) a ∈ KerR ε := by
  intro z hz
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, hz, smul_zero]

theorem kerR_ι (ε : Module.Dual R M) {m : M} (hm : ε m = 0) :
    ExteriorAlgebra.ι R m ∈ KerR ε := by
  intro z hz
  have h := CliffordAlgebra.contractRight_mul_ι (Q := (0 : QuadraticForm R M)) ε m z
  rw [hz, hm, zero_smul, zero_mul, sub_zero] at h
  exact h

theorem kerR_mul (ε : Module.Dual R M) {x y : ExteriorAlgebra R M} (hx : x ∈ KerR ε)
    (hy : y ∈ KerR ε) : x * y ∈ KerR ε := by
  intro z hz
  rw [← mul_assoc]
  exact hy _ (hx z hz)

theorem kerR_add (ε : Module.Dual R M) {x y : ExteriorAlgebra R M} (hx : x ∈ KerR ε)
    (hy : y ∈ KerR ε) : x + y ∈ KerR ε := by
  intro z hz
  rw [mul_add, map_add, LinearMap.add_apply, hx z hz, hy z hz, add_zero]

theorem kerR_ιMulti (ε : Module.Dual R M) (n : ℕ) (v : Fin n → M) (hv : ∀ i, ε (v i) = 0) :
    ExteriorAlgebra.ιMulti R n v ∈ KerR ε := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap R (ExteriorAlgebra R M))]
    exact kerR_algebraMap ε 1
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    exact kerR_mul ε (kerR_ι ε (hv 0)) (ih _ fun i => hv i.succ)

theorem contractRight_eq_zero_of_mem_kerR (ε : Module.Dual R M) {y : ExteriorAlgebra R M}
    (hy : y ∈ KerR ε) : CliffordAlgebra.contractRight y ε = 0 := by
  have h := hy 1 (CliffordAlgebra.contractRight_one (Q := (0 : QuadraticForm R M)) ε)
  rwa [one_mul] at h

/-- `ιMulti` of a family with a last vector. -/
theorem ιMulti_snoc (n : ℕ) (v : Fin n → M) (m : M) :
    ExteriorAlgebra.ιMulti R (n + 1) (Fin.snoc v m : Fin (n + 1) → M) =
      ExteriorAlgebra.ιMulti R n v * ExteriorAlgebra.ι R m := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ',
    List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Removal of a factor `l_0 ∧ … ∧ l_{n-1}` on the right, given linear forms `ε_i` with
`ε_i (l_j) = δ_ij`: there is a linear map `Ψ` with `Ψ (y * (l_0 ∧ … ∧ l_{n-1})) = y` for all `y`
in the sets `KerR (ε i)`. -/
theorem exists_strip (n : ℕ) (l : Fin n → M) (ε : Fin n → Module.Dual R M)
    (hδ : ∀ i j, ε i (l j) = if i = j then 1 else 0) :
    ∃ Ψ : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M, ∀ y : ExteriorAlgebra R M,
      (∀ i, y ∈ KerR (ε i)) → Ψ (y * ExteriorAlgebra.ιMulti R n l) = y := by
  induction n with
  | zero =>
    exact ⟨LinearMap.id, fun y _ => by
      rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one, LinearMap.id_apply]⟩
  | succ n ih =>
    obtain ⟨Ψ, hΨ⟩ := ih (fun i => l i.castSucc) (fun i => ε i.castSucc) (fun i j => by
      rw [hδ]
      simp only [Fin.castSucc_inj])
    refine ⟨Ψ ∘ₗ (CliffordAlgebra.contractRight (Q := (0 : QuadraticForm R M))).flip
      (ε (Fin.last n)), fun y hy => ?_⟩
    have hl : l = Fin.snoc (fun i => l i.castSucc) (l (Fin.last n)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
    have hW : ExteriorAlgebra.ιMulti R n (fun i => l i.castSucc) ∈ KerR (ε (Fin.last n)) :=
      kerR_ιMulti _ n _ fun i => by
        rw [hδ]
        simp [(Fin.castSucc_lt_last i).ne']
    have h0 := contractRight_eq_zero_of_mem_kerR _ (kerR_mul _ (hy (Fin.last n)) hW)
    have h1 := CliffordAlgebra.contractRight_mul_ι (Q := (0 : QuadraticForm R M))
      (ε (Fin.last n)) (l (Fin.last n)) (y * ExteriorAlgebra.ιMulti R n (fun i => l i.castSucc))
    have h11 : ε (Fin.last n) (l (Fin.last n)) = 1 := by rw [hδ]; simp
    rw [h0, zero_mul, sub_zero, h11, one_smul] at h1
    rw [LinearMap.comp_apply, LinearMap.flip_apply, hl, ιMulti_snoc, ← mul_assoc]
    rw [h1]
    exact hΨ y fun i => hy i.castSucc

end Strip

end QHKernels.RationalOmega3

end
