module

/-
StructureSheaf/Start.lean — (S-Start) for a finite family: `Spec.ReesStartCechDegreeZeroFinite`.
For `B = R[s]` (`Polynomial R`) and a finite family `f j` of homogeneous elements of `R`, the
degree-0 part of the Čech complex of `B` on the constants `f j` is exact at a position iff the
degree-`n` parts of the Čech complex of `R` are, for all `n ≥ 0`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as verified
until `verify.sh --strict` passes in CI on main.

Method.  For `σ ⊆ J` write `B_σ = B[1/C(f_σ)]`, `R_σ = R[1/f_σ]`.  For every `a : ℕ` there are
`R`-linear maps
* `coeffLoc f a σ : B_σ → R_σ` ("coefficient of `s^a`", `b / 1 ↦ (b.coeff a) / 1`),
* `monomialLoc f a σ : R_σ → B_σ` ("times `s^a`", `r / 1 ↦ (r s^a) / 1`),
compatible with the restriction maps (`coeffLoc_res`, `monomialLoc_res`), hence with the
differential (`coeffLoc_d`, `monomialLoc_d`), with `coeffLoc a ∘ monomialLoc a = id`
(`coeffLoc_monomialLoc`), and every `z ∈ B_σ` is `Σ_{a < M} monomialLoc a (coeffLoc a z)` for
all large `M` (`exists_sum_monomialLoc_coeffLoc`).  `coeffLoc a` maps the degree-0 piece of
`B_σ` into the degree-`a` piece of `R_σ` (`coeffLoc_mem`) and `monomialLoc n` maps the
degree-`n` piece of `R_σ` into the degree-0 piece of `B_σ` (`monomialLoc_mem`).
The finiteness of `J` is used once, to bound `M` over all `σ`.
-/
public import QHKernels.Spec.RationalO
public import QHKernels.Foundations.CechRees.Complex
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

namespace QHKernels.RationalO

open QHKernels.Spec QHKernels.CechRees Polynomial

universe u v

section Maps

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (f : J → R)

omit [LinearOrder J] in
theorem prod_C (σ : Finset J) : ∏ i ∈ σ, C (f i) = C (∏ i ∈ σ, f i) :=
  (map_prod C f σ).symm

/-- On a localisation of `R[s]`, the scalar `r : R` acts as the constant polynomial `C r`. -/
theorem smul_eq_C_smul (S : Submonoid (Polynomial R)) (r : R)
    (z : LocalizedModule S (Polynomial R)) : r • z = C r • z := by
  rw [C_eq_algebraMap, algebraMap_smul]

omit [LinearOrder J] in
theorem exists_C_eq (σ : Finset J) (s : Submonoid.powers (∏ i ∈ σ, C (f i))) :
    ∃ t : Submonoid.powers (∏ i ∈ σ, f i), (s : Polynomial R) = C (t : R) := by
  obtain ⟨_, k, rfl⟩ := s
  exact ⟨⟨(∏ i ∈ σ, f i) ^ k, k, rfl⟩, by rw [prod_C, C_pow]⟩

omit [LinearOrder J] in
theorem C_mem_powers (σ : Finset J) (t : Submonoid.powers (∏ i ∈ σ, f i)) :
    C (t : R) ∈ Submonoid.powers (∏ i ∈ σ, C (f i)) := by
  obtain ⟨_, k, rfl⟩ := t
  exact ⟨k, by rw [prod_C, C_pow]⟩

/-- For `σ ⊆ τ` the powers of `f_σ` act invertibly on the `R`-module `R[s][1/C(f_τ)]`. -/
theorem isUnit_polyLoc {σ τ : Finset J} (h : σ ⊆ τ) (t : Submonoid.powers (∏ i ∈ σ, f i)) :
    IsUnit (algebraMap R (Module.End R (LocCechObj (fun j => C (f j)) (Polynomial R) τ)) t) := by
  have hB := isUnit_of_subset (fun j => C (f j)) (Polynomial R) h ⟨C (t : R), C_mem_powers f σ t⟩
  rw [Module.End.isUnit_iff] at hB ⊢
  have e : (⇑(algebraMap R (Module.End R (LocCechObj (fun j => C (f j)) (Polynomial R) τ)) t) :
      LocCechObj (fun j => C (f j)) (Polynomial R) τ → _) =
      ⇑(algebraMap (Polynomial R)
        (Module.End (Polynomial R) (LocCechObj (fun j => C (f j)) (Polynomial R) τ))
        (C (t : R))) := by
    funext z
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact smul_eq_C_smul _ _ z
  rw [e]
  exact hB

/-- `R[s] → R[s][1/C(f_σ)]` is the localisation of the `R`-module `R[s]` at the powers of
`f_σ`. -/
instance isLocalizedModule_polyLoc (σ : Finset J) :
    IsLocalizedModule (Submonoid.powers (∏ i ∈ σ, f i))
      ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
        (Polynomial R)).restrictScalars R) := by
  refine IsLocalizedModule.mk (isUnit_polyLoc f (Finset.Subset.refl σ)) ?_ ?_
  · intro y
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) (Polynomial R)) y
    obtain ⟨t, ht⟩ := exists_C_eq f σ s
    refine ⟨(b, t), ?_⟩
    rw [Submonoid.smul_def, ht] at hs
    rw [Submonoid.smul_def, smul_eq_C_smul]
    exact hs
  · intro x₁ x₂ hx
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (∏ i ∈ σ, C (f i)))
      (f := LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) (Polynomial R)) hx
    obtain ⟨t, ht⟩ := exists_C_eq f σ s
    refine ⟨t, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ht] at hs
    rw [Submonoid.smul_def, Submonoid.smul_def, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    exact hs

/-- "Coefficient of `s^a`": `R[s][1/C(f_σ)] → R[1/f_σ]`, `b / 1 ↦ (b.coeff a) / 1`. -/
noncomputable def coeffLoc (a : ℕ) (σ : Finset J) :
    LocCechObj (fun j => C (f j)) (Polynomial R) σ →ₗ[R] LocCechObj f R σ :=
  IsLocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (Polynomial R)).restrictScalars R)
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R).comp (lcoeff R a))
    (isUnit_of_subset f R (Finset.Subset.refl σ))

theorem coeffLoc_mk (a : ℕ) (σ : Finset J) (b : Polynomial R) :
    coeffLoc f a σ
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) (Polynomial R) b) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R (b.coeff a) :=
  IsLocalizedModule.lift_apply (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (Polynomial R)).restrictScalars R)
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R).comp (lcoeff R a))
    (isUnit_of_subset f R (Finset.Subset.refl σ)) b

/-- "Times `s^a`": `R[1/f_σ] → R[s][1/C(f_σ)]`, `r / 1 ↦ (r s^a) / 1`. -/
noncomputable def monomialLoc (a : ℕ) (σ : Finset J) :
    LocCechObj f R σ →ₗ[R] LocCechObj (fun j => C (f j)) (Polynomial R) σ :=
  LocalizedModule.lift (Submonoid.powers (∏ i ∈ σ, f i))
    (((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (Polynomial R)).restrictScalars R).comp (monomial a))
    (isUnit_polyLoc f (Finset.Subset.refl σ))

theorem monomialLoc_mk (a : ℕ) (σ : Finset J) (r : R) :
    monomialLoc f a σ (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R r) =
      LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) (Polynomial R)
        (monomial a r) :=
  LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers (∏ i ∈ σ, f i))
    (((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (Polynomial R)).restrictScalars R).comp (monomial a))
    (isUnit_polyLoc f (Finset.Subset.refl σ))) r

theorem coeffLoc_monomialLoc (a : ℕ) (σ : Finset J) (z : LocCechObj f R σ) :
    coeffLoc f a σ (monomialLoc f a σ z) = z := by
  have h : (coeffLoc f a σ).comp (monomialLoc f a σ) = LinearMap.id :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R)
      (isUnit_of_subset f R (Finset.Subset.refl σ)) (LinearMap.ext fun r => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, monomialLoc_mk, coeffLoc_mk,
          coeff_monomial_same, LinearMap.id_comp])
  exact LinearMap.congr_fun h z

theorem coeffLoc_res (a : ℕ) {σ τ : Finset J} (h : σ ⊆ τ)
    (z : LocCechObj (fun j => C (f j)) (Polynomial R) σ) :
    coeffLoc f a τ (locCechRes (fun j => C (f j)) (Polynomial R) σ τ z) =
      locCechRes f R σ τ (coeffLoc f a σ z) := by
  have e : (coeffLoc f a τ).comp
      ((locCechRes (fun j => C (f j)) (Polynomial R) σ τ).restrictScalars R) =
      (locCechRes f R σ τ).comp (coeffLoc f a σ) :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
        (Polynomial R)).restrictScalars R)
      (isUnit_of_subset f R h) (LinearMap.ext fun b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
          locCechRes_mk _ _ h, coeffLoc_mk, coeffLoc_mk, locCechRes_mk _ _ h])
  exact LinearMap.congr_fun e z

theorem monomialLoc_res (a : ℕ) {σ τ : Finset J} (h : σ ⊆ τ) (z : LocCechObj f R σ) :
    monomialLoc f a τ (locCechRes f R σ τ z) =
      locCechRes (fun j => C (f j)) (Polynomial R) σ τ (monomialLoc f a σ z) := by
  have e : (monomialLoc f a τ).comp (locCechRes f R σ τ) =
      ((locCechRes (fun j => C (f j)) (Polynomial R) σ τ).restrictScalars R).comp
        (monomialLoc f a σ) :=
    IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ σ, f i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, f i)) R)
      (isUnit_polyLoc f h) (LinearMap.ext fun r => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          locCechRes_mk _ _ h, monomialLoc_mk, monomialLoc_mk, locCechRes_mk _ _ h])
  exact LinearMap.congr_fun e z

theorem coeffLoc_d (a : ℕ) (c : LocCechCochain (fun j => C (f j)) (Polynomial R))
    (τ : Finset J) :
    coeffLoc f a τ (locCechD (fun j => C (f j)) (Polynomial R) c τ) =
      locCechD f R (fun σ => coeffLoc f a σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, coeffLoc_res f a (Finset.erase_subset i τ)]

theorem monomialLoc_d (a : ℕ) (c : LocCechCochain f R) (τ : Finset J) :
    monomialLoc f a τ (locCechD f R c τ) =
      locCechD (fun j => C (f j)) (Polynomial R) (fun σ => monomialLoc f a σ (c σ)) τ := by
  rw [locCechD_apply, locCechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, monomialLoc_res f a (Finset.erase_subset i τ)]

/-- Every element of `R[s][1/C(f_σ)]` is the sum of its "monomials". -/
theorem exists_sum_monomialLoc_coeffLoc (σ : Finset J)
    (z : LocCechObj (fun j => C (f j)) (Polynomial R) σ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      ∑ a ∈ Finset.range M, monomialLoc f a σ (coeffLoc f a σ z) = z := by
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ σ, f i))
    ((LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i)))
      (Polynomial R)).restrictScalars R) z
  rw [LinearMap.restrictScalars_apply, Submonoid.smul_def] at hs
  refine ⟨b.natDegree + 1, fun M hM => ?_⟩
  have hinj := ((Module.End.isUnit_iff _).mp (isUnit_polyLoc f (Finset.Subset.refl σ) s)).1
  apply hinj
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, Finset.smul_sum, hs]
  have h1 : ∀ a ∈ Finset.range M,
      (s : R) • monomialLoc f a σ (coeffLoc f a σ z) =
        LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ σ, C (f i))) (Polynomial R)
          (monomial a (b.coeff a)) := by
    intro a _
    rw [← map_smul, ← map_smul, hs, coeffLoc_mk, monomialLoc_mk]
  rw [Finset.sum_congr rfl h1, ← map_sum]
  exact congrArg _ (as_sum_range' b M (by omega)).symm

end Maps

section Degrees

variable {R : Type u} [CommRing R] {τ' : Type v} [SetLike τ' R] [AddSubgroupClass τ' R]
  (𝒜 : ℕ → τ') {J : Type} [LinearOrder J] (f : J → R) (deg : J → ℕ)

omit [LinearOrder J] in
theorem sum_deg_nonneg (k : ℕ) (σ : Finset J) : (0 : ℤ) ≤ (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ) :=
  mul_nonneg (Int.natCast_nonneg k) (Finset.sum_nonneg fun i _ => Int.natCast_nonneg (deg i))

/-- `coeffLoc a` maps the degree-0 piece of `R[s][1/C(f_σ)]` into the degree-`a` piece of
`R[1/f_σ]`. -/
theorem coeffLoc_mem (a : ℕ) (σ : Finset J)
    (z : LocCechObj (fun j => C (f j)) (Polynomial R) σ)
    (hz : z ∈ locCechPiece (fun j => C (f j)) (Polynomial R)
      (fun n : ℤ => AddSubgroup.closure (reesPiece 𝒜 n)) (fun j => (deg j : ℤ)) 0 σ) :
    coeffLoc f a σ z ∈ locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (a : ℤ) σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => coeffLoc f a σ z ∈
      locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (a : ℤ) σ) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, b, hb, hz⟩
    refine AddSubgroup.subset_closure ⟨k, b.coeff a, ?_, ?_⟩
    · have hle : AddSubgroup.closure (reesPiece 𝒜 (0 + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ))) ≤
          (natPieceInt 𝒜 ((a : ℤ) + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ))).comap
            (lcoeff R a).toAddMonoidHom := by
        refine (AddSubgroup.closure_le _).mpr fun q hq => ?_
        have h0 := sum_deg_nonneg deg k σ
        have h1 := (hq a).1 (by omega)
        have e : (a : ℤ) + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ) =
            0 + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ) + a := by ring
        change q.coeff a ∈ natPieceInt 𝒜 ((a : ℤ) + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ))
        rw [natPieceInt, ite_eq_left (by omega), e]
        exact h1
      exact hle hb
    · rw [← map_smul, ← coeffLoc_mk, smul_eq_C_smul, C_pow, ← prod_C, hz]
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]; exact neg_mem hx

/-- `monomialLoc n` maps the degree-`n` piece of `R[1/f_σ]` into the degree-0 piece of
`R[s][1/C(f_σ)]`. -/
theorem monomialLoc_mem (n : ℕ) (σ : Finset J) (z : LocCechObj f R σ)
    (hz : z ∈ locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (n : ℤ) σ) :
    monomialLoc f n σ z ∈ locCechPiece (fun j => C (f j)) (Polynomial R)
      (fun n : ℤ => AddSubgroup.closure (reesPiece 𝒜 n)) (fun j => (deg j : ℤ)) 0 σ := by
  refine AddSubgroup.closure_induction
    (p := fun z _ => monomialLoc f n σ z ∈ locCechPiece (fun j => C (f j)) (Polynomial R)
      (fun n : ℤ => AddSubgroup.closure (reesPiece 𝒜 n)) (fun j => (deg j : ℤ)) 0 σ)
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨k, m, hm, hz⟩
    have h0 := sum_deg_nonneg deg k σ
    have hm' : m ∈ natPieceInt 𝒜 ((n : ℤ) + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ)) := hm
    have hmem : monomial n m ∈ reesPiece 𝒜 (0 + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ)) := by
      intro a'
      refine ⟨fun _ => ?_, fun hlt => by omega⟩
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · subst h
        have e : 0 + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ) + (n : ℤ) =
            (n : ℤ) + (k : ℤ) * ∑ i ∈ σ, (deg i : ℤ) := by ring
        rw [natPieceInt, ite_eq_left (by omega)] at hm'
        rw [e]
        exact hm'
      · exact zero_mem _
    have e2 : (∏ i ∈ σ, C (f i)) ^ k = C ((∏ i ∈ σ, f i) ^ k) := by rw [prod_C, C_pow]
    refine AddSubgroup.subset_closure ⟨k, monomial n m, AddSubgroup.subset_closure hmem, ?_⟩
    change (∏ i ∈ σ, C (f i)) ^ k • monomialLoc f n σ z = _
    rw [e2, ← smul_eq_C_smul, ← map_smul, hz, monomialLoc_mk]
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact add_mem hx hy
  · intro x _ hx
    rw [map_neg]; exact neg_mem hx

end Degrees

/-- (S-Start) for a finite family. -/
theorem reesStartCechDegreeZeroFinite : Spec.ReesStartCechDegreeZeroFinite.{u, v} := by
  intro R _ τ' _ _ 𝒜 _ J _ _ f deg _ p
  constructor
  · intro hB n c hc hsupp hd
    obtain ⟨b', hb1, hb2, hb3⟩ := hB (fun σ => monomialLoc f n σ (c σ))
      (fun σ => monomialLoc_mem 𝒜 f deg n σ _ (hc σ))
      (fun σ h => by rw [hsupp σ h, map_zero])
      (by funext υ; rw [← monomialLoc_d, hd, Pi.zero_apply, map_zero, Pi.zero_apply])
    refine ⟨fun σ => coeffLoc f n σ (b' σ), fun σ => coeffLoc_mem 𝒜 f deg n σ _ (hb1 σ),
      fun σ h => by change coeffLoc f n σ (b' σ) = 0; rw [hb2 σ h, map_zero], ?_⟩
    funext υ
    rw [← coeffLoc_d, hb3]
    exact coeffLoc_monomialLoc f n υ (c υ)
  · intro hR c hc hsupp hd
    have hex : ∀ a : ℕ, ∃ b : LocCechCochain f R,
        (∀ σ, b σ ∈ locCechPiece f R (natPieceInt 𝒜) (fun j => (deg j : ℤ)) (a : ℤ) σ) ∧
        (∀ σ, σ.card + 1 ≠ p → b σ = 0) ∧
        locCechD f R b = fun σ => coeffLoc f a σ (c σ) := fun a =>
      hR a (fun σ => coeffLoc f a σ (c σ)) (fun σ => coeffLoc_mem 𝒜 f deg a σ _ (hc σ))
        (fun σ h => by rw [hsupp σ h, map_zero])
        (by funext υ; rw [← coeffLoc_d, hd, Pi.zero_apply, map_zero, Pi.zero_apply])
    choose b hb1 hb2 hb3 using hex
    choose N hN using fun σ => exists_sum_monomialLoc_coeffLoc f σ (c σ)
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    refine ⟨fun σ => ∑ a ∈ Finset.range M, monomialLoc f a σ (b a σ),
      fun σ => sum_mem fun a _ => monomialLoc_mem 𝒜 f deg a σ _ (hb1 a σ),
      fun σ h => Finset.sum_eq_zero fun a _ => by rw [hb2 a σ h, map_zero], ?_⟩
    have e : (fun σ => ∑ a ∈ Finset.range M, monomialLoc f a σ (b a σ)) =
        ∑ a ∈ Finset.range M, (fun σ => monomialLoc f a σ (b a σ) :
          LocCechCochain (fun j => C (f j)) (Polynomial R)) := by
      funext σ
      rw [Finset.sum_apply]
    funext υ
    rw [e, map_sum, Finset.sum_apply]
    have h2 : ∀ a ∈ Finset.range M,
        locCechD (fun j => C (f j)) (Polynomial R) (fun σ => monomialLoc f a σ (b a σ)) υ =
          monomialLoc f a υ (coeffLoc f a υ (c υ)) := by
      intro a _
      rw [← monomialLoc_d, hb3 a]
    rw [Finset.sum_congr rfl h2]
    exact hN υ M (hM ⟨υ, rfl⟩)

end QHKernels.RationalO

end
