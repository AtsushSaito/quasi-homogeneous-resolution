module

/-
TopForms/StepFine/KOverAsm.lean — the generic form of the transfer used for `stepKOver`
(KOverMain.lean): exactness of the complex of `M'` on `U` (all positions) gives exactness of the
complex of `M` on `U ∪ σ` over the base `σ`, for a semilinear map `φ : M → M'` over
`g : R → R'` such that `g (x_σ)` is a unit with homogeneous inverse, the kernel of `φ` is
`x_σ`-power torsion and `φ` is onto the pieces up to powers of `x_σ`.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepFine.KOverGen

@[expose] public section

namespace QHKernels.RationalOmega5

open QHKernels.Spec QHKernels.CechRees QHKernels.RationalOmega3 QHKernels.RationalOmega4

universe u u' v v' w w'

/-- See the file header.  The indices of `σ` are below those of `U`; the degrees of `M` are in
`𝔐`, those of `M'` in `𝔐'`, compared by `f : 𝔐 →+ 𝔐'`. -/
theorem locExactOver_of_semilinear {R : Type u} [CommRing R] {R' : Type u'} [CommRing R']
    (g : R →+* R') {J : Type} [LinearOrder J] (X : J → R)
    {M : Type v} [AddCommGroup M] [Module R M] {M' : Type v'} [AddCommGroup M'] [Module R' M']
    (φ : M →+ M') (hφ : ∀ (r : R) (m : M), φ (r • m) = g r • φ m)
    {𝔐 : Type w} [AddCommGroup 𝔐] {𝔐' : Type w'} [AddCommGroup 𝔐'] (f : 𝔐 →+ 𝔐')
    (𝒢 : 𝔐 → AddSubgroup M) (𝒢' : 𝔐' → AddSubgroup M') (Δ : J → 𝔐)
    (𝒜' : 𝔐' → AddSubgroup R') (σ U : Finset J) (hlt : ∀ i ∈ σ, ∀ j ∈ U, i < j)
    (h𝒢 : ∀ n, ∀ m ∈ 𝒢 n, φ m ∈ 𝒢' (f n))
    (hker : ∀ m : M, φ m = 0 → ∃ N : ℕ, (∏ i ∈ σ, X i) ^ N • m = 0)
    (hlift : ∀ n, ∀ m' ∈ 𝒢' (f n), ∃ (N : ℕ) (m : M),
      m ∈ 𝒢 (n + N • ∑ i ∈ σ, Δ i) ∧ φ m = g (∏ i ∈ σ, X i) ^ N • m')
    (hprod : ∀ ρ : Finset J, ρ ⊆ U → ∀ (N : ℕ) (n : 𝔐) (m : M), m ∈ 𝒢 n →
      (∏ i ∈ ρ, X i) ^ N • m ∈ 𝒢 (N • ∑ i ∈ ρ, Δ i + n))
    (hsm' : ∀ (p n : 𝔐') (a : R') (y : M'), a ∈ 𝒜' p → y ∈ 𝒢' n → a • y ∈ 𝒢' (p + n))
    (hu : g (∏ i ∈ σ, X i) ∈ 𝒜' (f (∑ i ∈ σ, Δ i)))
    (v : R') (hv : g (∏ i ∈ σ, X i) * v = 1) (hvm : v ∈ 𝒜' (-f (∑ i ∈ σ, Δ i)))
    (hex : ∀ p, LocExactOn (fun j => g (X j)) M' U
      (locCechPieceG (fun j => g (X j)) M' 𝒢' (fun j => f (Δ j)) (f 0)) p)
    (q : ℕ) :
    LocExactOver X M σ (U ∪ σ) (locCechPieceG X M 𝒢 Δ 0) q := by
  classical
  have hx : ∀ j, g (X j) = (fun j => g (X j)) j := fun _ => rfl
  have hdisj : ∀ ρ : Finset J, ρ ⊆ U → Disjoint ρ σ := fun ρ hρ =>
    Finset.disjoint_left.mpr fun j hj hj' => lt_irrefl j (hlt j hj' j (hρ hj))
  have hprod' : (∏ i ∈ σ, g (X i)) = g (∏ i ∈ σ, X i) := (map_prod g X σ).symm
  have hsum' : (∑ i ∈ σ, f (Δ i)) = f (∑ i ∈ σ, Δ i) := (map_sum f Δ σ).symm
  have h2 : LocExactOver (fun j => g (X j)) M' σ (U ∪ σ)
      (locCechPieceG (fun j => g (X j)) M' 𝒢' (fun j => f (Δ j)) (f 0)) q := by
    refine locExactOver_of_unit hlt (fun ρ hρ z hz => ?_) (fun ρ hρ => ?_) (fun ρ hρ w hw => ?_)
      hex q
    · refine res_union_mem_piece (hdisj ρ hρ) (fun n m hm => ?_) hz
      rw [hprod', hsum']
      exact hsm' _ _ _ _ hu hm
    · exact res_union_injective_of_unit (hdisj ρ hρ) (v := v) (by rw [hprod']; exact hv)
    · refine exists_res_union_eq_of_unit (hdisj ρ hρ) (v := v) (by rw [hprod']; exact hv)
        (fun n m hm => ?_) hw
      rw [hsum']
      exact hsm' _ _ _ _ hvm hm
  refine locExactOver_of_semiLoc g hx φ hφ (fun τ z hz => ?_) (fun τ hτ _ => ?_)
    (fun τ hτ hτV z' hz' => ?_) h2
  · exact semiLoc_mem_pieceG_map g hx φ hφ f h𝒢 hz
  · exact semiLoc_injective_of_ker g hx φ hφ hτ hker
  · refine exists_semiLoc_eq_of_lift g hx φ hφ f hτ (hprod (τ \ σ) fun j hj => ?_) hlift hz'
    have h5 := Finset.mem_sdiff.mp hj
    exact (Finset.mem_union.mp (hτV h5.1)).resolve_right h5.2

end QHKernels.RationalOmega5

end
