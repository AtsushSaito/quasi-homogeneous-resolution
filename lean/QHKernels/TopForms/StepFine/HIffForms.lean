module

/-
TopForms/StepFine/HIffForms.lean — pull-back of top differential forms along an algebra map
(`formPull`, no `Algebra` instance between the two rings is needed in the statements), the
induction principle "every top form is a sum of `a · db_1 ∧ … ∧ db_n ∧ dt`" when `⋀^{n+1}` of the
projection killing `dt` vanishes, and the naturality/uniqueness of maps given by a formula on
such generators (the maps `Ψ` and `ψτ` of Lemma 5.4 and Lemma K-ω of
docs/notes-ja/rationality-route-c-2026-12-10.md).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.
-/
public import QHKernels.TopForms.StepRoot.StepKPsiMap
public import QHKernels.TopForms.StepRoot.StepRootPsi

@[expose] public section

namespace QHKernels.RationalOmega5

open KaehlerDifferential QHKernels.RationalOmega4

noncomputable section

section Pull

variable (k : Type*) [CommRing k] {C C' : Type*} [CommRing C] [CommRing C'] [Algebra k C]
  [Algebra k C'] (f : C →ₐ[k] C')

/-- The pull-back of forms along an algebra map, as an additive map. -/
def formPull (n : ℕ) : ⋀[C]^n Ω[C⁄k] →+ ⋀[C']^n Ω[C'⁄k] :=
  letI : Algebra C C' := f.toRingHom.toAlgebra
  haveI : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  (topPull k (C := C) (B := C') n).toAddMonoidHom

theorem formPull_smul (n : ℕ) (c : C) (η : ⋀[C]^n Ω[C⁄k]) :
    formPull k f n (c • η) = f c • formPull k f n η := by
  let : Algebra C C' := f.toRingHom.toAlgebra
  have : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  change topPull k (C := C) (B := C') n (c • η) = f c • topPull k (C := C) (B := C') n η
  rw [map_smul]
  exact (algebraMap_smul C' c _).symm

theorem formPull_ιMulti (n : ℕ) (b : Fin n → C) :
    formPull k f n (exteriorPower.ιMulti C n (fun j => D k C (b j))) =
      exteriorPower.ιMulti C' n (fun j => D k C' (f (b j))) := by
  let : Algebra C C' := f.toRingHom.toAlgebra
  have : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact topPull_ιMulti_D k n b

theorem formPull_smul_ιMulti (n : ℕ) (a : C) (b : Fin n → C) :
    formPull k f n (a • exteriorPower.ιMulti C n (fun j => D k C (b j))) =
      f a • exteriorPower.ιMulti C' n (fun j => D k C' (f (b j))) := by
  rw [formPull_smul, formPull_ιMulti]

end Pull

section Contr

variable {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E]

/-- The contraction with `s` kills the image of `⋀^{n+1} g` when `s ∘ g = 0`. -/
theorem contr_map_eq_zero (s : E →ₗ[S] S) (g : E →ₗ[S] E) (h : ∀ v, s (g v) = 0) (n : ℕ)
    (η : ⋀[S]^(n + 1) E) : contr s n (exteriorPower.map (n + 1) g η) = 0 := by
  have key : (contr s n).comp (exteriorPower.map (n + 1) g) = 0 := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, contr_ιMulti]
    rw [Finset.sum_eq_zero (fun i _ => by rw [Function.comp_apply, h, zero_smul, smul_zero])]
    rfl
  exact LinearMap.congr_fun key η

end Contr

section Gen

variable (k : Type*) [CommRing k] {C : Type*} [CommRing C] [Algebra k C]

/-- If `⋀^{n+1}` of the projection killing `dt` vanishes, every `(n+1)`-form is a sum of terms
`a · db_1 ∧ … ∧ db_n ∧ dt`. -/
theorem top_last_induction (s : Ω[C⁄k] →ₗ[C] C) (t : C) (hs : s (D k C t) = 1) (n : ℕ)
    (hrk : ∀ η : ⋀[C]^(n + 1) Ω[C⁄k],
      exteriorPower.map (n + 1) (projU s (D k C t)) η = 0)
    {P : ⋀[C]^(n + 1) Ω[C⁄k] → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (a : C) (b : Fin n → C), P (a • exteriorPower.ιMulti C (n + 1)
      (fun j => D k C (Fin.lastCases t b j))))
    (x : ⋀[C]^(n + 1) Ω[C⁄k]) : P x := by
  rw [eq_wedgeL_contr s (D k C t) hs n x (hrk x)]
  refine top_induction k n (P := fun ζ => P (wedgeL (D k C t) n ζ)) ?_ ?_ ?_ (contr s n x)
  · rw [map_zero]; exact h0
  · intro y z hy hz
    rw [map_add]; exact hadd _ _ hy hz
  · intro a b
    have e2 : (fun j => D k C (Fin.lastCases t b j)) =
        Fin.snoc (fun i => D k C (b i)) (D k C t) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp
    have e3 : exteriorPower.ιMulti C (n + 1) (Fin.cons (D k C t) (fun i => D k C (b i))) =
        (-1 : ℤ) ^ n • exteriorPower.ιMulti C (n + 1)
          (fun j => D k C (Fin.lastCases t b j)) := by
      rw [e2, alt_snoc, smul_smul, ← mul_pow]
      simp
    rw [map_smul, wedgeL_ιMulti, e3, smul_comm, ← smul_assoc]
    exact hgen _ b

end Gen

section Nat

variable (k : Type*) [CommRing k] {C B C' B' : Type*} [CommRing C] [CommRing B] [CommRing C']
  [CommRing B'] [Algebra k C] [Algebra k B] [Algebra k C'] [Algebra k B']

theorem apply_lastCases {α β : Type*} (g : α → β) {n : ℕ} (t : α) (b : Fin n → α)
    (j : Fin (n + 1)) :
    g (Fin.lastCases t b j) = Fin.lastCases (g t) (fun i => g (b i)) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

/-- Naturality of `Ψ` (given by its formula on the forms ending in `dt`). -/
theorem rootPsi_natural (inc : C →ₐ[k] B) (inc' : C' →ₐ[k] B') (f2 : C →ₐ[k] C')
    (f1 : B →ₐ[k] B') (hcomm : ∀ c, f1 (inc c) = inc' (f2 c)) (t : C) (x : B) (r n : ℕ)
    (hind : ∀ {P : ⋀[C]^(n + 1) Ω[C⁄k] → Prop}, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ (a : C) (b : Fin n → C), P (a • exteriorPower.ιMulti C (n + 1)
        (fun j => D k C (Fin.lastCases t b j)))) → ∀ x, P x)
    (Ψ : ⋀[C]^(n + 1) Ω[C⁄k] →+ ⋀[B]^(n + 1) Ω[B⁄k])
    (hΨs : ∀ c η, Ψ (c • η) = inc c • Ψ η)
    (hΨf : ∀ b : Fin n → C, Ψ (exteriorPower.ιMulti C (n + 1)
        (fun j => D k C (Fin.lastCases t b j))) =
      x ^ (r - 1) • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (Ψ' : ⋀[C']^(n + 1) Ω[C'⁄k] →+ ⋀[B']^(n + 1) Ω[B'⁄k])
    (hΨs' : ∀ c η, Ψ' (c • η) = inc' c • Ψ' η)
    (hΨf' : ∀ b : Fin n → C', Ψ' (exteriorPower.ιMulti C' (n + 1)
        (fun j => D k C' (Fin.lastCases (f2 t) b j))) =
      f1 x ^ (r - 1) • exteriorPower.ιMulti B' (n + 1)
        (fun j => D k B' (Fin.lastCases (f1 x) (fun i => inc' (b i)) j)))
    (η : ⋀[C]^(n + 1) Ω[C⁄k]) :
    formPull k f1 (n + 1) (Ψ η) = Ψ' (formPull k f2 (n + 1) η) := by
  refine hind (P := fun η => formPull k f1 (n + 1) (Ψ η) = Ψ' (formPull k f2 (n + 1) η))
    ?_ ?_ ?_ η
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro a b
    rw [hΨs, hΨf, formPull_smul, formPull_smul, formPull_ιMulti, formPull_smul_ιMulti, hΨs']
    simp only [apply_lastCases (f1 : B → B'), apply_lastCases (f2 : C → C')]
    rw [hΨf', map_pow, hcomm]
    simp only [hcomm]

/-- Uniqueness of `Ψ`. -/
theorem rootPsi_unique (inc : C →ₐ[k] B) (t : C) (x : B) (r n : ℕ)
    (hind : ∀ {P : ⋀[C]^(n + 1) Ω[C⁄k] → Prop}, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ (a : C) (b : Fin n → C), P (a • exteriorPower.ιMulti C (n + 1)
        (fun j => D k C (Fin.lastCases t b j)))) → ∀ x, P x)
    (Ψ Ψ' : ⋀[C]^(n + 1) Ω[C⁄k] →+ ⋀[B]^(n + 1) Ω[B⁄k])
    (hΨs : ∀ c η, Ψ (c • η) = inc c • Ψ η)
    (hΨf : ∀ b : Fin n → C, Ψ (exteriorPower.ιMulti C (n + 1)
        (fun j => D k C (Fin.lastCases t b j))) =
      x ^ (r - 1) • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (hΨs' : ∀ c η, Ψ' (c • η) = inc c • Ψ' η)
    (hΨf' : ∀ b : Fin n → C, Ψ' (exteriorPower.ιMulti C (n + 1)
        (fun j => D k C (Fin.lastCases t b j))) =
      x ^ (r - 1) • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (η : ⋀[C]^(n + 1) Ω[C⁄k]) : Ψ η = Ψ' η := by
  refine hind (P := fun η => Ψ η = Ψ' η) ?_ ?_ ?_ η
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro a b
    rw [hΨs, hΨf, hΨs', hΨf']

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']

/-- Naturality of `ψτ` (given by its formula). -/
theorem psiTau_natural (inc : A →+* B) (inc' : A' →+* B') (g : A →ₐ[k] A')
    (f1 : B →ₐ[k] B') (hcomm : ∀ c, f1 (inc c) = inc' (g c)) (x : B) (n : ℕ)
    (ψ : ⋀[A]^n Ω[A⁄k] →+ ⋀[B]^(n + 1) Ω[B⁄k])
    (hψ : ∀ (a : A) (b : Fin n → A), ψ (a • exteriorPower.ιMulti A n (fun j => D k A (b j))) =
      inc a • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (ψ' : ⋀[A']^n Ω[A'⁄k] →+ ⋀[B']^(n + 1) Ω[B'⁄k])
    (hψ' : ∀ (a : A') (b : Fin n → A'),
      ψ' (a • exteriorPower.ιMulti A' n (fun j => D k A' (b j))) =
      inc' a • exteriorPower.ιMulti B' (n + 1)
        (fun j => D k B' (Fin.lastCases (f1 x) (fun i => inc' (b i)) j)))
    (η : ⋀[A]^n Ω[A⁄k]) : formPull k f1 (n + 1) (ψ η) = ψ' (formPull k g n η) := by
  refine top_induction k n
    (P := fun η => formPull k f1 (n + 1) (ψ η) = ψ' (formPull k g n η)) ?_ ?_ ?_ η
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro a b
    rw [hψ, formPull_smul_ιMulti, formPull_smul_ιMulti, hψ']
    simp only [apply_lastCases (f1 : B → B'), hcomm]

/-- Uniqueness of `ψτ`. -/
theorem psiTau_unique (inc : A →+* B) (x : B) (n : ℕ)
    (ψ ψ' : ⋀[A]^n Ω[A⁄k] →+ ⋀[B]^(n + 1) Ω[B⁄k])
    (hψ : ∀ (a : A) (b : Fin n → A), ψ (a • exteriorPower.ιMulti A n (fun j => D k A (b j))) =
      inc a • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (hψ' : ∀ (a : A) (b : Fin n → A), ψ' (a • exteriorPower.ιMulti A n (fun j => D k A (b j))) =
      inc a • exteriorPower.ιMulti B (n + 1)
        (fun j => D k B (Fin.lastCases x (fun i => inc (b i)) j)))
    (η : ⋀[A]^n Ω[A⁄k]) : ψ η = ψ' η := by
  refine top_induction k n (P := fun η => ψ η = ψ' η) ?_ ?_ ?_ η
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro a b
    rw [hψ, hψ']

end Nat

end

end QHKernels.RationalOmega5

end
