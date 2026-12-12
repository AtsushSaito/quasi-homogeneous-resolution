module

/-
TopForms/StepRoot/StepRootPsi.lean — the map "replace `dt` by `dx`" on top differentials, abstractly
(Lemma 5.4 of docs/notes-ja/rationality-route-c-2026-12-10.md, definition of `Ψ`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Setting: `k`-algebras `C → B`, `t ∈ C`, `x ∈ B` with `t = x^r` in `B`, and a `C`-linear form
`sC` on `Ω_{C/k}` with `sC (dt) = 1` (a `k`-derivation `∂` of `C` with `∂ t = 1`).
* `exists_form_of_formallySmooth`: such a form exists when `C` is formally smooth over `k[t]`.
* `pull`: the pull-back `⋀^n Ω_{C/k} → ⋀^n Ω_{B/k}`.
* `psi0 η = dx ∧ pull (contr η)`; `rootPsi = x^{r-1} • psi0`.
* `psi0_lastCases`: `psi0 (db_1 ∧ … ∧ db_d ∧ dt) = db_1 ∧ … ∧ db_d ∧ dx`.
ORIENTATION: `psi0` is defined with `dx` in the first place; the sign `(-1)^d` of moving it to the
last place cancels against the sign of the contraction at the last place.
-/
public import QHKernels.TopForms.StepRoot.StepRootContract
public import QHKernels.TopForms.ProjStart.StartKaehler
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

namespace QHKernels.RationalOmega4

open KaehlerDifferential

noncomputable section

/-! ### A derivation with `∂ τ = 1` from formal smoothness over `k[τ]` -/

section Smooth

variable {k : Type*} [CommRing k] {C : Type*} [CommRing C] [Algebra k C]

theorem exists_form_of_formallySmooth (τ : C)
    (h : (Polynomial.aeval τ : Polynomial k →ₐ[k] C).toRingHom.FormallySmooth) :
    ∃ s : Ω[C⁄k] →ₗ[C] C, s (D k C τ) = 1 := by
  let φ : Polynomial k →ₐ[k] TrivSqZeroExt C C := Polynomial.aeval (TrivSqZeroExt.inl τ + TrivSqZeroExt.inr 1)
  let algC : Algebra (Polynomial k) C := (Polynomial.aeval τ : Polynomial k →ₐ[k] C).toRingHom.toAlgebra
  let algE : Algebra (Polynomial k) (TrivSqZeroExt C C) := φ.toRingHom.toAlgebra
  have : Algebra.FormallySmooth (Polynomial k) C := h
  let g : TrivSqZeroExt C C →ₐ[Polynomial k] C :=
    { toRingHom := (TrivSqZeroExt.fstHom k C C).toRingHom
      commutes' := fun P => by
        change TrivSqZeroExt.fstHom k C C (Polynomial.aeval _ P) = Polynomial.aeval τ P
        rw [← Polynomial.aeval_algHom_apply]
        simp }
  have hgfst : ∀ z : TrivSqZeroExt C C, g z = z.fst := fun _ => rfl
  have hg : Function.Surjective g := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt C C →+* C)) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, Ideal.mul_le]
    intro a ha b hb
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    ext
    · simp [ha']
    · simp [ha', hb']
  let f : C →ₐ[Polynomial k] TrivSqZeroExt C C :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial k) C) g hg hg'
  have hf : ∀ c, (f c).fst = c := fun c =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial k) C) g hg hg' c
  have hfk : ∀ c : k, f (algebraMap k C c) = algebraMap k (TrivSqZeroExt C C) c := by
    intro c
    have e1 : algebraMap k C c = algebraMap (Polynomial k) C (Polynomial.C c) := by
      change _ = Polynomial.aeval τ (Polynomial.C c)
      rw [Polynomial.aeval_C]
    have e2 : algebraMap k (TrivSqZeroExt C C) c = algebraMap (Polynomial k) (TrivSqZeroExt C C) (Polynomial.C c) := by
      change _ = φ (Polynomial.C c)
      rw [Polynomial.aeval_C]
    rw [e1, e2, f.commutes]
  let ℓ : C →ₗ[k] C :=
    { toFun := fun c => (f c).snd
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c a => by
        rw [Algebra.smul_def, map_mul, hfk, TrivSqZeroExt.snd_mul]
        rw [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
        simp [Algebra.smul_def] }
  let dd : Derivation k C C := Derivation.mk' ℓ (fun a b => by
    change (f (a * b)).snd = a • (f b).snd + b • (f a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf]
    simp [mul_comm])
  refine ⟨dd.liftKaehlerDifferential, ?_⟩
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change (f τ).snd = 1
  have e1 : τ = algebraMap (Polynomial k) C Polynomial.X := by
    change _ = Polynomial.aeval τ Polynomial.X
    rw [Polynomial.aeval_X]
  rw [e1, f.commutes]
  change (φ Polynomial.X).snd = 1
  rw [Polynomial.aeval_X]
  simp

end Smooth

/-! ### The map `Ψ` -/

section Psi

variable (k : Type*) [CommRing k] {C B : Type*} [CommRing C] [CommRing B] [Algebra k C]
  [Algebra k B] [Algebra C B] [IsScalarTower k C B]

/-- The pull-back of forms `⋀^n Ω_{C/k} → ⋀^n Ω_{B/k}`. -/
def pull (n : ℕ) : ⋀[C]^n Ω[C⁄k] →ₗ[C] ⋀[B]^n Ω[B⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    (QHKernels.RationalOmega3.altComp (exteriorPower.ιMulti B n) (KaehlerDifferential.map k k C B))

theorem pull_ιMulti (n : ℕ) (v : Fin n → Ω[C⁄k]) :
    pull k (B := B) n (exteriorPower.ιMulti C n v) =
      exteriorPower.ιMulti B n (fun j => KaehlerDifferential.map k k C B (v j)) := by
  rw [pull, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem pull_ιMulti_D (n : ℕ) (b : Fin n → C) :
    pull k (B := B) n (exteriorPower.ιMulti C n (fun j => D k C (b j))) =
      exteriorPower.ιMulti B n (fun j => D k B (algebraMap C B (b j))) := by
  rw [pull_ιMulti]
  simp only [KaehlerDifferential.map_D]

/-- `η ↦ dx ∧ pull (contr η)`. -/
def psi0 (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (d : ℕ) :
    ⋀[C]^(d + 1) Ω[C⁄k] →ₗ[C] ⋀[B]^(d + 1) Ω[B⁄k] :=
  ((wedgeL (D k B x) d).restrictScalars C) ∘ₗ (pull k d) ∘ₗ (contr sC d)

theorem psi0_apply (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (d : ℕ) (η : ⋀[C]^(d + 1) Ω[C⁄k]) :
    psi0 k sC x d η = wedgeL (D k B x) d (pull k d (contr sC d η)) := rfl

theorem psi0_ιMulti_D (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (d : ℕ) (b : Fin (d + 1) → C) :
    psi0 k sC x d (exteriorPower.ιMulti C (d + 1) (fun j => D k C (b j))) =
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • (algebraMap C B (sC (D k C (b i))) •
        exteriorPower.ιMulti B (d + 1)
          (Fin.cons (D k B x) (fun l => D k B (algebraMap C B (b (i.succAbove l)))))) := by
  let wr : ⋀[C]^d Ω[C⁄k] →ₗ[C] ⋀[B]^(d + 1) Ω[B⁄k] :=
    ((wedgeL (D k B x) d).restrictScalars C) ∘ₗ (pull k d)
  have hwr : ∀ ζ, wr ζ = wedgeL (D k B x) d (pull k d ζ) := fun _ => rfl
  change wr (contr sC d _) = _
  rw [contr_ιMulti, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_smul, hwr]
  have e : (i.removeNth fun j => D k C (b j)) = fun l => D k C (b (i.succAbove l)) := by
    funext l
    rw [Fin.removeNth_apply]
  rw [e, pull_ιMulti_D, wedgeL_ιMulti, algebraMap_smul]

theorem psi0_lastCases (sC : Ω[C⁄k] →ₗ[C] C) (t : C) (x : B) (r : ℕ)
    (hs : sC (D k C t) = 1) (hx : algebraMap C B t = x ^ r) (d : ℕ) (b : Fin d → C) :
    psi0 k sC x d (exteriorPower.ιMulti C (d + 1) (fun j => D k C (Fin.lastCases t b j))) =
      exteriorPower.ιMulti B (d + 1)
        (fun j => D k B (Fin.lastCases x (fun i => algebraMap C B (b i)) j)) := by
  let wr : ⋀[C]^d Ω[C⁄k] →ₗ[C] ⋀[B]^(d + 1) Ω[B⁄k] :=
    ((wedgeL (D k B x) d).restrictScalars C) ∘ₗ (pull k d)
  have hwr : ∀ ζ, wr ζ = wedgeL (D k B x) d (pull k d ζ) := fun _ => rfl
  change wr (contr sC d _) = _
  rw [contr_ιMulti, Fin.sum_univ_castSucc]
  have hzero : ∀ i : Fin d, wr (exteriorPower.ιMulti C d
      (i.castSucc.removeNth (fun j => D k C (Fin.lastCases t b j)))) = 0 := by
    intro i
    rw [hwr]
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := Fin.last d) (y := i.castSucc)
      (Fin.castSucc_lt_last i).ne'
    rw [pull_ιMulti, wedgeL_ιMulti]
    refine alt_cons_smul_self _ _ _ l ((r : B) * x ^ (r - 1)) ?_
    rw [Fin.removeNth_apply, hl, Fin.lastCases_last, KaehlerDifferential.map_D, hx,
      Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]
  simp only [map_add, map_sum, map_zsmul, map_smul, hzero, smul_zero, Finset.sum_const_zero,
    zero_add, Fin.lastCases_last, hs, one_smul, Fin.val_last, Fin.removeNth_last]
  have e1 : Fin.init (fun j => D k C (Fin.lastCases t b j)) = fun i => D k C (b i) := by
    funext i
    simp [Fin.init]
  have e2 : (fun j => D k B (Fin.lastCases x (fun i => algebraMap C B (b i)) j)) =
      Fin.snoc (fun i => D k B (algebraMap C B (b i))) (D k B x) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  rw [e1, hwr, pull_ιMulti_D, wedgeL_ιMulti, e2, alt_snoc]

/-- `Ψ = x^{r-1} • psi0`, as an additive map. -/
def rootPsi (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (r d : ℕ) :
    ⋀[C]^(d + 1) Ω[C⁄k] →+ ⋀[B]^(d + 1) Ω[B⁄k] where
  toFun η := x ^ (r - 1) • psi0 k sC x d η
  map_zero' := by rw [map_zero, smul_zero]
  map_add' a b := by rw [map_add, smul_add]

theorem rootPsi_apply (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (r d : ℕ) (η : ⋀[C]^(d + 1) Ω[C⁄k]) :
    rootPsi k sC x r d η = x ^ (r - 1) • psi0 k sC x d η := rfl

theorem rootPsi_smul (sC : Ω[C⁄k] →ₗ[C] C) (x : B) (r d : ℕ) (c : C)
    (η : ⋀[C]^(d + 1) Ω[C⁄k]) :
    rootPsi k sC x r d (c • η) = algebraMap C B c • rootPsi k sC x r d η := by
  rw [rootPsi_apply, rootPsi_apply, map_smul, ← algebraMap_smul B c (psi0 k sC x d η), smul_comm]

end Psi

end

end QHKernels.RationalOmega4

end
