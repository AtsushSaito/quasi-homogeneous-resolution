module

/-
TopForms/StepFine/TorsionRank.lean — for a smooth `ZMod r`-graded algebra `A` over a field with
`⋀^{d+1} Ω_{A/k} = 0`: `⋀^{d+2} Ω_{A′/k} = 0` and `⋀^{d+2} Ω_{A″/k} = 0`
(`A′ = weightedReesAdjoin 𝒜 1`, `A″ = weightedReesAdjoin 𝒜 r`).

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

Method.  `Ω_{A′/k}` has a linear form `s` with `s(dτ) = 1`; the projection `π` along `dτ` has
`⋀^{d+1} π = 0` and `⋀^{d+2} π = 0` (`rees_rank_zero`), so every `η ∈ ⋀^{d+2}` is
`dτ ∧ dτ ∧ (…) = 0` (`eq_wedgeL_contr` twice).  For `A″`: the map `Ψ` of Lemma 5.4
(`reesRootTopForm`, applied with `d + 1`) is injective.
-/
public import QHKernels.TopForms.StepRoot.StepRootFinal

@[expose] public section

namespace QHKernels.RationalOmega5

open LaurentPolynomial KaehlerDifferential
open QHKernels.Spec QHKernels.RouteC QHKernels.RationalOmega4

universe u

section General

variable {S : Type*} [CommRing S] {E : Type*} [AddCommGroup E] [Module S E]

theorem subsingleton_extPow_of_ιMulti {n : ℕ}
    (h : ∀ v : Fin n → E, exteriorPower.ιMulti S n v = 0) : Subsingleton (⋀[S]^n E) := by
  have h0 : (LinearMap.id : ⋀[S]^n E →ₗ[S] ⋀[S]^n E) = 0 :=
    extPow_eq_zero_of_span _ Submodule.span_univ fun v _ => h v
  refine ⟨fun a b => ?_⟩
  have ha := LinearMap.congr_fun h0 a
  have hb := LinearMap.congr_fun h0 b
  exact ha.trans hb.symm

/-- `⋀^n E = 0` implies `⋀^{n+1} E = 0`. -/
theorem subsingleton_extPow_succ (n : ℕ) [Subsingleton (⋀[S]^n E)] :
    Subsingleton (⋀[S]^(n + 1) E) := by
  refine subsingleton_extPow_of_ιMulti fun v => ?_
  let w : Fin n → E := fun i => v i.succ
  have e : v = Fin.cons (v 0) w := (Fin.cons_self_tail v).symm
  have e' : wedgeL (v 0) n (exteriorPower.ιMulti S n w) =
      exteriorPower.ιMulti S (n + 1) (Fin.cons (v 0) w) := wedgeL_ιMulti _ _ _
  rw [e, ← e', Subsingleton.elim (exteriorPower.ιMulti S n w) 0, map_zero]

theorem wedgeL_wedgeL (u : E) (n : ℕ) (ζ : ⋀[S]^n E) :
    wedgeL u (n + 1) (wedgeL u n ζ) = 0 := by
  have h : (wedgeL u (n + 1) : ⋀[S]^(n + 1) E →ₗ[S] ⋀[S]^(n + 2) E) ∘ₗ
      (wedgeL u n : ⋀[S]^n E →ₗ[S] ⋀[S]^(n + 1) E) = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change wedgeL u (n + 1) (wedgeL u n (exteriorPower.ιMulti S n v)) = 0
    rw [wedgeL_ιMulti, wedgeL_ιMulti]
    exact (exteriorPower.ιMulti S (n + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
      (by simp)
  exact LinearMap.congr_fun h ζ

/-- If the projection `π` along `u` (`s u = 1`) has `⋀^{n+1} π = 0` and `⋀^{n+2} π = 0`, then
`⋀^{n+2} E = 0`. -/
theorem subsingleton_extPow_of_projU (s : E →ₗ[S] S) (u : E) (hu : s u = 1) (n : ℕ)
    (h1 : exteriorPower.map (n + 1) (projU s u) = 0)
    (h2 : exteriorPower.map (n + 2) (projU s u) = 0) : Subsingleton (⋀[S]^(n + 2) E) := by
  have key : ∀ η : ⋀[S]^(n + 2) E, η = 0 := fun η => by
    have e2 := eq_wedgeL_contr s u hu (n + 1) η (by rw [h2]; rfl)
    have e1 := eq_wedgeL_contr s u hu n (contr s (n + 1) η) (by rw [h1]; rfl)
    rw [e2, e1, wedgeL_wedgeL]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end General

section Rees

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {r : ℕ} [NeZero r] (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜]

/-- `⋀^{d+2} Ω_{A′/k} = 0` when `A` is smooth with `⋀^{d+1} Ω_{A/k} = 0`. -/
theorem subsingleton_top_rees_one (hA : Algebra.Smooth k A) (d : ℕ)
    (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) :
    Subsingleton (⋀[weightedReesAdjoin 𝒜 1]^(d + 2) Ω[weightedReesAdjoin 𝒜 1⁄k]) := by
  have hτ1 : ((reesTau 𝒜 : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  obtain ⟨ddB, hB1, -⟩ := exists_homDer 𝒜 1 (reesTau 𝒜) rfl
    (reesFormallySmoothOverTau k A r 𝒜 hA _ hτ1)
  have hB : Algebra.Smooth k (weightedReesAdjoin 𝒜 1) := extendedWeightedReesSmooth k A r 𝒜 hA
  have hfs : Algebra.FormallySmooth k (weightedReesAdjoin 𝒜 1) := hB.1
  have hsB : ddB.liftKaehlerDifferential (D k _ (reesTau 𝒜)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, hB1]
  have hd2 : Subsingleton (⋀[A]^(d + 2) Ω[A⁄k]) := subsingleton_extPow_succ (d + 1)
  have hrk1 := rees_rank_zero 𝒜 ddB.liftKaehlerDifferential hsB (d + 1)
  have hrk2 := rees_rank_zero 𝒜 ddB.liftKaehlerDifferential hsB (d + 2)
  exact subsingleton_extPow_of_projU _ _ hsB d hrk1 hrk2

/-- `⋀^{d+2} Ω_{A″/k} = 0` when `A` is smooth with `⋀^{d+1} Ω_{A/k} = 0`. -/
theorem subsingleton_top_rees_r (hA : Algebra.Smooth k A) (d : ℕ)
    (hd : Subsingleton (⋀[A]^(d + 1) Ω[A⁄k])) :
    Subsingleton (⋀[weightedReesAdjoin 𝒜 r]^(d + 2) Ω[weightedReesAdjoin 𝒜 r⁄k]) := by
  have hτ1 : ((reesTau 𝒜 : weightedReesAdjoin 𝒜 1) : A[T;T⁻¹]) = T (-1) := by
    change (T (-((1 : ℕ) : ℤ)) : A[T;T⁻¹]) = T (-1)
    rw [Nat.cast_one]
  have hd2 : Subsingleton (⋀[A]^(d + 2) Ω[A⁄k]) := subsingleton_extPow_succ (d + 1)
  have h1 := subsingleton_top_rees_one 𝒜 hA d hd
  obtain ⟨Ψ, -, -, hinj, -, -⟩ := reesRootTopForm.{u} k A r 𝒜 hA (reesInc 𝒜) (reesTauR 𝒜)
    (reesTau 𝒜) (fun _ => rfl) rfl hτ1 (d + 1) hd2
  exact hinj.subsingleton

end Rees

end QHKernels.RationalOmega5

end
