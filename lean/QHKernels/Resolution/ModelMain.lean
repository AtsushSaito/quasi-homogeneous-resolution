module

/-
Resolution/ModelMain.lean — proofs for package S of lean/PLAN-rationality.md, part 4: the loop on
stages with named output.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

* `routeCStageGoodEq`: `G = U_χ` (`semistableSubsetGood` and `coneGoodSubsetSemistable`).
* `routeCReachValid`: induction over `RouteCReach` with `routeCStepValid`.
* `routeCReachFinal`: well-founded induction on `(r_max, |𝒩|)` (lexicographic), as in
  `routeCLoop_aux` (Resolution/M5Main.lean), with `routeCStepExists` and `routeCStepValid`.
* `routeCFinalModel` is `routeCEnd`; `routeCFinalIsoOffVertex` adds the glueing of
  `statementMSchemeIsoOffVertex` (`isIso_morphismRestrict_iSup`, `puncturedSpec_eq_iSup`).
* `routeCNamedLoop`: `routeCStageStart`, `routeCReachFinal`, `routeCStageGoodEq`.
-/
public import QHKernels.Spec.RouteCModel
public import QHKernels.Resolution.ModelStart
public import QHKernels.Resolution.ModelStep
public import QHKernels.Resolution.M5Main

@[expose] public section

namespace QHKernels.RouteC

open AlgebraicGeometry CategoryTheory QHKernels.Spec

universe u

/-- Target for `Spec.RouteCStageGoodEq`. -/
theorem routeCStageGoodEq : Spec.RouteCStageGoodEq.{u} := by
  intro k _ R _ _ Ρ s hs
  have hinv := hs.1
  ext P
  constructor
  · intro hP
    obtain ⟨j, hj, f, hf, hfP⟩ := coneGoodSubsetSemistable s.A s.ι _ s.𝒜 s.G s.Λ s.χ
      hinv.cert_pos hs.2 P hP
    exact ⟨(hinv.good_prime P hP).1, (hinv.good_prime P hP).2,
      fun hle => hfP (hle (Ideal.subset_span ⟨j, hj, hf⟩))⟩
  · rintro ⟨hP, hPh, hnot⟩
    rw [rayIrrelevant, Ideal.span_le, Set.not_subset] at hnot
    obtain ⟨f, ⟨j, hj, hf⟩, hfP⟩ := hnot
    exact semistableSubsetGood k s.A s.ι s.𝒜 s.J s.x s.d hinv.gen_mem hinv.gen_top s.G s.Λ s.χ
      hinv.cert_pos hinv.cert P hP hPh j f hj hf hfP

/-- Target for `Spec.RouteCReachValid`. -/
theorem routeCReachValid : Spec.RouteCReachValid.{u} := by
  intro k _ R _ _ Ρ s t hs h
  induction h with
  | refl => exact hs
  | step _ D ih => exact (routeCStepValid k R Ρ _ ih D).1

section Loop

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- Reachability is transitive. -/
theorem routeCReach_trans {s t v : RouteCStage k R} (h : RouteCReach s t)
    (h' : RouteCReach t v) : RouteCReach s v := by
  induction h' with
  | refl => exact h
  | step _ D ih => exact RouteCReach.step ih D

/-- The loop on stages, as an induction on the measure of a step datum. -/
theorem routeCReachFinal_aux (Ρ : Set R) (p : ℕ × ℕ) :
    ∀ (s : RouteCStage k R), s.Valid Ρ → ∀ D : RouteCStep s,
      (D.n, (stepExtremal s.𝒜 s.G D.n).ncard) = p →
      ∃ t : RouteCStage k R, RouteCReach s t ∧ t.Valid Ρ ∧ t.Free := by
  have wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  induction p using wf.induction with
  | _ p ih =>
    intro s hs D hp
    obtain ⟨hvalid, -, hlex⟩ := routeCStepValid k R Ρ s hs D
    have hreach : RouteCReach s D.next := RouteCReach.step RouteCReach.refl D
    by_cases hfree : D.next.Free
    · exact ⟨D.next, hreach, hvalid, hfree⟩
    · obtain ⟨D'⟩ := routeCStepExists k R Ρ D.next hvalid hfree
      have hlt := hlex D'.n ⟨D'.P₀, D'.P₀_mem, D'.index_P₀⟩
      rw [hp] at hlt
      obtain ⟨t, ht, htv, htf⟩ := ih _ hlt D.next hvalid D' rfl
      exact ⟨t, routeCReach_trans hreach ht, htv, htf⟩

end Loop

/-- Target for `Spec.RouteCReachFinal`. -/
theorem routeCReachFinal : Spec.RouteCReachFinal.{u} := by
  intro k _ R _ _ Ρ s hs
  by_cases hfree : s.Free
  · exact ⟨s, RouteCReach.refl, hs, hfree⟩
  · obtain ⟨D⟩ := routeCStepExists k R Ρ s hs hfree
    exact routeCReachFinal_aux Ρ _ s hs D rfl

/-- Target for `Spec.RouteCFinalModel`. -/
theorem routeCFinalModel : Spec.RouteCFinalModel.{u} := by
  intro k _ R _ _ _ Ρ t ht hfree hne h0
  exact routeCEnd k R Ρ t.A t.ι t.𝒜 t.J t.x t.d t.G t.Λ t.χ t.θ ht.1 hfree hne h0

/-- Target for `Spec.RouteCFinalIsoOffVertex`. -/
theorem routeCFinalIsoOffVertex : Spec.RouteCFinalIsoOffVertex.{u} := by
  intro k _ R _ _ _ 𝒜 _ t ht hfree ⟨d₀, hd₀, f₀, hf₀, hf₀0⟩
  obtain ⟨X', π, hsm, hpr, hbir, hiso⟩ :=
    routeCFinalModel k R {ρ : R | ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} t ht hfree
      ⟨f₀, hf₀0, d₀, hd₀, hf₀⟩ (fun ρ hρ => hρ.1)
  refine ⟨X', π, hsm, hpr, hbir, ?_⟩
  have hglue := isIso_morphismRestrict_iSup π
    (fun ρ : {ρ : R // ρ ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ ρ ∈ 𝒜 n} =>
      (PrimeSpectrum.basicOpen (ρ : R) : (Spec (CommRingCat.of R)).Opens))
    (fun ρ => hiso ρ.1 ρ.2)
  exact (puncturedSpec_eq_iSup 𝒜) ▸ hglue

/-- Target for `Spec.RouteCNamedLoop`. -/
theorem routeCNamedLoop : Spec.RouteCNamedLoop.{u} := by
  intro k _ R _ _ _ 𝒜 _ hQ
  obtain ⟨s, hstart, hs⟩ := routeCStageStart k R 𝒜 hQ
  obtain ⟨t, hreach, ht, hfree⟩ := routeCReachFinal k R _ s hs
  exact ⟨s, t, hstart, hreach, ht, hfree, routeCStageGoodEq k R _ t ht⟩

end QHKernels.RouteC

end
