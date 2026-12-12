module

/-
Foundations/SchemeCoh/Flasque.lean — work package A1 of lean/PLAN-rationality.md: injective abelian sheaves
are flasque, and the unordered Čech complex of a flasque sheaf for a finite family of opens is
exact in positive degrees.

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Proof of the Čech statement (`flasque_cech_aux`): induction on the number of members of the
family not contained in an auxiliary open `W`, for cocycles that vanish on `W`.  For a member
`U i0 ⊄ W`, the cochain `s ↦ c (i0, s)` (glued with `0` on `W`, extended by flasqueness) is a
primitive of `c` on `U i0`; subtract its differential and replace `W` by `W ∪ U i0`.
-/
public import QHKernels.Foundations.SchemeCoh.Basic
public import QHKernels.Foundations.SchemeCoh.CechBasic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec CategoryTheory TopologicalSpace Opposite Abelian

universe u w

variable {X : TopCat.{u}}

theorem mono_freeSheafMap {V U : Opens X} (i : V ⟶ U) : Mono (freeSheafMap i) := by
  have h1 : Mono (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free.{u}) := by
    apply (config := { allowSynthFailures := true }) NatTrans.mono_of_mono_app
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono _

/-- Injective abelian sheaves are flasque. -/
theorem isFlasque_of_injective (I : TopCat.Sheaf AddCommGrpCat.{u} X) [Injective I] :
    TopCat.Sheaf.IsFlasque I where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    have := mono_freeSheafMap i.unop
    have h := homEquivSections_map i.unop I
      (Injective.factorThru ((homEquivSections V.unop I).symm s) (freeSheafMap i.unop))
    rw [Injective.comp_factorThru, Equiv.apply_symm_apply] at h
    exact ⟨_, h.symm⟩

theorem eq_zero_of_two (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V)
    (h₂ : U₂ ≤ V) (hcover : V ≤ U₁ ⊔ U₂) (s : F.obj.obj (op V)) (e₁ : rs F.obj h₁ s = 0)
    (e₂ : rs F.obj h₂ s = 0) : s = 0 :=
  TopCat.Sheaf.eq_of_locally_eq₂ F (homOfLE h₁) (homOfLE h₂) hcover s 0
    (e₁.trans (map_zero (rs F.obj h₁)).symm) (e₂.trans (map_zero (rs F.obj h₂)).symm)

/-- Gluing a section on `A` that vanishes on `A ⊓ B` with `0` on `B`, and extending to `V`. -/
theorem flasque_glue (F : TopCat.Sheaf AddCommGrpCat.{u} X) [TopCat.Sheaf.IsFlasque F]
    {A B V : Opens X} (hA : A ≤ V) (hB : B ≤ V) (a : F.obj.obj (op A))
    (ha : rs F.obj (inf_le_left : A ⊓ B ≤ A) a = 0) :
    ∃ e : F.obj.obj (op V), rs F.obj hA e = a ∧ rs F.obj hB e = 0 := by
  let f : Fin 2 → Opens X := ![A, B]
  let sf : (i : Fin 2) → F.obj.obj (op (f i))
    | 0 => a
    | 1 => 0
  have hba : rs F.obj (inf_le_right : B ⊓ A ≤ A) a = 0 := by
    have := rs_rs F.obj ((inf_comm B A).le : B ⊓ A ≤ A ⊓ B) inf_le_left a
    rw [ha, map_zero] at this
    exact this.symm
  have hcomp : TopCat.Presheaf.IsCompatible F.obj f sf := by
    simp only [TopCat.Presheaf.IsCompatible, Fin.forall_fin_two]
    exact ⟨⟨rfl, ha.trans (map_zero (rs F.obj (inf_le_right : A ⊓ B ≤ B))).symm⟩,
      (map_zero (rs F.obj (inf_le_left : B ⊓ A ≤ B))).trans hba.symm, rfl⟩
  obtain ⟨gl, hgl, -⟩ := F.existsUnique_gluing f sf hcomp
  have hle : iSup f ≤ V := iSup_le (Fin.forall_fin_two.2 ⟨hA, hB⟩)
  obtain ⟨e, he⟩ := (AddCommGrpCat.epi_iff_surjective (F.obj.map (homOfLE hle).op)).mp
    inferInstance gl
  have he' : rs F.obj hle e = gl := he
  refine ⟨e, ?_, ?_⟩
  · have h0 : rs F.obj (le_iSup f 0) gl = a := hgl 0
    exact (rs_rs F.obj (le_iSup f 0) hle e).symm.trans ((congrArg _ he').trans h0)
  · have h1 : rs F.obj (le_iSup f 1) gl = 0 := hgl 1
    exact (rs_rs F.obj (le_iSup f 1) hle e).symm.trans ((congrArg _ he').trans h1)

section Cech

variable {ι : Type w}

theorem cons_comp_zero' {p : ℕ} (k : ι) (t : Fin p → ι) :
    (Fin.cons k t : Fin (p + 1) → ι) ∘ (0 : Fin (p + 1)).succAbove = t := by
  funext a; simp

theorem cons_comp_succ' {p : ℕ} (k : ι) (t : Fin (p + 1) → ι) (i : Fin (p + 1)) :
    (Fin.cons k t : Fin (p + 2) → ι) ∘ i.succ.succAbove = Fin.cons k (t ∘ i.succAbove) := by
  funext a
  cases a using Fin.cases with
  | zero => simp
  | succ a => simp

theorem cechOpen_cons_le (U : ι → Opens X) (i0 : ι) {q : ℕ} (s : Fin q → ι) :
    cechOpen U (Fin.cons i0 s : Fin (q + 1) → ι) ≤ cechOpen U s :=
  le_iInf fun k => (iInf_le (fun k => U ((Fin.cons i0 s : Fin (q + 1) → ι) k)) k.succ).trans
    (by rw [Fin.cons_succ])

theorem cechOpen_cons_le_left (U : ι → Opens X) (i0 : ι) {q : ℕ} (s : Fin q → ι) :
    cechOpen U (Fin.cons i0 s : Fin (q + 1) → ι) ≤ U i0 :=
  (iInf_le (fun k => U ((Fin.cons i0 s : Fin (q + 1) → ι) k)) 0).trans (by rw [Fin.cons_zero])

theorem inf_le_cechOpen_cons (U : ι → Opens X) (i0 : ι) {q : ℕ} (s : Fin q → ι) :
    U i0 ⊓ cechOpen U s ≤ cechOpen U (Fin.cons i0 s : Fin (q + 1) → ι) := by
  refine le_iInf fun k => ?_
  cases k using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact inf_le_left
  | succ k => rw [Fin.cons_succ]; exact inf_le_right.trans (iInf_le _ k)

theorem sheafCechD_add (P : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) {p : ℕ}
    (c c' : ∀ s : Fin (p + 1) → ι, P.obj (op (cechOpen U s))) :
    sheafCechD P U (fun s => c s + c' s) = fun t => sheafCechD P U c t + sheafCechD P U c' t := by
  funext t
  simp only [sheafCechD_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem flasque_cech_aux (F : TopCat.Sheaf AddCommGrpCat.{u} X) [TopCat.Sheaf.IsFlasque F]
    [Finite ι] (U : ι → Opens X) (p : ℕ) :
    ∀ (N : ℕ) (W : Opens X), {i | ¬ U i ≤ W}.ncard = N →
    ∀ c : (∀ t : Fin (p + 2) → ι, F.obj.obj (op (cechOpen U t))),
      (∀ t, rs F.obj (inf_le_right : W ⊓ cechOpen U t ≤ cechOpen U t) (c t) = 0) →
      sheafCechD F.obj U c = 0 →
      ∃ b : (∀ s : Fin (p + 1) → ι, F.obj.obj (op (cechOpen U s))),
        (∀ s, rs F.obj (inf_le_right : W ⊓ cechOpen U s ≤ cechOpen U s) (b s) = 0) ∧
          sheafCechD F.obj U b = c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W hN c hc0 hc
  by_cases hall : ∀ i, U i ≤ W
  · have hczero : c = 0 := by
      funext t
      have hle : cechOpen U t ≤ W ⊓ cechOpen U t :=
        le_inf ((iInf_le _ 0).trans (hall (t 0))) le_rfl
      have h := rs_rs F.obj hle inf_le_right (c t)
      rw [hc0 t, map_zero] at h
      rw [Pi.zero_apply, ← rs_self F.obj (c t)]
      exact h.symm
    exact ⟨0, fun s => map_zero _, by rw [hczero]; exact sheafCechD_zero F.obj U⟩
  · obtain ⟨i0, hi0⟩ := not_forall.1 hall
    have hG : ∀ s : Fin (p + 1) → ι, ∃ e : F.obj.obj (op (cechOpen U s)),
        rs F.obj (cechOpen_cons_le U i0 s) e = c (Fin.cons i0 s) ∧
          rs F.obj (inf_le_right : W ⊓ cechOpen U s ≤ cechOpen U s) e = 0 := by
      intro s
      apply flasque_glue F (cechOpen_cons_le U i0 s) inf_le_right (c (Fin.cons i0 s))
      have hle : cechOpen U (Fin.cons i0 s : Fin (p + 2) → ι) ⊓ (W ⊓ cechOpen U s) ≤
          W ⊓ cechOpen U (Fin.cons i0 s : Fin (p + 2) → ι) :=
        le_inf (inf_le_right.trans inf_le_left) inf_le_left
      have h := rs_rs F.obj hle inf_le_right (c (Fin.cons i0 s))
      rw [hc0, map_zero] at h
      exact h.symm
    choose e he₁ he₂ using hG
    have hc'cocycle : sheafCechD F.obj U (fun t => c t - sheafCechD F.obj U e t) = 0 := by
      rw [sheafCechD_sub]
      funext u
      rw [congrFun hc u, congrFun (sheafCechD_comp F.obj U e) u]
      simp
    have hc'0 : ∀ t, rs F.obj (inf_le_right : (W ⊔ U i0) ⊓ cechOpen U t ≤ cechOpen U t)
        (c t - sheafCechD F.obj U e t) = 0 := by
      intro t
      have hW : rs F.obj (inf_le_right : W ⊓ cechOpen U t ≤ cechOpen U t)
          (c t - sheafCechD F.obj U e t) = 0 := by
        rw [map_sub, hc0, zero_sub, neg_eq_zero, sheafCechD_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : W ⊓ cechOpen U t ≤ W ⊓ cechOpen U (t ∘ j.succAbove) :=
          inf_le_inf_left _ (face_le U t j)
        have h := rs_rs F.obj hle inf_le_right (e (t ∘ j.succAbove))
        rw [he₂, map_zero] at h
        rw [map_zsmul, rs_rs]
        exact (congrArg _ h.symm).trans (smul_zero _)
      have hA : rs F.obj (cechOpen_cons_le U i0 t) (c t - sheafCechD F.obj U e t) = 0 := by
        have key : ∀ j : Fin (p + 2), rs F.obj (face_le U (Fin.cons i0 t) j.succ)
            (c ((Fin.cons i0 t : Fin (p + 3) → ι) ∘ j.succ.succAbove)) =
            rs F.obj ((cechOpen_cons_le U i0 t).trans (face_le U t j)) (e (t ∘ j.succAbove)) := by
          intro j
          have hle : cechOpen U (Fin.cons i0 t : Fin (p + 3) → ι) ≤
              cechOpen U (Fin.cons i0 (t ∘ j.succAbove) : Fin (p + 2) → ι) := by
            rw [← cons_comp_succ']; exact face_le U _ j.succ
          rw [← rs_rs F.obj hle (cechOpen_cons_le U i0 (t ∘ j.succAbove)), he₁]
          exact rs_congr F.obj U (cons_comp_succ' i0 t j) c _ _
        have h3 := congrFun hc (Fin.cons i0 t)
        rw [sheafCechD_apply, Fin.sum_univ_succ] at h3
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
          neg_smul, Finset.sum_neg_distrib, Pi.zero_apply] at h3
        rw [add_neg_eq_zero] at h3
        rw [map_sub, sub_eq_zero, sheafCechD_apply, map_sum]
        calc rs F.obj (cechOpen_cons_le U i0 t) (c t)
            = rs F.obj (face_le U (Fin.cons i0 t) 0)
                (c ((Fin.cons i0 t : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove)) :=
              rs_congr F.obj U (cons_comp_zero' i0 t).symm c _ _
          _ = _ := h3
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [key j, map_zsmul, rs_rs]
      have hcover : (W ⊔ U i0) ⊓ cechOpen U t ≤
          (W ⊓ cechOpen U t) ⊔ cechOpen U (Fin.cons i0 t : Fin (p + 3) → ι) := by
        rw [inf_sup_right]
        exact sup_le_sup_left (inf_le_cechOpen_cons U i0 t) _
      refine eq_zero_of_two F (inf_le_inf_right _ le_sup_left : W ⊓ cechOpen U t ≤ _)
        (le_inf ((cechOpen_cons_le_left U i0 t).trans le_sup_right) (cechOpen_cons_le U i0 t))
        hcover _ ?_ ?_
      · rw [rs_rs]; exact hW
      · rw [rs_rs]; exact hA
    have hlt : {i | ¬ U i ≤ W ⊔ U i0}.ncard < N := by
      rw [← hN]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨fun i hi h => hi (h.trans le_sup_left), fun h => ?_⟩
      exact h hi0 le_sup_right
    obtain ⟨b', hb'0, hb'⟩ := ih _ hlt (W ⊔ U i0) rfl _ hc'0 hc'cocycle
    refine ⟨fun s => e s + b' s, fun s => ?_, ?_⟩
    · have hle : W ⊓ cechOpen U s ≤ (W ⊔ U i0) ⊓ cechOpen U s := inf_le_inf_right _ le_sup_left
      have h := rs_rs F.obj hle inf_le_right (b' s)
      rw [hb'0, map_zero] at h
      rw [map_add, he₂, zero_add]
      exact h.symm
    · rw [sheafCechD_add, hb']
      funext t
      simp

/-- The unordered Čech complex of a flasque sheaf for a finite family of opens is exact in
positive degrees. -/
theorem flasque_cechExactAt (F : TopCat.Sheaf AddCommGrpCat.{u} X) [TopCat.Sheaf.IsFlasque F]
    [Finite ι] (U : ι → Opens X) (p : ℕ) : SheafCechExactAt F.obj U p := by
  intro c hc
  obtain ⟨b, -, hb⟩ := flasque_cech_aux F U p _ ⊥ rfl c (fun t => by
    have : Subsingleton (F.obj.obj (op (⊥ ⊓ cechOpen U t))) := by
      rw [bot_inf_eq]
      exact AddCommGrpCat.subsingleton_of_isZero (Limits.IsZero.of_iso (Limits.isZero_zero _)
        ((TopCat.Sheaf.isTerminalOfEmpty F).uniqueUpToIso Limits.HasZeroObject.zeroIsTerminal))
    exact Subsingleton.elim _ _) hc
  exact ⟨b, hb⟩

end Cech

end QHKernels.SchemeCoh
