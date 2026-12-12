module

/-
Foundations/SchemeCoh/Leray.lean — work package A3 of lean/PLAN-rationality.md, vanishing form: for a finite
family of opens covering the space, such that an abelian sheaf `F` has no higher cohomology on
the finite intersections, the unordered Čech complex of `F` is exact in degree `n + 1` iff
`H^{n+1}(X, F) = 0` (`cech_iff`).

STATUS 2026-12-10: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as
verified until `verify.sh --strict` passes in CI on main.

Proof: dimension shifting along `0 → F → I → Q → 0` with `I` injective (hence flasque, hence
Čech-exact); diagram chases on cochains.  Not here: an isomorphism between Čech and derived
cohomology groups.
-/

public import QHKernels.Foundations.SchemeCoh.Flasque
public import QHKernels.Foundations.SchemeCoh.Vanishing

@[expose] public section

namespace QHKernels.SchemeCoh

open QHKernels.Spec CategoryTheory TopologicalSpace Opposite Abelian

universe u w

variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

theorem exists_of_comp_injδ_eq_zero {A : TopCat.Sheaf AddCommGrpCat.{u} X} {n : ℕ}
    (η : Ext.{u} A (injQ F) n) (h : η.comp (injδ F) rfl = 0) :
    ∃ y : Ext.{u} A (Injective.under F) n, y.comp (Ext.mk₀ (injπ F)) (add_zero n) = η :=
  Ext.covariant_sequence_exact₃ A (injSC_shortExact F) η rfl h

theorem injπ_app_surjective_of_ext (V : Opens X) (h : ∀ ξ : Ext.{u} (freeSheaf V) F 1, ξ = 0)
    (q : (injQ F).obj.obj (op V)) :
    ∃ s : (Injective.under F).obj.obj (op V), (injπ F).hom.app (op V) s = q := by
  obtain ⟨y, hy⟩ := exists_of_comp_injδ_eq_zero F
    (Ext.mk₀ ((homEquivSections V (injQ F)).symm q)) (h _)
  obtain ⟨ψ, rfl⟩ := exists_mk₀ y
  rw [Ext.mk₀_comp_mk₀] at hy
  have h2 := (Ext.mk₀_bijective _ _).1 hy
  refine ⟨homEquivSections V _ ψ, ?_⟩
  rw [← homEquivSections_comp, h2, Equiv.apply_symm_apply]

theorem ext_one_eq_zero_of_surjective (V : Opens X)
    (h : ∀ q : (injQ F).obj.obj (op V),
      ∃ s : (Injective.under F).obj.obj (op V), (injπ F).hom.app (op V) s = q)
    (ξ : Ext.{u} (freeSheaf V) F 1) : ξ = 0 := by
  obtain ⟨η, rfl⟩ := exists_comp_injδ F ξ
  obtain ⟨φ, rfl⟩ := exists_mk₀ η
  obtain ⟨s, hs⟩ := h (homEquivSections V _ φ)
  have h2 : φ = (homEquivSections V _).symm s ≫ injπ F := by
    apply (homEquivSections V _).injective
    rw [homEquivSections_comp, Equiv.apply_symm_apply, hs]
  rw [h2, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, injπ_comp_injδ, Ext.comp_zero]

theorem ext_shift (A : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) :
    (∀ ξ : Ext.{u} A F (n + 2), ξ = 0) ↔ (∀ η : Ext.{u} A (injQ F) (n + 1), η = 0) := by
  constructor
  · intro h η
    obtain ⟨y, rfl⟩ := exists_of_comp_injδ_eq_zero F η (h _)
    rw [Ext.eq_zero_of_injective (I := Injective.under F) y, Ext.zero_comp]
  · intro h ξ
    obtain ⟨η, rfl⟩ := exists_comp_injδ F ξ
    rw [h η, Ext.zero_comp]

theorem homEquivSections_zero (V : Opens X) (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    homEquivSections V G 0 = 0 := by
  have h := homEquivSections_add V G 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem injι_app_injective (V : Opens X) :
    Function.Injective ((Injective.ι F).hom.app (op V)).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have h1 : (homEquivSections V F).symm t ≫ Injective.ι F = 0 := by
    apply (homEquivSections V _).injective
    rw [homEquivSections_comp, Equiv.apply_symm_apply, homEquivSections_zero]
    exact ht
  have h2 : (homEquivSections V F).symm t = 0 := Limits.zero_of_comp_mono _ h1
  rw [← Equiv.apply_symm_apply (homEquivSections V F) t, h2, homEquivSections_zero]

theorem injπ_ι_app (V : Opens X) (t : F.obj.obj (op V)) :
    ((injπ F).hom.app (op V)).hom (((Injective.ι F).hom.app (op V)).hom t) = 0 := by
  have h1 := homEquivSections_comp V ((homEquivSections V F).symm t) (Injective.ι F)
  have h2 := homEquivSections_comp V ((homEquivSections V F).symm t ≫ Injective.ι F) (injπ F)
  have e : ((homEquivSections V F).symm t ≫ Injective.ι F) ≫ injπ F = 0 := by
    rw [Category.assoc, show Injective.ι F ≫ injπ F = 0 from (injSC F).zero, Limits.comp_zero]
  rw [e, homEquivSections_zero, h1, Equiv.apply_symm_apply] at h2
  exact h2.symm

theorem exists_of_injπ_app_eq_zero (V : Opens X) (s : (Injective.under F).obj.obj (op V))
    (h : ((injπ F).hom.app (op V)).hom s = 0) :
    ∃ t : F.obj.obj (op V), ((Injective.ι F).hom.app (op V)).hom t = s :=
  TopCat.Sheaf.sections_exact_of_left_exact (injSC_shortExact F).exact
    (injSC_shortExact F).mono_f s h

section Chase

variable {ι : Type w} (U : ι → Opens X)

/-- Unordered Čech cochains on `p`-tuples. -/
abbrev Coch (P : TopCat.Presheaf AddCommGrpCat.{u} X) (p : ℕ) : Type _ :=
  ∀ s : Fin p → ι, P.obj (op (cechOpen U s))

/-- `F` has no higher cohomology on the finite intersections of the family. -/
def Acyc : Prop :=
  ∀ (p : ℕ) (s : Fin (p + 1) → ι) (i : ℕ) (ξ : Ext.{u} (freeSheaf (cechOpen U s)) F (i + 1)),
    ξ = 0

variable {F U} in
theorem Acyc.injQ (hF : Acyc F U) : Acyc (injQ F) U :=
  fun p s i => (ext_shift F _ i).1 (hF p s (i + 1))

theorem mapC_zero {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (τ : P ⟶ Q) {p : ℕ} :
    mapC τ U (0 : Coch U P p) = 0 := by
  funext s
  simp only [mapC, Pi.zero_apply, map_zero]

theorem mapC_sub {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (τ : P ⟶ Q) {p : ℕ}
    (b b' : Coch U P p) :
    mapC τ U (fun s => b s - b' s) = fun s => mapC τ U b s - mapC τ U b' s := by
  funext s
  simp only [mapC, map_sub]

theorem mapι_injective {p : ℕ} (a a' : Coch U F.obj p)
    (h : mapC (Injective.ι F).hom U a = mapC (Injective.ι F).hom U a') : a = a' :=
  funext fun s => injι_app_injective F _ (congrFun h s)

theorem mapπ_mapι {p : ℕ} (a : Coch U F.obj p) :
    mapC (injπ F).hom U (mapC (Injective.ι F).hom U a) = 0 :=
  funext fun s => injπ_ι_app F _ (a s)

theorem exists_mapι {p : ℕ} (b : Coch U (Injective.under F).obj p)
    (h : mapC (injπ F).hom U b = 0) : ∃ a : Coch U F.obj p, mapC (Injective.ι F).hom U a = b := by
  have h' := fun s => exists_of_injπ_app_eq_zero F _ (b s) (congrFun h s)
  choose a ha using h'
  exact ⟨a, funext ha⟩

variable {F U} in
theorem exists_mapπ (hF : Acyc F U) {p : ℕ} (c : Coch U (injQ F).obj (p + 1)) :
    ∃ b : Coch U (Injective.under F).obj (p + 1), mapC (injπ F).hom U b = c := by
  have h' := fun s => injπ_app_surjective_of_ext F (cechOpen U s) (hF p s 0) (c s)
  choose b hb using h'
  exact ⟨b, funext hb⟩

/-- Restriction of a global section to the members of the family, as a `0`-cochain. -/
noncomputable def aug (P : TopCat.Presheaf AddCommGrpCat.{u} X) (s : P.obj (op ⊤)) :
    Coch U P 1 :=
  fun _ => rs P le_top s

theorem sheafCechD_aug (P : TopCat.Presheaf AddCommGrpCat.{u} X) (s : P.obj (op ⊤)) :
    sheafCechD P U (aug U P s) = 0 := by
  funext t
  rw [sheafCechD_apply, Fin.sum_univ_two]
  simp only [aug, rs_rs, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    add_neg_cancel, Pi.zero_apply]

theorem mapC_aug {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (τ : P ⟶ Q) (s : P.obj (op ⊤)) :
    mapC τ U (aug U P s) = aug U Q ((τ.app (op ⊤)).hom s) :=
  funext fun _ => app_rs τ le_top s

theorem top_le_iSup_cechOpen (hcov : (⊤ : Opens X) ≤ ⨆ i, U i) :
    (⊤ : Opens X) ≤ ⨆ i, cechOpen U (fun _ : Fin 1 => i) :=
  hcov.trans (iSup_mono fun _ => le_iInf fun _ => le_rfl)

theorem aug_injective (G : TopCat.Sheaf AddCommGrpCat.{u} X) (hcov : (⊤ : Opens X) ≤ ⨆ i, U i)
    (s s' : G.obj.obj (op ⊤)) (h : aug U G.obj s = aug U G.obj s') : s = s' :=
  TopCat.Sheaf.eq_of_locally_eq' G (fun i => cechOpen U (fun _ : Fin 1 => i)) ⊤
    (fun _ => homOfLE le_top) (top_le_iSup_cechOpen U hcov) s s' (fun i => congrFun h (fun _ => i))

theorem exists_aug (G : TopCat.Sheaf AddCommGrpCat.{u} X) (hcov : (⊤ : Opens X) ≤ ⨆ i, U i)
    (b : Coch U G.obj 1) (hb : sheafCechD G.obj U b = 0) : ∃ s, aug U G.obj s = b := by
  have hcomp : TopCat.Presheaf.IsCompatible G.obj (fun i => cechOpen U (fun _ : Fin 1 => i))
      (fun i => b (fun _ => i)) := by
    intro i j
    have h := congrFun hb ![i, j]
    rw [sheafCechD_apply, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      Pi.zero_apply] at h
    rw [add_neg_eq_zero] at h
    have hle : cechOpen U (fun _ : Fin 1 => i) ⊓ cechOpen U (fun _ : Fin 1 => j) ≤
        cechOpen U ![i, j] := le_iInf fun k => by
      fin_cases k
      · exact inf_le_left.trans (iInf_le _ 0)
      · exact inf_le_right.trans (iInf_le _ 0)
    have e0 : (![i, j] : Fin 2 → ι) ∘ (0 : Fin 2).succAbove = fun _ => j := by
      funext k; fin_cases k; rfl
    have e1 : (![i, j] : Fin 2 → ι) ∘ (1 : Fin 2).succAbove = fun _ => i := by
      funext k; fin_cases k; rfl
    have h' := congrArg (rs G.obj hle) h
    rw [rs_rs, rs_rs] at h'
    exact ((rs_congr G.obj U e1 b _ inf_le_left).symm.trans h'.symm).trans
      (rs_congr G.obj U e0 b _ inf_le_right)
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' G
    (fun i => cechOpen U (fun _ : Fin 1 => i)) ⊤ (fun _ => homOfLE le_top)
    (top_le_iSup_cechOpen U hcov) (fun i => b (fun _ => i)) hcomp
  refine ⟨s, funext fun t => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, t = fun _ => i := ⟨t 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
  exact hs i

variable {F U} in
theorem cech_succ_iff [Finite ι] (hF : Acyc F U) (n : ℕ) :
    SheafCechExactAt F.obj U (n + 1) ↔ SheafCechExactAt (injQ F).obj U n := by
  have := isFlasque_of_injective (Injective.under F)
  have hI0 := flasque_cechExactAt (Injective.under F) U n
  have hI1 := flasque_cechExactAt (Injective.under F) U (n + 1)
  constructor
  · intro hFe c hc
    obtain ⟨b, rfl⟩ := exists_mapπ hF c
    have h1 : mapC (injπ F).hom U (sheafCechD (Injective.under F).obj U b) = 0 := by
      rw [← sheafCechD_mapC]; exact hc
    obtain ⟨a, ha⟩ := exists_mapι F U _ h1
    have h2 : sheafCechD F.obj U a = 0 := by
      apply mapι_injective F U
      rw [mapC_zero, ← sheafCechD_mapC, ha, sheafCechD_comp]
    obtain ⟨a', rfl⟩ := hFe a h2
    have h3 : sheafCechD (Injective.under F).obj U
        (fun s => b s - mapC (Injective.ι F).hom U a' s) = 0 := by
      rw [sheafCechD_sub, sheafCechD_mapC, ha]
      funext t
      exact sub_self _
    obtain ⟨e, he⟩ := hI0 _ h3
    refine ⟨mapC (injπ F).hom U e, ?_⟩
    rw [sheafCechD_mapC, he, mapC_sub, mapπ_mapι]
    funext s
    simp
  · intro hQe a ha
    obtain ⟨b, hb⟩ := hI1 (mapC (Injective.ι F).hom U a)
      (by rw [sheafCechD_mapC, ha, mapC_zero])
    have h1 : sheafCechD (injQ F).obj U (mapC (injπ F).hom U b) = 0 := by
      rw [sheafCechD_mapC, hb, mapπ_mapι]
    obtain ⟨q, hq⟩ := hQe _ h1
    obtain ⟨e, rfl⟩ := exists_mapπ hF q
    have h2 : mapC (injπ F).hom U
        (fun s => b s - sheafCechD (Injective.under F).obj U e s) = 0 := by
      rw [mapC_sub, ← sheafCechD_mapC, hq]
      funext s
      exact sub_self _
    obtain ⟨a', ha'⟩ := exists_mapι F U _ h2
    refine ⟨a', mapι_injective F U _ _ ?_⟩
    rw [← sheafCechD_mapC, ha', sheafCechD_sub, hb, sheafCechD_comp]
    funext t
    simp

variable {F U} in
theorem cech_zero_iff [Finite ι] (hcov : (⊤ : Opens X) ≤ ⨆ i, U i) (hF : Acyc F U) :
    SheafCechExactAt F.obj U 0 ↔ ∀ q : (injQ F).obj.obj (op ⊤),
      ∃ s : (Injective.under F).obj.obj (op ⊤), ((injπ F).hom.app (op ⊤)).hom s = q := by
  have := isFlasque_of_injective (Injective.under F)
  have hI0 := flasque_cechExactAt (Injective.under F) U 0
  constructor
  · intro hFe q
    obtain ⟨b, hb⟩ := exists_mapπ hF (aug U (injQ F).obj q)
    have h1 : mapC (injπ F).hom U (sheafCechD (Injective.under F).obj U b) = 0 := by
      rw [← sheafCechD_mapC, hb, sheafCechD_aug]
    obtain ⟨c, hc⟩ := exists_mapι F U _ h1
    have h2 : sheafCechD F.obj U c = 0 := by
      apply mapι_injective F U
      rw [mapC_zero, ← sheafCechD_mapC, hc, sheafCechD_comp]
    obtain ⟨a, rfl⟩ := hFe c h2
    have h3 : sheafCechD (Injective.under F).obj U
        (fun s => b s - mapC (Injective.ι F).hom U a s) = 0 := by
      rw [sheafCechD_sub, sheafCechD_mapC, hc]
      funext t
      exact sub_self _
    obtain ⟨s, hs⟩ := exists_aug U (Injective.under F) hcov _ h3
    refine ⟨s, aug_injective U (injQ F) hcov _ _ ?_⟩
    rw [← mapC_aug, hs, mapC_sub, hb, mapπ_mapι]
    funext t
    simp
  · intro hsurj c hc
    obtain ⟨b, hb⟩ := hI0 (mapC (Injective.ι F).hom U c)
      (by rw [sheafCechD_mapC, hc, mapC_zero])
    have h1 : sheafCechD (injQ F).obj U (mapC (injπ F).hom U b) = 0 := by
      rw [sheafCechD_mapC, hb, mapπ_mapι]
    obtain ⟨q, hq⟩ := exists_aug U (injQ F) hcov _ h1
    obtain ⟨s, rfl⟩ := hsurj q
    have h2 : mapC (injπ F).hom U
        (fun t => b t - aug U (Injective.under F).obj s t) = 0 := by
      rw [mapC_sub, mapC_aug, hq]
      funext t
      exact sub_self _
    obtain ⟨a, ha⟩ := exists_mapι F U _ h2
    refine ⟨a, mapι_injective F U _ _ ?_⟩
    rw [← sheafCechD_mapC, ha, sheafCechD_sub, hb, sheafCechD_aug]
    funext t
    simp

/-- Vanishing form of Leray's theorem for an abelian sheaf on a topological space. -/
theorem cech_iff [Finite ι] (hcov : (⊤ : Opens X) ≤ ⨆ i, U i) (n : ℕ) :
    ∀ F : TopCat.Sheaf AddCommGrpCat.{u} X, Acyc F U →
      (SheafCechExactAt F.obj U n ↔ ∀ ξ : Ext.{u} (freeSheaf (⊤ : Opens X)) F (n + 1), ξ = 0) := by
  induction n with
  | zero =>
    intro F hF
    exact (cech_zero_iff hcov hF).trans
      ⟨ext_one_eq_zero_of_surjective F ⊤, injπ_app_surjective_of_ext F ⊤⟩
  | succ n ih =>
    intro F hF
    exact (cech_succ_iff hF n).trans ((ih (injQ F) hF.injQ).trans (ext_shift F _ n).symm)

end Chase

end QHKernels.SchemeCoh
