module

/-
TopForms/StepRoot/StepKForms.lean — the graded pieces `Spec.kaehlerTopPiece` of the top differentials
contain the wedges of "elementary" homogeneous one-forms `c · db` and of sums of two of them.

STATUS: drafted by an AI assistant; compiles locally (draft).  Nothing here counts as checked
until `verify.sh --strict` passes in CI on main.

* `IsElemForm 𝒮 e v`: `v = c · db` with `c`, `b` homogeneous, `deg c + deg b = e`.
* `smul_ιMulti_elem_mem`: `a · v_1 ∧ … ∧ v_d` is in the piece of degree `deg a + Σ e_j` when
  every `v_j` is elementary of degree `e_j`.
* `smul_ιMulti_elem_add_mem`: the same when every `v_j` is a sum of two elementary forms of
  degree `e_j`.
-/
public import QHKernels.TopForms.Chain.TopPiece

@[expose] public section

namespace QHKernels.RationalOmega4

open QHKernels.Spec

universe u v w

variable {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S]
  {ι : Type w} [AddCommMonoid ι] (𝒮 : ι → AddSubgroup S)

/-- `v = c · db` with `c ∈ 𝒮 qc`, `b ∈ 𝒮 qb`, `qc + qb = e`. -/
def IsElemForm (e : ι) (v : Ω[S⁄k]) : Prop :=
  ∃ (c b : S) (qc qb : ι), c ∈ 𝒮 qc ∧ b ∈ 𝒮 qb ∧ qc + qb = e ∧
    v = c • KaehlerDifferential.D k S b

variable {𝒮} [SetLike.GradedMonoid 𝒮] {d : ℕ}

theorem smul_ιMulti_elem_mem {q : ι} {a : S} (ha : a ∈ 𝒮 q) (v : Fin d → Ω[S⁄k]) (e : Fin d → ι)
    (hv : ∀ j, IsElemForm (k := k) 𝒮 (e j) (v j)) :
    a • exteriorPower.ιMulti S d v ∈ kaehlerTopPiece k 𝒮 d (q + ∑ j, e j) := by
  choose c b qc qb hc hb hq hvj using hv
  have e1 : v = fun j => c j • KaehlerDifferential.D k S (b j) := funext hvj
  have e2 : a • exteriorPower.ιMulti S d v =
      (a * ∏ j, c j) • exteriorPower.ιMulti S d (fun j => KaehlerDifferential.D k S (b j)) := by
    rw [e1, AlternatingMap.map_smul_univ, smul_smul]
  rw [e2]
  refine AddSubgroup.subset_closure ⟨q + ∑ j, qc j, a * ∏ j, c j, qb, b,
    SetLike.mul_mem_graded ha (SetLike.prod_mem_graded _ _ _ fun j _ => hc j), hb, ?_, rfl⟩
  rw [add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => hq j)

theorem smul_ιMulti_elem_add_mem {q : ι} {a : S} (ha : a ∈ 𝒮 q) (e : Fin d → ι)
    (v : Fin d → Ω[S⁄k])
    (hv : ∀ j, ∃ u u' : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e j) u ∧ IsElemForm (k := k) 𝒮 (e j) u' ∧
      v j = u + u') :
    a • exteriorPower.ιMulti S d v ∈ kaehlerTopPiece k 𝒮 d (q + ∑ j, e j) := by
  classical
  have key : ∀ (s : Finset (Fin d)) (v : Fin d → Ω[S⁄k]),
      (∀ j ∈ s, ∃ u u' : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e j) u ∧
        IsElemForm (k := k) 𝒮 (e j) u' ∧ v j = u + u') →
      (∀ j, j ∉ s → IsElemForm (k := k) 𝒮 (e j) (v j)) →
      a • exteriorPower.ιMulti S d v ∈ kaehlerTopPiece k 𝒮 d (q + ∑ j, e j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v _ h2
      exact smul_ιMulti_elem_mem ha v e fun j => h2 j (Finset.notMem_empty j)
    | insert j₀ s hj₀ ih =>
      intro v h1 h2
      obtain ⟨u, u', hu, hu', e1⟩ := h1 j₀ (Finset.mem_insert_self j₀ s)
      have e2 : v = Function.update v j₀ (u + u') := by
        rw [← e1, Function.update_eq_self]
      have hstep : ∀ u₀ : Ω[S⁄k], IsElemForm (k := k) 𝒮 (e j₀) u₀ →
          a • exteriorPower.ιMulti S d (Function.update v j₀ u₀) ∈
            kaehlerTopPiece k 𝒮 d (q + ∑ j, e j) := by
        intro u₀ hu₀
        refine ih _ (fun j hj => ?_) (fun j hj => ?_)
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
          rw [Function.update_of_ne hne]
          exact h1 j (Finset.mem_insert_of_mem hj)
        · by_cases hjj : j = j₀
          · subst hjj
            rw [Function.update_self]
            exact hu₀
          · rw [Function.update_of_ne hjj]
            exact h2 j fun h => (Finset.mem_insert.mp h).elim hjj hj
      rw [e2, AlternatingMap.map_update_add, smul_add]
      exact add_mem (hstep u hu) (hstep u' hu')
  exact key Finset.univ v (fun j _ => hv j) fun j hj => absurd (Finset.mem_univ j) hj

end QHKernels.RationalOmega4

end
