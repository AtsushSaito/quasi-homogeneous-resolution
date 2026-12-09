# Plan: a Lean route to `StatementMScheme` without stacks (task T044)

STATUS 2026-12-10: drafted by AI (task T044), unreviewed.  This is a design document.  Nothing in it
has passed the gate of lean/CLAUDE.md.  The mathematical argument of §3 ("route C") was worked out
on paper during this task; it has not been read by anyone else, and it is NOT the argument of
docs/MATH.md §3 (it does not use Bergh's theorem).  Treat every "Lemma" below as a claim to be
attacked, not as a result.  The first task of §8 is an independent adversarial review.

What was actually run: four small Lean files against the pinned Mathlib (§6, code in the appendix);
two toy examples by hand (§3.6).  Everything else is reading and paper work.

Sources read for this plan: lean/ROADMAP.md, SURVEY.md, TASKS.md, docs/MATH.md, the notes
proof-gaps-2026-12-06, bergh-algorithm, bergh-isomorphism-T032; Bergh arXiv:1409.5713v1 §5, §7, §8
(text pp. 16–18, 25–36) and Bergh–Rydh arXiv:1905.00872v1 §1 (pp. 1–7) from the PDF text.  Bergh §6
(conormal invariants, Prop 6.7–6.11) and Bergh–Rydh §2–§7 were not read line by line.

## 0. Summary

* **Recommendation: route C** (§3): present every space as `U = Spec A ∖ V(…)` with `A` a
  `ℤ^n`-graded finitely generated `k`-algebra (the grading is the torus action), take the quotient
  once, at the end, as Mathlib's `Proj` of a ray subring `⊕_k A_{kχ}`, and remove the stabilisers
  by a loop of "weighted blow-ups of the fixed locus of a cyclic subgroup of the torus", each of
  which is a one-line ring construction `A ↦ A'' = A[a·t^{ω(a)}, t^{-r}] ⊆ A[t, t⁻¹]`.
  The loop ends with a free torus action, and then smoothness of the quotient is a retract
  argument.  No algebraic spaces, no stacks, no coarse spaces, no SNC divisors, no conormal
  invariants, no stacky fans, no Bergh, no Keel–Mori.
* Why it is so much shorter than Bergh's algorithm: Bergh needs functoriality because a general
  tame stack is only étale-locally a quotient, and local recipes must glue.  Here the stack is a
  global quotient by a split torus `T`, every stabiliser is a subgroup of the same `T`, and a
  character `g` of finite order of `T` is a global object.  "Blow up the fixed locus of `⟨g⟩`
  with the weights that `g` dictates" is therefore a global, choice-free operation.
* The one genuinely geometric lemma is **F1** (§3.3): the weighted Rees algebra of a smooth
  `ℤ/r`-graded algebra is smooth.  It needs étale coordinates made of homogeneous elements.
  Everything else is lattice arithmetic and graded commutative algebra.
* Size estimate for route C: 13,000–20,000 lines of Lean in six milestones (§5).  Route B
  (Bergh's algorithm made equivariant): 30,000–50,000 lines and several places where the source
  omits the argument.  Route A (general stacks): more than 100,000 lines.
* What route C does NOT give: Bergh's destackification, functoriality, a normal-crossings
  exceptional divisor, any statement about a stack or a coarse space.  The scheme `X'` it builds
  is a different resolution from the one in docs/MATH.md.  For `StatementMScheme` and
  `StatementMSchemeIsoOffVertex` (existence statements) this does not matter.
* Decision for the human (I do not decide): accept that the Lean target is reached by an
  argument that bypasses Bergh.  Milestones M1–M2 are needed by route B as well, so work can start
  before that decision.

## 1. Target and constraints

`QHKernels.Spec.StatementMScheme` (lean/QHKernels/Spec/StatementM.lean): for a field `k`, a domain
`R` with an `ℕ`-grading `𝒜`, `QHSetting k R 𝒜` (finite type, `R_0 = k`, punctured cone smooth over
`k`), there are a scheme `X'` and `π : X' ⟶ Spec R` with `Smooth (π ≫ …)`, `IsProper π`,
`Scheme.BirationalOver π (𝟙 _)`.  `StatementMSchemeIsoOffVertex` adds `IsIso (π ∣_ puncturedSpec 𝒜)`.

Observation about the statement as drafted: if the irrelevant ideal is `0` (`R = k`), the
construction below gives `Proj = ∅`, which is not birational to `Spec k`.  That case must be split
off (`X' = Spec R`, `π = 𝟙`).  The spec itself is fine.

Gate: a milestone is a `def … : Prop` in `QHKernels/Spec/**` plus a proof named in targets.txt.
Spec files contain only `def`s (verify.sh bans `theorem`, `set_option`, … there).

## 2. The three routes

### Route A — general theory

Needed, none of it in Mathlib (SURVEY §1–§5): algebraic spaces (étale sheaves, representable
diagonal, étale atlas; `Smooth`, `IsProper` for them), algebraic stacks on top of
`Pseudofunctor.IsStack`, quotient stacks via torsors, inertia, Keel–Mori (existence of the coarse
space; a long argument with étale-local quotient presentations), tame stacks (AOV), root stacks,
blow-ups of stacks, then all of Bergh §2–§8.  And at the end one still has to show that the
coarse space is a scheme (Bergh–Rydh Remark 1.3, stated without proof there).
Estimate: well over 100,000 lines; the Stacks-project chapters on algebraic spaces and stacks are
prerequisites.  Much of it would be valuable for Mathlib, none of it is on the shortest path.
Verdict: not recommended as the path to `StatementMScheme`.

### Route B — Bergh's algorithm, equivariantly, without stacks

Dictionary (worked out on paper in this task; "pair" = `(U, T)`, `U` smooth quasi-affine,
`T = 𝔾ₘ^n` acting with finite stabilisers; on an invariant affine piece the action is a
`ℤ^n`-grading):

| Stack notion | Stack-free form | Checked how |
|---|---|---|
| `[U/T]` | the pair; all statements are about `ℤ^n`-graded rings | — |
| stabiliser at a point | `ℤ^n / M_P`, `M_P` = subgroup generated by degrees of homogeneous elements outside the homogeneous prime `P` | definition; compiles (`stabLattice`, §6) |
| blow-up in a `T`-invariant smooth centre `V(I)` | `A ↦ A[It, t⁻¹]` (extended Rees algebra), torus `T × 𝔾ₘ`, new open set = preimage of `U` minus `V(It)`; the exceptional divisor is `V(t⁻¹)`, cut out by one global semi-invariant | paper |
| `r`-th root stack along `V(s)`, `s` semi-invariant of degree `δ` | `A ↦ A[z, h, h⁻¹]/(s − h z^r)`, grading group `ℤ^n × ℤ`, `deg z = (0,1)`, `deg h = (δ, −r)`; this is the fibre product with `[𝔸¹/𝔾ₘ] → [𝔸¹/𝔾ₘ]`, `z ↦ z^r`, written with a torus so that the grading group stays free | paper; see the warning below |
| coarse space | `Proj` of a ray subring, or glue `Spec (A_f)_0` | paper |
| destackified | NOT "free action".  Bergh's end state is independency index 0: stabilisers are products of `μ_{d_i}` acting on single divisor coordinates (labels do not become 1, notes bergh-algorithm.md §実装 1).  The quotient is then smooth by descent along `x_i ↦ x_i^{d_i}`, not by a torsor argument | Bergh Prop 8.3, p. 35 |

Warning found while checking the root construction: the naive cover `A[z]/(z^r − s)` (group
`T ×_{𝔾ₘ} 𝔾ₘ`) is the same stack only up to a choice, and in characteristic `p | r` the ring
`A[z]/(z^r − s)` need not be smooth away from `V(s)`: `A = k[x,y]`, `s = 1 + y^p x`, `r = p`
gives `(z−1)^p = y^p x`, singular along `y = 0, z = 1`.  With the unit `h` the equation
`s = h z^r` is smooth there (`∂/∂h = z^r ≠ 0`).  So the form with `h` is the one to use.

How local toric choices glue in route B.  Bergh's Algorithm E (p. 33) is: (E1) take the locus
`Z` where the aggregate invariant (independency index, toroidal index, divisorial type) is
maximal; (E2) blow it up, mark the exceptional divisor as distinguished; (E3–E4) run the
combinatorial Algorithm A on the single stacky cone given by the divisorial type along `Z` and
perform the corresponding blow-ups of intersections of divisors and root stacks; (E5) Algorithm D;
repeat.  Gluing works because the centres are either maximal loci of pointwise invariants or
intersections of globally ordered divisors.  Without stacks one would need: the conormal
characters at a homogeneous prime as a graded module over a graded field; the five invariants of
§7; Prop 6.11 (maximal loci are smooth; Bergh proves it through étale toric charts and
functoriality, Prop 6.7–6.8); Lemma 8.1 (transformation of characters under blow-up — in the
extended-Rees form this is a direct computation: the new grading group modulo the new stabiliser
lattice is the old one, `y_j ↦ a_j − a_p`, `t⁻¹ ↦ a_p`, checked on paper); correctness of
Algorithms C, D, E; Algorithm A with its termination (T033, T045; step A2 is ambiguous in the
source, MATH.md §5); the final descent; and the step Bergh omits on p. 36 ("we omit the details").
Prop 7.9 is "left to the reader".
Estimate: 30,000–50,000 lines; difficulty high; several unknowns.  It would formalise the proof
that docs/MATH.md cites.  Verdict: keep as the fallback.

### Route C — graded rings only, a different algorithm (recommended)

§3.  It reuses the dictionary of route B for the pair and the quotient, replaces Bergh's
algorithm by a loop that only ever blows up fixed loci of cyclic subgroups of the torus (with
weights), and ends with a free action.

Other shortcuts considered and rejected:
* Ambient toric destackification of `[((𝔸^n∖0)×𝔸¹)/𝔾ₘ]` followed by strict transform: the centres
  are coordinate strata, and `X` meets them non-transversally in general (this is the Newton
  degeneracy problem of route 1; T020–T022).  Only fixed loci are safe centres — which is what
  route C uses.
* Surface case separately: with route C the general case costs the same as the surface case,
  because no cone combinatorics is needed; no separate treatment is planned.
* Resolving the coarse space `Proj B≥0` directly (blow up its singular locus): needs the
  étale-local structure of the quotient, which is harder than working upstairs.

## 3. Route C: the argument on paper

Everything here is my own derivation of 2026-12-10, unreviewed.

### 3.1 Data

A **pair** is `(A, M, χ)`: `M = ℤ^n`, `A` an `M`-graded finitely generated `k`-algebra that is a
domain, `χ ∈ M`.  Write `S = ⊕_{j≥0} A_{jχ}` (ray subring, `ℕ`-graded), `X(A,χ) = Proj S`,
structure map to `Spec A_0`.
For a homogeneous prime `P`: `S_P` = set of degrees of homogeneous elements not in `P` (a
submonoid), `M_P` = subgroup generated by `S_P`.  "Stabiliser order at `P`" means `[M : M_P]`.
`U_χ` = set of homogeneous primes not containing `⋃_{j>0} A_{jχ}` (semistable points).
A **good set** `G` is a set of homogeneous primes; a **certificate family** `Λ` is a finite set of
homomorphisms `λ : M → ℤ` with `λ(χ) > 0`.  Invariants carried along:

* (I1) for `P ∈ G` there is a homogeneous `h ∉ P` with `A_h` smooth over `k`;
* (I2) `[M : M_P] ≤ r_max < ∞` for `P ∈ G`;
* (I3) every homogeneous prime `P ∉ G` has a certificate: some `λ ∈ Λ` with `λ(deg x) ≤ 0` for
  all generators `x ∉ P` (for a fixed finite set of homogeneous generators of `A`);
* (I4) `A_0 = R`, and for `ρ` in a fixed finite set `Ρ ⊂ R` covering the punctured cone, `A_ρ`
  has homogeneous units of every degree occurring in `A` and `(A_ρ)_0 = R_ρ`.

Lemma 1 (`U_χ ⊆ G`).  If `P ∈ U_χ` then `jχ ∈ S_P` for some `j > 0`; `S_P` is generated by the
degrees of the generators outside `P` (a homogeneous element outside `P` has a monomial outside
`P`), so a certificate `λ` would give `λ(jχ) ≤ 0`, contradicting `λ(χ) > 0`.  By (I3), `P ∈ G`.

### 3.2 Start

`B = R[s]`, `M = ℤ`, `deg(r s^a) = deg r − a` (the grading of Spec/Rees.lean), `χ = 1`, so
`S = B≥0` and `X = Proj B≥0` (the object of T006/T039).  Generators: homogeneous generators
`f_1,…,f_q` of `R` of positive degree, and `s`.  `G = {P : some f_i ∉ P}`, `Λ = {id}`,
`Ρ = {f_i s^{d_i}}` (elements of `B_0 ≅ R`).
(I1): `B_{f_i} = R_{f_i}[s]`, smooth by (A4).  (I2): `d_i ∈ S_P`, so `[ℤ : M_P] ≤ max d_i`.
(I3): outside `G` the generators not in `P` are among `s`, degree `−1`.  (I4): on `D(f_i s^{d_i})`
both `f_i` and `s` are units.

### 3.3 The step

Suppose `r_max > 1`.  Choose `P_0 ∈ G` with `[M : M_{P_0}] = r_max` and a homomorphism
`g : M → (1/r)ℤ/ℤ`, surjective, `r > 1`, with `g(M_{P_0}) = 0`.  Put `ω(m) = r·g(m) ∈ {0,…,r−1}`
and, for homogeneous `a`, `ω(a) = ω(deg a)`.  (`g` is a subgroup `μ_r ⊆ T`; `V(a : ω(a) ≠ 0)` is
its fixed locus, the **centre**; `P` is in the centre iff `g(M_P) = 0`.)  Define

    A'' = k-subalgebra of A[t, t⁻¹] generated by  τ'' = t^{-r}  and  y_a = a·t^{ω(a)}  (a homogeneous),
    M'' = {(m, n) ∈ M × ℤ : n ≡ ω(m) mod r},   deg y_a = (deg a, ω(a)),  deg τ'' = (0, −r).

Facts (each a few lines on paper):

* (a) `A''` is generated by `τ''` and the `y_i = x_i t^{ω_i}` for the generators `x_i` of `A`
  (`ω` is subadditive up to multiples of `r`, and one can multiply by `τ''`).  `A''_{(0,0)} = A_0`.
  `A ⊇ A^{(0)} = ⊕_{ω(m)=0} A_m ⊆ A''`, and `a^r = y_a^r τ''^{ω(a)}`.
* (b) To a homogeneous prime `P''` of `A''` attach `P = ⟨a homogeneous : a^r ∈ P''⟩`, a homogeneous
  prime of `A`.  If `τ'' ∈ P''` then `P` is in the centre.  If `τ'' ∉ P''` then `y_a ∈ P'' ⇔ a ∈ P`.
* (c) New good set: `G'' = {P'' : P ∈ G and some y_a ∉ P'' with ω(a) ≠ 0}`.
* (d) **Index drop over the centre.**  Let `P'' ∈ G''`, `τ'' ∈ P''`, and `y_a ∉ P''`, `0 < ω(a) < r`.
  All homogeneous `b ∉ P` have `ω(b) = 0`, so `b = b t^0 ∈ A'' ∖ P''` and `M_P × 0 ⊆ M''_{P''}`.
  `Γ'' = M''/(M_P × 0)` maps onto `ℤ` by `(m,n) ↦ n` with kernel of order `[M:M_P]/r`, hence
  `[M'' : M''_{P''}] ≤ |Γ''/⟨deg y_a⟩| = [M : M_P]·ω(a)/r < [M : M_P]`.
* (e) **No change off the centre.**  If `τ'' ∉ P''` then `M''_{P''} = (M_P × ℤ) ∩ M''`, of the same
  index as `M_P` in `M`, and `N ↦ (N × ℤ) ∩ M''` is injective on subgroups.  `P'' ∈ G''` forces
  `g(M_P) ≠ 0`.
* (f) **Termination.**  Let `𝒩` = the set of `M_P`, `P ∈ G`, of index `r_max` (finite: `ℤ^n` has
  finitely many subgroups of a given index).  By (d), (e): `r''_max ≤ r_max`, and if equal then
  `𝒩''` injects into `{N ∈ 𝒩 : g(N) ≠ 0} ⊆ 𝒩 ∖ {M_{P_0}}`.  So `(r_max, |𝒩|)` drops
  lexicographically.
* (g) **Certificates.**  `Λ'' = {(0,1)} ∪ {(λ,0), (λ,−C_λ) : λ ∈ Λ}`, `C_λ = max(0, max_i λ(deg x_i))`.
  If no `y_i` with `ω_i ≠ 0` is outside `P''`: `(0,1)` works.  Else `P ∉ G`, with certificate `λ`;
  if `τ'' ∉ P''` use `(λ,0)`; if `τ'' ∈ P''` then `x_i ∉ P ⇔ (ω_i = 0 and y_i ∉ P'')` and `(λ,−C_λ)`
  works (`ω_i ≥ 1` on the other `y_i`).  Choose `χ'' = (Lχ, r)` with `r | L` and
  `L·λ(χ) > r·C_λ` for all `λ`; then `χ'' ∈ M''` and (I3) holds.
* (h) (I4): if `A_ρ` has units of all degrees, one of them has `ω = 1`, so `τ''` is a unit of
  `A''_ρ = ⊕_{(m,n) ∈ M''} (A_ρ)_m t^n`, which has units of all degrees of `M''`; degree 0 unchanged.
* (i) (I1) is Lemma F1 plus descent:

**Lemma F1.**  Let `A` be a smooth `k`-algebra with a `ℤ/r`-grading, and
`A' = A[t⁻¹, a t^{ω}  (a ∈ A_ω, 0 ≤ ω < r)] ⊆ A[t,t⁻¹]`.  Then `A'` is smooth over `k[τ]`,
`τ = t⁻¹`.
Sketch.  Local on `Spec A_0` (`A` is integral over `A_0`, so `Spec A → Spec A_0` is closed and
invariant neighbourhoods exist, as in Bergh Lemma 5.2).
Non-fixed point (`a^r ∉ 𝔮` for some homogeneous `a` of degree `ω ≠ 0`): on `D(a^r)`, `τ` is a
unit and `A' = A[t,t⁻¹]`.
Fixed point `P`: choose homogeneous `f_1..f_N` with `df_i` a basis of `Ω_{A/k} ⊗ κ(P)`
(differentials of homogeneous elements span); after shrinking, `k[X] → A_h` is étale and graded.
Linearisation: the ideal `I` of all homogeneous elements of non-zero degree equals
`(f_i : ω_i ≠ 0)` near `P`.  (Both quotients are smooth — `A/I` by the lifting argument
"compose a lift with the projection to degree 0; the cross terms lie in the square-zero ideal" —
and the conormal map of `A/(f_i) → A/I` is zero because `∂a/∂f_j` has non-zero degree for `a` of
non-zero degree and `f_j` of degree 0; so the kernel is idempotent, hence 0 near `P`.)
Then by induction on `ω`: `A_ω ⊆` the ideal generated by monomials in the `f_i` of weight `≥ ω`.
Hence `A'_h = A_h ⊗_{k[X]} k[X]'` (flatness), and `k[X]' = k[X_i t^{ω_i}, t⁻¹]` is a polynomial
ring over `k[τ]`.  So `A'_h` is étale over a polynomial ring over `k[τ]`.  ∎

Descent: `A' = ⊕_{c<r} τ^c A''` (the `ℤ/r`-grading `ω − n`), i.e. `A' ≅ k[τ] ⊗_{k[τ'']} A''`, and
`k[τ'']→k[τ]` is faithfully flat, so `A''` is smooth over `k[τ'']`, hence over `k`
(Mathlib: `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`, checked to exist, §6).
This works for `p | r`.

### 3.4 The end: free action

When `r_max = 1`: for `f ∈ A_{jχ}`, `j > 0`, all homogeneous primes of `A_f` lie in `U_χ ⊆ G`.

Lemma 2 (closed orbits).  If every homogeneous prime of a graded ring `D` has `M_P` of finite
index, then every `S_P` is a group.  (If `S_P` is not a group, `F = S_P ∩ −S_P` has infinite
index in `M_P`, and the ideal spanned by the degrees in `S_P ∖ F` is a homogeneous prime of `D/P`
with stabiliser lattice `F`.)

Lemma 3 (free quotient).  If `A_f` is smooth and `M_P = M` for all homogeneous primes, then
`(A_f)_0` is smooth.  (At a prime `𝔮` of `(A_f)_0` take a homogeneous prime `P` over it; by Lemma 2
there are homogeneous `a_i, a_i' ∉ P` of degrees `±e_i`; `h = ∏ a_i a_i'` has degree 0, and
`A_{fh}` has a multiplicative family of homogeneous units; then the degree-0 part is a retract:
`a ↦ Σ_m a_m u_m⁻¹`.  Compiles: §6, E2.)

So every chart `(A_f)_0 = S_{(f)}` of `Proj S` is smooth (compiles: E3), `Proj S → Spec S_0 =
Spec R` is proper by the Mathlib instance once `S` is of finite type over `S_0`
(Gordan: `AddSubmonoid.fg_eqLocusM`), and by (I4) the map is an isomorphism over each `D(ρ)`:
`S_ρ = R_ρ[u]`, whose `Proj` is `Spec R_ρ`.  That gives birationality (with `Proj` of a domain
irreducible) and the isomorphism over the punctured cone.

### 3.5 What the argument does not use

Toric geometry, fans, star subdivisions, multiplicities, the identification of `Proj S` with a
coarse space, generic freeness as a separate hypothesis, normal crossings, perfectness of `k`,
`gcd` of the weights, the characteristic.  Properness is free at every stage because the quotient
is a `Proj` over `R` by definition; this is why no ampleness statement is needed — only the
inclusion `U_χ ⊆ G`, which the certificates give.

### 3.6 Hand checks (two toy cases only)

* `R = k[x,y]`, weights `(1,2)`.  `B = k[x,y,s]`, stabiliser `μ_2` on `x = s = 0`.  `g(m) = m/2`:
  `A'' = k[X, y, S, τ'']`, `X = xt`, `S = st`, degrees `(1,1),(2,0),(−1,1),(0,−2)`.  The good set
  is `D(Xτ'', yX, yS)`, the Cox irrelevant ideal of the fan with rays `(1,0),(1,1),(1,2),(0,1)`.
  A first, wrong, definition of `G''` (using `J·A''` instead of `P`) was caught by this example.
* `μ_3` with characters `(1,2)` inside a torus (`A = k[x_1,x_2,u^{±1}]`, degrees `1,2,3`):
  indices at the two new fixed points are `1` and `2`, as (d) predicts; a second step makes the
  action free; the result is the minimal resolution of `A_2`.

No example with a non-toric `A`, and no example in dimension ≥ 3, was computed.  Task C02.

## 4. Dependency graph of Lean statements

Names are proposals.  "Mathlib" lists declarations found by grep in the pinned Mathlib on
2026-12-10; "(new)" means a local definition.  Signatures are rough.

| # | Name | Statement | Rough signature | Uses (Mathlib) | Depends |
|---|---|---|---|---|---|
| D1 | `stabLattice` (def) | `M_P` | `(𝒜 : ι → Submodule k A) (P : Ideal A) : AddSubgroup ι` := closure of `{m | ∃ a ∈ 𝒜 m, a ∉ P}` | `AddSubgroup.closure` | — |
| D2 | `wRees` (def) | `A''` | `(𝒜) (ω : ι → ℕ) (r : ℕ) : Subalgebra k A[T;T⁻¹]` := `Algebra.adjoin k ({T (-r)} ∪ {C a * T (ω m)})` | `LaurentPolynomial.T`, `.C`, `Algebra.adjoin` | — |
| D3 | `IsRaySubring` (def, Prop) | `(S,ℬ)` is `⊕_j A_{jχ}` via an injective `φ : S →+* A`, in the style of `IsWeightedRees` | `(𝒜) (χ : ι) (ℬ : ℕ → τ) (φ : S →+* A) : Prop` | — | — |
| L1 | `FormallySmoothOfRetract` | retract of a formally smooth algebra | `(i : C →ₐ[k] A) (r : A →ₐ[k] C), r.comp i = id → FormallySmooth k A → FormallySmooth k C` | `Algebra.FormallySmooth.iff_comp_surjective`, `.comp_surjective` | — (E1) |
| L2 | `GradedUnitsRetract` | homogeneous units `u : Multiplicative ι →* Aˣ` ⇒ degree-0 part formally smooth | `[GradedAlgebra 𝒜] [FormallySmooth k A] (u) (hu : ∀ m, ↑(u (ofAdd m)) ∈ 𝒜 m) : FormallySmooth k (SetLike.GradeZero.subalgebra 𝒜)` | `DirectSum.toAlgebra`, `DirectSum.decomposeAlgEquiv`, `SetLike.GradeZero.subalgebra` | L1 (E2) |
| L3 | `StabMonoidIsGroup` | Lemma 2 | `(∀ P prime homogeneous, (stabLattice 𝒜 P).FiniteIndex) → ∀ P …, ∀ m, (∃ a ∈ 𝒜 m, a ∉ P) → ∃ b ∈ 𝒜 (-m), b ∉ P` | `AddSubgroup.FiniteIndex`, `Ideal.IsHomogeneous` | D1 |
| L4 | `FreeQuotientSmooth` | Lemma 3 | see `FreeQuotientSmooth` in the appendix (compiles as a `def : Prop`) | `Algebra.Smooth`, `Algebra.smoothLocus_eq_univ_iff`, `IsLocalization.Away`, `HomogeneousLocalization.Away.isLocalization_mul`; finite presentation of `A_0` via L6 | L2, L3 |
| L5 | `ProjSmoothOfAway` | charts smooth ⇒ `Proj` smooth | appendix E3 | `Proj.affineOpenCover`, `Proj.awayι_toSpecZero`, `HasRingHomProperty.Spec_iff`, `IsZariskiLocalAtSource.iff_of_openCover` | — (E3) |
| L6 | `RaySubringFiniteType` | `⊕_j A_{jχ}` and `A_0` of finite type | `FiniteType k A → IsRaySubring 𝒜 χ ℬ φ → FiniteType (ℬ 0) S` | `AddSubmonoid.fg_eqLocusM` (Gordan), `GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous` | D3 |
| L7 | `ProjDomainIrreducible` | `Proj` of a graded domain: non-empty basic opens are dense | `[IsDomain A] → f ≠ 0 → Dense (Proj.basicOpen 𝒜 f)` | `ProjectiveSpectrum` topology, `Proj.basicOpen_mul`; no irreducibility instance for `Proj` was found | — |
| L8 | `ReesGraded` | `R[s]` is `ℤ`-graded by `reesPiece`; `B_0 ≅ R`; `B_f = R_f[s]` | instance in a proof file; continues `Rees2`, T039 | `GradedAlgebra`, `Polynomial` | — |
| L9 | `PuncturedSmoothAway` | `QHSetting` ⇒ `R_f` smooth for homogeneous `f` of positive degree | `QHSetting k R 𝒜 → f ∈ 𝒜 d → 0 < d → Algebra.Smooth k (Localization.Away f)` | `HasRingHomProperty` for `Smooth`, `IsAffineOpen`, `PrimeSpectrum.basicOpen` | — |
| L10 | `ProjIsoOverUnitLocus` | (I4) ⇒ `Proj S → Spec S_0` is an isomorphism over `D(ρ)` | `IsIso (Proj.toSpecZero ℬ ∣_ D(ρ))` | `Proj.basicOpenIsoSpec`, `IsZariskiLocalAtTarget (isomorphisms Scheme)` | D3 |
| T1 | `StatementMSchemeFree` | `StatementMSchemeIsoOffVertex` under the extra hypothesis that all `M_P = ℤ` on `D(B_+)` (e.g. `R` generated in degree 1) | spec `def : Prop` | `IsProper (Proj.toSpecZero _)` instance, `Scheme.Hom.birationalOver` | L4–L10 |
| K1 | `GradedKaehler` | `Ω_{A/k}` of a graded algebra: differentials of homogeneous elements span; partial derivatives w.r.t. a homogeneous basis are homogeneous | — | `KaehlerDifferential`, `KaehlerDifferential.span_range_derivation` | — |
| K2 | `HomogeneousEtaleChart` | smooth graded `A`, fixed prime `P` ⇒ homogeneous `f_i`, `h ∈ A_0 ∖ P`, `k[X] → A_h` étale | — | `Algebra.IsStandardSmooth.of_basis_kaehlerDifferential`, `Algebra.FormallySmooth.iff_split_injection`, `PrimeSpectrum.isClosedMap_comap_of_isIntegral`; whether "smooth + `df_i` basis ⇒ étale over `k[f]`" exists as a lemma was not found | K1 |
| K3 | `FixedLocusSmooth` | `A` formally smooth, graded ⇒ `A/(nonzero degrees)` formally smooth | — | `FormallySmooth.iff_comp_surjective` | — |
| K4 | `Linearisation` | ideal of the fixed locus `= (f_i : ω_i ≠ 0)` near `P` | — | `iff_split_injection`, idempotent finitely generated ideals | K1–K3 |
| K5 | `MonomialWeightedRees` | `k[X]' ≅` polynomial ring over `k[τ]` | — | `MvPolynomial`, `LaurentPolynomial` | D2 |
| F1 | `WeightedReesSmooth` | Lemma F1 (+ descent to `A''`) | appendix (compiles as a `def : Prop`, form over `k`) | `Algebra.Etale`, base change, `Module.Flat`, `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat` | K2, K4, K5 |
| S1 | `StepIndexDrop` | (d) | lattice statement about `stabLattice` of `wRees` | `AddSubgroup.index`, `ZMod` | D1, D2 |
| S2 | `StepOffCentre` | (b), (e) | — | — | D1, D2 |
| S3 | `StepCertificates` | (g) and Lemma 1 | — | `Finset`, linear maps `ι →+ ℤ` | D2 |
| S4 | `StepUnits` | (a), (h) | — | — | D2 |
| S5 | `StepTermination` | (f): finitely many subgroups of given index; measure drops | — | no lemma "finitely many subgroups of index `r` in `ℤ^n`" was searched for | S1, S2 |
| T2 | `StatementMScheme` | existing spec | existing | — | T1, F1, S1–S5 |
| T3 | `StatementMSchemeIsoOffVertex` | existing spec | existing | — | T2, L10 |

Design points that affect signatures (to settle in the first tasks):
* Grading type.  `Ideal.IsPrime.homogeneousCore` (RingTheory/GradedAlgebra/Radical.lean:147)
  needs a linear order with `IsOrderedCancelAddMonoid` on `ι`; `Fin n → ℤ` with the product
  order is not linear.  Either grade by a lexicographic type, or never use homogeneous cores
  (only homogeneous primes) — the plan needs cores only to pass from a prime to a homogeneous one.
* The grading group changes at each step.  To avoid re-basing `M'' ⊂ M × ℤ`, grade `A''` by
  `ℤ^{n+1}` and carry the support lattice (subgroup generated by degrees of non-zero homogeneous
  elements); "free" then means `M_P =` support lattice.  L2 needs units indexed by a basis of that
  lattice (subgroups of `ℤ^n` are free).
* The loop quantifies over rings in a fixed universe; the induction is a `Prop`-level statement
  "for every pair with (I1)–(I4) there is a free one with the same `R`", by strong induction on
  `(r_max, |𝒩|)`.  Bundling a pair needs a `structure`; structures live in proof files, the spec
  statements mention only the final `Prop`s.

## 5. Milestones

Each is a spec `def : Prop` plus a proof.  Lines are Lean lines including auxiliary lemmas;
they are guesses from the size of comparable Mathlib files, not measurements.

| M | Gate statement(s) | Content | Lines | Difficulty | Can I see the proof? |
|---|---|---|---|---|---|
| M1 | `GradedUnitsRetract`, `StabMonoidIsGroup`, `FreeQuotientSmooth`, `ProjSmoothOfAway`, `RaySubringFiniteType` | graded toolkit, free quotient | 2,500–4,000 | medium | yes; L1, L2, L5 compile as experiments |
| M2 | `StatementMSchemeFree` | `R[s]` graded, translation of (A4) to rings, birationality, isomorphism over the unit locus; first end-to-end use of `Proj`, `IsProper`, `BirationalOver` | 2,000–3,000 | medium (scheme API friction) | yes on paper; L7, L9, L10 untested in Lean |
| M3 | `WeightedReesSmooth` | graded Kähler differentials, homogeneous étale charts, linearisation, monomial model, descent | 3,000–5,000 | hard | paper sketch only (§3.3); this is the milestone most likely to hide an error |
| M4 | `StepIndexDrop`, `StepOffCentre`, `StepCertificates`, `StepUnits` | the step as statements about `wRees` | 2,500–4,000 | medium | yes on paper; untested |
| M5 | `StatementMScheme` | bundling, induction on `(r_max, |𝒩|)`, assembly, the case `R = k` | 2,000–3,000 | medium–hard (dependent bookkeeping) | yes on paper |
| M6 | `StatementMSchemeIsoOffVertex` | covering of the punctured cone by the `D(ρ)` | 500–1,000 | easy–medium | yes on paper |

Total 12,500–20,000 lines.  M1 and M2 are also prerequisites of route B.
Order: M1 → M2 → (M3 ∥ M4) → M5 → M6.  M3 and M4 are independent of each other.

## 6. Feasibility experiments (2026-12-10)

Run as `cd lean && lake env lean <file>` against the pinned Mathlib; files in
`/private/tmp/claude-501/s/504680147326/scratchpad/plan/` (temporary; the code is in the
appendix).  "Compiles" = no error and no `sorry`; it is not the gate.

| File | What | Result |
|---|---|---|
| E1.lean | L1: retract of a formally smooth algebra is formally smooth | compiles, first attempt, 6 lines of proof |
| E2.lean | L2: homogeneous units ⇒ retraction onto degree 0 ⇒ `FormallySmooth k (GradeZero.subalgebra 𝒜)`, any grading group | compiles after 4 attempts, ~45 lines; uses one `erw` |
| E3.lean | L5: `Proj 𝒜` smooth over `Spec k` if all `Away 𝒜 f` are | compiles after 4 attempts, ~20 lines; the cover index had to be destructured through a helper lemma (reducibility of `ℕ+`) |
| E5.lean | `stabLattice`, `wRees`, statements `WeightedReesSmooth`, `FreeQuotientSmooth` as `def : Prop`; Gordan's lemma instance; existence of the descent lemma and of `homogeneousCore` primality | compiles; statements only |

Not tested: anything in M3 and M4; L3, L4, L6–L10.

## 7. Top risks

1. **The argument of §3 is new and unreviewed.**  If Lemma F1 or step (d)/(g) is wrong, route C
   falls back to route B, keeping M1–M2.  Mitigation: tasks C01 (review) and C02 (computation)
   before any work on M3–M5.
2. **M3 (F1).**  Needs a graded structure on Kähler differentials and a homogeneous étale chart;
   Mathlib has the ungraded statements (`IsSmoothAt.exists_isStandardEtale_mvPolynomial`,
   `IsStandardSmooth.of_basis_kaehlerDifferential`) but the coordinates there are not homogeneous.
   The linearisation step is the subtle one in characteristic `p | r`.
3. **Dependent bookkeeping in M5**: rings, grading groups and generator sets change at each step.
   A bad choice of bundling can double the size.
4. **Mathlib friction** already seen in E2/E3 (`erw`, transparency of `ℕ+`), and the module
   system (`module`, `public import`) used by the repo's files, which the experiments did not use.
5. **Scope of the claim.**  A proof along route C formalises `StatementMScheme`, not "Statement M
   via Bergh".  docs/MATH.md would need a sentence saying that the Lean proof is a different
   argument.  The words of lean/CLAUDE.md apply: only a strict CI pass counts.
6. The grading type decision (§4) may force a refactor of the existing `ℕ`-graded spec files'
   interface to `ℤ`-gradings (`reesPiece` is a family of sets, not a `GradedAlgebra`).

## 8. First ten tasks (rows for lean/TASKS.md; IDs provisional — T046 onward may be taken)

| ID | Phase | Task | Depends | Status |
|---|---|---|---|---|
| C01 | C | Paper: write §3 of lean/PLAN-scheme-M.md as a full proof (docs/notes-ja), every lemma with all hypotheses; then an independent adversarial review that tries to break (d), (g), Lemma 2 and Lemma F1 (in particular the linearisation for `p | r`, and the definition of `G''`).  Output: list of errors or "no error found", and a go/no-go for route C | T044 | todo |
| C02 | C | Macaulay2: implement one step `A ↦ A''` for graded quotients of polynomial rings (generators `y_i = x_i t^{ω_i}`, `τ''`; ideal by elimination), iterate until all `M_P` on the good set are full, and test smoothness of the final charts `(A_f)_0` by the Jacobian criterion.  At least 10 catalog samples, including `p | r`, one non-hypersurface, one of dimension 3.  Record failures | C01 | todo |
| C03 | C/M1 | Spec + proof: `GradedUnitsRetract` (L1, L2) from the appendix code, in the repo's module style, without `erw` if possible | — | todo |
| C04 | C/M1 | Spec + proof: `ProjSmoothOfAway` (L5) from the appendix code | — | todo |
| C05 | C/M1 | Decide the grading type (lexicographic `ℤ^n` vs no homogeneous cores) with a 50-line experiment each; then Spec + proof: `stabLattice`, `StabMonoidIsGroup` (L3) | — | todo |
| C06 | C/M1 | Spec + proof: `FreeQuotientSmooth` (L4): localisation at a degree-0 element, units from L3, L2, finite presentation of the degree-0 part | C03, C05, C07 | todo |
| C07 | C/M1 | Spec + proof: `IsRaySubring`, `RaySubringFiniteType` (L6) with `AddSubmonoid.fg_eqLocusM`; existence of a ray subring as a graded ring (non-vacuity, as `WeightedReesExists`) | — | todo |
| C08 | C/M2 | Proof file: `R[s]` as a `ℤ`-graded algebra (from `Rees2`; coordinate with T039), `B_0 ≅ R`, `B_f = R_f[s]`; Spec + proof: `PuncturedSmoothAway` (L9) | T039 | todo |
| C09 | C/M2 | Spec + proof: `ProjDomainIrreducible` (L7), `ProjIsoOverUnitLocus` (L10); then `StatementMSchemeFree` (T1), including the case `R = k` | C04, C06, C07, C08 | todo |
| C10 | C/M3 | Spec draft only: `WeightedReesSmooth`, `MonomialWeightedRees`, `Linearisation`; 100-line experiments for a grading on `Ω[A⁄k]` and for "étale over `k[f_1..f_N]` from a basis `df_i`" | C01 | todo |

Tasks already in the queue: T039 (grading of `R[s]`, finite generation of `B≥0`) is on the path.
T033, T034, T045 (stacky fans, Algorithms A/B) are not used by route C; they remain relevant to
route B and to the Macaulay2 package.  T043 (paper proof via Bergh–Rydh) stays the reference for
docs/MATH.md.

## 9. What remains unknown or out of reach

* Whether §3 survives review.  I could not find an error; that is all I can say.
* Whether route C's `X'` equals, or maps to, the coarse space of Bergh's destackification: not
  examined; not needed.
* Projectivity of `π` is plausible (`X'` is a `Proj` over `R`) but "projective morphism" is not
  in the target statements and was not checked against a Mathlib definition.
* `𝔾ₘ`-equivariance of `π`, minimality, normal crossings of the exceptional locus: not addressed.
* "Statement M as in docs/MATH.md" (an algebraic space, obtained from Bergh): cannot be stated
  in Mathlib today and is not what this plan formalises.  Route A is the only way to that and is
  out of reach at this project's scale.
* Extensions M′, M″ (T010–T013, T026): route C needs a torus action on the total space; for M″
  the extended Rees algebra of the filtration has one, so the method may extend, not examined.
* Line counts are estimates; none of M3–M6 has been tried in Lean.

## Appendix: experiment code (compiled 2026-12-10, plain `import`, not in the repo's module style)

E1 (L1):

```lean
import Mathlib.RingTheory.Smooth.Basic
open Algebra
theorem formallySmooth_of_retract {k C A : Type*} [CommRing k] [CommRing C] [CommRing A]
    [Algebra k C] [Algebra k A] (i : C →ₐ[k] A) (r : A →ₐ[k] C)
    (h : r.comp i = AlgHom.id k C) [FormallySmooth k A] : FormallySmooth k C := by
  rw [FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI g
  obtain ⟨ψ, hψ⟩ := FormallySmooth.comp_surjective k A I hI (g.comp r)
  refine ⟨ψ.comp i, ?_⟩
  rw [← AlgHom.comp_assoc, hψ, AlgHom.comp_assoc, h, AlgHom.comp_id]
```

E2 (L2):

```lean
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Smooth.Basic
open DirectSum Algebra
variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup ι] [DecidableEq ι]
  (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜]

/-- `a ↦ Σ_m a_m · u(m)⁻¹`. -/
noncomputable def untwist (u : Multiplicative ι →* Aˣ) : A →ₐ[k] A :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i)
    (fun i => (LinearMap.mulRight k (((u (.ofAdd i))⁻¹ : Aˣ) : A)).comp (𝒜 i).subtype)
    (by simp [GradedMonoid.GOne.one])
    (by
      intro i j ai aj
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
        LinearMap.mulRight_apply, ofAdd_add, map_mul, mul_inv, Units.val_mul]
      change ((ai : A) * (aj : A)) * _ = _
      ring)).comp (decomposeAlgEquiv 𝒜).toAlgHom

theorem untwist_of_mem (u : Multiplicative ι →* Aˣ) {m : ι} {a : A} (ha : a ∈ 𝒜 m) :
    untwist 𝒜 u a = a * ((u (.ofAdd m))⁻¹ : Aˣ) := by
  simp [untwist, decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha]
  erw [toSemiring_of]
  rfl

theorem untwist_mem_zero (u : Multiplicative ι →* Aˣ)
    (hu : ∀ m, ((u (.ofAdd m) : Aˣ) : A) ∈ 𝒜 m) (a : A) : untwist 𝒜 u a ∈ 𝒜 0 := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rename_i m
    rw [untwist_of_mem 𝒜 u a.2]
    have h := SetLike.mul_mem_graded a.2 (hu (-m))
    rw [add_neg_cancel] at h
    convert h using 2
    simp [ofAdd_neg]
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem formallySmooth_zero_of_units [FormallySmooth k A] (u : Multiplicative ι →* Aˣ)
    (hu : ∀ m, ((u (.ofAdd m) : Aˣ) : A) ∈ 𝒜 m) :
    FormallySmooth k (SetLike.GradeZero.subalgebra 𝒜) := by
  rw [FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI g
  let r : A →ₐ[k] SetLike.GradeZero.subalgebra 𝒜 :=
    (untwist 𝒜 u).codRestrict _ (untwist_mem_zero 𝒜 u hu)
  obtain ⟨ψ, hψ⟩ := FormallySmooth.comp_surjective k A I hI (g.comp r)
  refine ⟨ψ.comp (SetLike.GradeZero.subalgebra 𝒜).val, ?_⟩
  ext ⟨a, ha⟩
  have := congrArg (fun f => f a) hψ
  simp only [AlgHom.comp_apply] at this ⊢
  rw [Subalgebra.val_apply]
  refine this.trans (congrArg g ?_)
  apply Subtype.ext
  have ha' : a ∈ 𝒜 0 := ha
  change untwist 𝒜 u a = a
  rw [untwist_of_mem 𝒜 u ha']
  simp
```

E3 (L5):

```lean
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

theorem smooth_awayι_comp (d : ℕ) (f : A) (hd : 0 < d) (hf : f ∈ 𝒜 d)
    (h : ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap k (𝒜 0))).Smooth) :
    Smooth (Proj.awayι 𝒜 f hf hd ≫ Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact h

theorem proj_smooth_of_away
    (h : ∀ (d : ℕ) (f : A), 0 < d → f ∈ 𝒜 d →
      ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap k (𝒜 0))).Smooth) :
    Smooth (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (Proj.affineOpenCover 𝒜).openCover]
  intro i
  let j : Σ i : ℕ+, 𝒜 i := i
  exact smooth_awayι_comp 𝒜 _ _ j.1.2 j.2.2 (h _ _ j.1.2 j.2.2)
```

E5 (definitions and statements; nothing shown):

```lean
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Smooth.Basic
open LaurentPolynomial
universe u

def stabLattice {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup ι]
    (𝒜 : ι → Submodule k A) (P : Ideal A) : AddSubgroup ι :=
  AddSubgroup.closure {m | ∃ a ∈ 𝒜 m, a ∉ P}

noncomputable def wRees {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (𝒜 : ι → Submodule k A) (ω : ι → ℕ) (r : ℕ) : Subalgebra k A[T;T⁻¹] :=
  Algebra.adjoin k ({T (-(r : ℤ))} ∪ {p | ∃ m, ∃ a ∈ 𝒜 m, p = C a * T (ω m : ℤ)})

def WeightedReesSmooth : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (r : ℕ) [NeZero r]
    (𝒜 : ZMod r → Submodule k A) [GradedAlgebra 𝒜],
    Algebra.Smooth k A →
    Algebra.Smooth k
      (Algebra.adjoin k (({T (-1)} : Set A[T;T⁻¹]) ∪
        {p | ∃ m : ZMod r, ∃ a ∈ 𝒜 m, p = C a * T (m.val : ℤ)}))

def FreeQuotientSmooth : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (n : ℕ)
    (𝒜 : (Fin n → ℤ) → Submodule k A) [GradedAlgebra 𝒜],
    Algebra.Smooth k A →
    (∀ P : Ideal A, P.IsPrime → P.IsHomogeneous 𝒜 → stabLattice 𝒜 P = ⊤) →
    Algebra.Smooth k (SetLike.GradeZero.subalgebra 𝒜)
```
