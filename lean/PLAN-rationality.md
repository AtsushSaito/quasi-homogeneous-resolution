# Plan: rationality and the ω-vanishing for the route C resolution, in Lean (task T063)

STATUS 2026-12-10: drafted by AI (task T063), unreviewed.  This is a design document.  Nothing in it
has passed the gate of lean/CLAUDE.md.  The mathematics it relies on is the paper note
docs/notes-ja/rationality-2026-12-09.md and grauert-riemenschneider-2026-12-09.md, which were
written for Bergh's resolution, not for the route C resolution that is formalised.  The paper
argument for route C (task T062, docs/notes-ja/rationality-route-c-2026-12-10.md) did not exist
when this plan was written; every place that depends on it is marked **[T062]**.  Treat every
"Lemma" and every line estimate below as a claim to be attacked.

What was actually run: `#check` of the Mathlib declarations of §2 against the pinned Mathlib
(commit 913696b2, 2026-12-05; toolchain v4.37.0-rc2), and one scratch file with all statements of
the appendix (214 lines, `lake env lean`, no error, no `sorry`).  No proof was attempted.

Scope set by the human (2026-12-10): missing theory is to be built from scratch; nothing is
classified "out of reach".  So for every absent piece this plan gives the smallest faithful
definition, the comparison with the standard notion (a target, or else listed as an explicit gap),
the lemmas, a line estimate, and the work package it belongs to (§7).  The risk assessment (§8) is
separate from that and is not softened.

## 0. Summary

* **What is asked.**  (a) Rationality of the vertex: `R^iπ_*O_{X′} = 0` (i > 0) ⇔
  `[H^{i+1}_m(R)]_{≥0} = 0`; with Cohen–Macaulay: ⇔ `R` CM and `a(R) < 0`; hypersurfaces
  `k[x]/(f)`: ⇔ `d < Σ w_i`.  (b) `R^iπ_*ω_{X′} = 0` (i > 0).
* **Mathlib today** (§2): it has the *definitions* of sheaf cohomology on a site (`Sheaf.H`,
  `Sheaf.H'`, long exact sequence, Mayer–Vietoris), a general Čech complex functor, modules on
  schemes with `tilde`, pushforward and quasi-coherence on `Spec`, right derived functors, a
  definition of local cohomology, `Ideal.depth` with the regular-sequence characterisation, `Proj`
  with its affine charts.  It has **none of the theorems** needed: no affine vanishing, no
  Čech-to-derived comparison, no higher direct images, no Čech/Koszul description of local
  cohomology, no graded pieces of it, no Cohen–Macaulay, no canonical module, no sheaf of
  differentials on a scheme, no `O(n)` on `Proj`, no duality.
* **Statements** (§3–§5, Lean text in the appendix, all compile):
  Tier 1 = sheaf statements with Mathlib's own definitions (`HigherDirectImagesVanish`,
  `HigherCohomologyVanishes`, `CechComparison`, `AffineVanishing`, `HasRationalResolutionO`);
  Tier 2 = graded commutative algebra without sheaves (`LocalCohPieceVanishes`,
  `HypersurfaceLocalCohomology`, `GradedCM`, `AInvariantNeg`) and the bridges
  (`ResolutionCohomologyIffLocalCohomology`, `RationalIffCMAndAInvariantNeg`,
  `HypersurfaceRationalIff`); Tier 3 = ω (`GRVanishing`, with the definition of `ω` to be built).
* **Route recommended.**  Everything goes through Čech complexes on homogeneous elements.
  The only sheaf theory to build is "Čech = derived for a finite cover with acyclic
  intersections" and "affine vanishing" (work package A, 4,000–6,300 lines); the mathematical
  content is then graded algebra (packages G, P, S).  For (a) the definition of "rational" used is
  (B) of the note (CM and `Rπ_*O = O`), which needs no ω.  For (b) the hypersurface case needs no
  duality (`ω_R = R(a)` explicitly); the general case needs graded duality over a Noether
  normalisation, not Grothendieck duality (§5).
* **The central difficulty is not Mathlib, it is the loop.**  `X′` is produced by `RouteCLoop`,
  an existence statement obtained (draft pass) by induction over steps `A ↦ A″`.  To say anything about the
  cohomology of `X′` the loop needs a new invariant (I5): "the degree-0 Čech cohomology on the
  semistable generators does not change in a step".  That is package S, it depends on **[T062]**,
  and it is the largest risk.  Before it, the same theorems can be targeted for the class
  `FreeOffVertex` (no loop, `X′ = Proj R^♮`), as separately named statements.
* **Size.**  (a) for `FreeOffVertex`: 10,000–15,000 lines (A + G + P).  (a) in general:
  + 5,000–9,000 (S) + 1,500–2,500 (D, the comparison with derived pushforward).  (b) for
  hypersurfaces: + 7,000–12,000 (W1–W3).  (b) in general: + 8,000–12,000 (W4).  Total
  33,000–54,000 lines (with G6); the present RouteC proof files are 7,558 lines.
* **First:** G1 → G3 → G4 (`HypersurfaceLocalCohomology`: the statement "`d < Σ w_i`" in pure
  algebra, any characteristic), in parallel with A.  Neither depends on [T062].

## 1. Target and constraints

Formalised so far (Spec/StatementM.lean, RouteC/M5Main.lean, draft pass):
`StatementMSchemeIsoOffVertex` — for `QHSetting k R 𝒜`, `R` a domain, there are `X′` and
`π : X′ ⟶ Spec R`, smooth over `k`, proper, birational, an isomorphism over the punctured cone.

Facts about the existing proof that matter here.
* The witness is `X′ = Proj (rayGrading 𝒜 χ)` for a datum `(A, 𝒜, χ, …)` satisfying `RouteCInv`
  with free action on the good set (`RouteCEnd`, RouteC/M5End.lean), `π = Proj.toSpecZero ≫ Spec ψ`.
* That datum is the output of `RouteCLoop`, a well-founded induction on `RouteCStepInv`.  Both
  are existence statements: the ring `A` of the end is not named, and no morphism between the
  `Proj`s of consecutive steps is constructed.
* In the class `FreeOffVertex` (Spec/RouteCM2.lean) there is no loop:
  `X′ = Proj (rayGrading (reesSub 𝒜) 1)`, the non-negative part of `R[s]`, `deg s = −1`
  (RouteC/M2Main.lean, `statementMSchemeFree_of_pos`).  This is `Proj R^♮`, `R^♮ = ⊕ R_{≥n}`.
* A statement "`∃ X′ π, resolution ∧ P(X′)`" is about the resolution chosen in the proof.
  Independence of the resolution (Chatzistamatiou–Rülling, perfect `k`) is NOT available and is
  not planned.  So "not rational" can only be stated as "the resolution built here has
  `R^iπ_*O ≠ 0`".  All Tier 2 statements have the form `∃ X′ π, IsResolution ∧ (… ↔ …)`.

Gate (lean/CLAUDE.md): a milestone is a `def … : Prop` in `QHKernels/Spec/**` and a proof named in
targets.txt.  Spec files contain only `def`s.  No statement of an existing Spec file is changed;
new statements get new names.

## 2. Survey of the pinned Mathlib

Paths are relative to `lean/.lake/packages/mathlib/Mathlib/`.  "checked" = the name was
`#check`ed or used in the scratch file.

| Topic | Status | Where / what (checked) |
|---|---|---|
| Sheaf cohomology on a site | **exists (definitions, LES)** | `CategoryTheory/Sites/SheafCohomology/Basic.lean`: `Sheaf.H F n` (= `Ext(ℤ, F)`), `Sheaf.H' F n U` (= `Ext(ℤ[U], F)`), `Sheaf.cohomologyPresheaf`, `H.equiv₀`, `functorH`; `…/ExactSequences.lean`: `longSequence_exact`, `δ`.  TODO in the file: `H' F n ⊤ ≃ H F n` and `H' F n U ≃ H (F.over U) n` are not there |
| Instances for a scheme | **exists** | `HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)`, `EnoughInjectives X.Modules`, `HasExt X.Modules`, `HasFiniteProducts X.Opens` are found by `inferInstance` |
| Cohomology of schemes / of `O_X` | **absent** | no file uses `Sheaf.H` for a scheme; no `H^i(X, O_X)` |
| Mayer–Vietoris | **exists** | `CategoryTheory/Sites/MayerVietorisSquare.lean`, `…/SheafCohomology/MayerVietoris.lean` (`sequence_exact`), `Topology/Sheaves/MayerVietoris.lean` (`Opens.mayerVietorisSquare U V`) |
| Čech | **partial** | `CategoryTheory/Sites/SheafCohomology/Cech.lean` (2026): `cechComplexFunctor U : (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ` (unordered tuples).  No theorem: no comparison with `H`, no vanishing.  `AlgebraicTopology/ExtraDegeneracy.lean`, `Limits/FormalCoproducts/ExtraDegeneracy.lean` are usable for the exactness of the Čech resolution |
| Flasque sheaves | **partial** | `Topology/Sheaves/Flasque.lean`: `IsFlasque`, `epi_of_shortExact`, `of_shortExact_of_isFlasque₁₂`.  Not there: injective ⇒ flasque, flasque ⇒ acyclic |
| Stalks, exactness | **exists** | `Topology/Sheaves/Abelian.lean`: `exact_iff_stalkFunctor_map_exact` |
| Modules on schemes | **exists** | `AlgebraicGeometry/Modules/Sheaf.lean`: `Scheme.Modules` (abelian, Grothendieck), `pushforward`, `pullback`, adjunction, `restrictFunctor`, `Γ(M, U)`; `SheafOfModules.unit` |
| Quasi-coherent, tilde | **exists (on Spec)** | `AlgebraicGeometry/Modules/Tilde.lean`: `tilde`, `tilde.adjunction`, `isQuasicoherent_iff_isIso_fromTildeΓ`, `tildeEquiv`, `IsLocalizedModule.Away f (toOpen M (basicOpen f))`; `Algebra/Category/ModuleCat/Sheaf/Quasicoherent.lean`: `IsQuasicoherent`.  Not there: qcoh on a general scheme restricted to an affine open is a tilde (only via `restrict` + the Spec statement), pushforward of qcoh along qcqs morphisms |
| Higher direct images | **absent** (definable) | `CategoryTheory/Abelian/RightDerived.lean`: `Functor.rightDerived`; `(Scheme.Modules.pushforward π).rightDerived i` typechecks (appendix).  No theorem about it |
| Affine vanishing (Serre) | **absent** | |
| Leray spectral sequence | **absent** | `Algebra/Homology/SpectralObject/**` is general machinery only |
| Local cohomology | **definition only** | `Algebra/Homology/LocalCohomology.lean`: `localCohomology J i` (colimit of `Ext(R/J^t, −)`), `isoOfSameRadical`.  TODO in the file: derived-functor, Koszul and Čech descriptions, long exact sequence.  No grading |
| Ext, derived category | **exists** | `Algebra/Homology/DerivedCategory/Ext/**`: `Abelian.Ext`, `covariantSequence_exact`, contravariant sequence, `HasExt.standard` |
| Koszul complex | **absent** | only a TODO in `RingTheory/Regular/RegularSequence.lean` |
| Regular sequences, depth | **exists** | `RingTheory/Regular/RegularSequence.lean` (`RingTheory.Sequence.IsRegular`), `RingTheory/Depth/Basic.lean`: `Ideal.depth`, `IsLocalRing.depth`, `depth_eq_sSup_length_isRegular` (Rees), behaviour in short exact sequences; `RingTheory/KrullDimension/Regular.lean` |
| Cohen–Macaulay | **absent** | (only a bibliography entry) |
| Regular rings, projective dimension | **partial** | `RingTheory/RegularLocalRing/**` (`IsRegularLocalRing`, `MvPolynomial.isRegularRing_of_isRegularRing`), `RingTheory/Regular/ProjectiveDimension.lean` |
| Canonical / dualizing module, Gorenstein, Matlis | **absent** | |
| Injective modules and localisation | **partial** | `RingTheory/LocalProperties/Injective.lean` |
| Kähler differentials | **exists (rings)** | `RingTheory/Kaehler/**` (`KaehlerDifferential`, Jacobi–Zariski, polynomial rings); `Algebra/Category/ModuleCat/Differentials/Presheaf.lean` (`PresheafOfModules.DifferentialsConstruction.relativeDifferentials'`, presheaf level).  No `Ω_{X/S}` as a `Scheme.Modules` |
| Exterior powers | **exists (modules)** | `LinearAlgebra/ExteriorPower/**` (`⋀[R]^n M`), `Algebra/Category/ModuleCat/ExteriorPower.lean`.  Not for sheaves of modules |
| Proj | **exists (scheme)** | `AlgebraicGeometry/ProjectiveSpectrum/**`: `Proj.basicOpen`, `basicOpen_mul`, `isAffineOpen_basicOpen`, `basicOpenIsoAway : Away 𝒜 f ≅ Γ(Proj 𝒜, D₊(f))`, `awayι`, `toSpecZero`, `IsProper (toSpecZero 𝒜)`, `affineOpenCoverOfIrrelevantLESpan` |
| `O(n)`, modules on Proj, graded-module ↦ sheaf | **absent** | |
| Graded modules | **partial** | `Algebra/Module/GradedModule.lean` (`SetLike.GradedSMul`, `DirectSum.Decomposition`), `RingTheory/GradedAlgebra/Homogeneous/Submodule.lean`, `HomogeneousLocalization.lean` (degree 0 of a localisation only).  No category of graded modules, no grading on `Localization.Away f`, no shifts `M(n)` |
| Weighted homogeneous polynomials | **exists** | `RingTheory/MvPolynomial/WeightedHomogeneous.lean` (`IsWeightedHomogeneous`) |
| Noether normalisation | **exists** | `RingTheory/NoetherNormalization.lean` (not graded) |

## 3. Tier 1 — sheaf statements with Mathlib's definitions

Lean text: appendix, first block.  New definitions (all thin wrappers, no proof obligations):
`structureModule X := SheafOfModules.unit X.ringCatSheaf`, `abSheaf M := ⟨M.presheaf, M.isSheaf⟩`,
`cechComplex M U := (cechComplexFunctor U).obj M.presheaf`.

| Name | Says | Does NOT say / degenerate cases |
|---|---|---|
| `CohomologyVanishesOn M i U` | `Sheaf.H' (abSheaf M) i U` is zero: `Ext^i(ℤ[U], M) = 0` in abelian sheaves on `X` | it is cohomology of the underlying abelian sheaf, the standard `H^i(U, M)`; that it agrees with `Ext` in `X.Modules` is not stated |
| `HigherCohomologyVanishes X` | `H^i(X, O_X) = 0` for `i > 0` | true for every affine `X` once `AffineVanishing` is available; says nothing about `H^0` |
| `HigherDirectImagesVanish π M` | `((pushforward π).rightDerived i).obj M` is a zero object for `i > 0` (Hartshorne's definition of `R^iπ_*`, in `O`-modules) | nothing about `π_*M`; for `π` affine it holds for quasi-coherent `M` (not for all `M`) |
| `HigherDirectImagesVanishAffine π M` | `H^i(π⁻¹V, M) = 0` for every affine open `V` of the base | the form that the proofs produce directly |
| `HigherDirectImagesVanishIff` | over an affine base, for qcqs `π`: `R^iπ_*O = 0 ∀ i > 0` ⇔ `H^i(X, O) = 0 ∀ i > 0` | **the reduction asked about is not in Mathlib**; it is a target of package D |
| `CechComparison` | finite open cover, all finite intersections `M`-acyclic ⇒ Čech `H^i` ≅ `H'^i(⊤)` | only `Nonempty (… ≅ …)`, no naturality; finite covers only |
| `AffineVanishing` | `M` quasi-coherent, `U` affine open ⇒ `H^i(U, M) = 0`, `i > 0` | |
| `CechVanishes M U` | Čech cohomology of one cover vanishes in positive degrees | by itself it is a statement about a cover; it means `H^i = 0` only together with the two statements above |
| `PushforwardStructureIso π` | `π.app V` bijective for every open `V` | for a resolution of `Spec R` it holds iff `R` is normal; it is not part of `IsResolution` |
| `HasRationalResolutionO k R 𝒜` | there is a resolution (as in `StatementMSchemeIsoOffVertex`) with `π_*O = O` and `R^iπ_*O = 0`, `i > 0` | the (O) notion of the note; in characteristic `p` weaker than the standard notion unless `R` is CM.  Not vacuous: needs a smooth proper birational `X′`.  For `R = k[x]` it is satisfied by `π = 𝟙` once `AffineVanishing` is there |

Is "Spec R affine, hence `R^iπ_*O = 0 ⇔ H^i(X′, O) = 0`" available?  **No.**  Mathlib has neither
`R^iπ_*` as a notion nor affine vanishing.  The statement `HigherDirectImagesVanishIff` compiles;
its proof is package D (it needs: injective `O`-modules are acyclic as abelian sheaves; `R^iπ_*M`
is the sheafification of `V ↦ H^i(π⁻¹V, M)`; Čech cohomology commutes with localisation of the
base).  Until D exists, the honest Tier 1 conclusion is `HigherDirectImagesVanishAffine`, i.e.
"`H^i(π⁻¹V, O) = 0` for all affine `V`", which is the definition of `R^iπ_*O = 0` used in
practice and is what the Čech argument gives.

## 4. Tier 2 — graded algebra without sheaves, and the bridges

### 4.1 The definition of `[H^j_m(R)]_n`

Mathlib's `localCohomology` has no grading and no Čech description, so graded pieces need a new
definition.  The Spec-level definition is chosen to have **no proof obligations** (a Spec file
cannot contain lemmas): for a domain `R`, homogeneous `x j ∈ 𝒜 (e j)`,
* `cechPiece 𝒜 x e n s` = the additive subgroup of `FractionRing R` generated by the fractions
  `a / (∏ x (s i))^m`, `a ∈ 𝒜 (n + m·Σ e (s i))` — the degree-`n` part of `R[1/∏ x (s i)]`;
* `cechD` = the alternating sum over faces (unordered Čech cochains, values in the fraction field,
  so no restriction maps are needed);
* `LocalCohPieceVanishes 𝒜 x e p n` = every degree-`n` Čech `p`-cocycle is `cechD` of a degree-`n`
  `(p−1)`-cochain.  For `p ≥ 1` this is `[H^{p+1}_m(R)]_n = 0`; for `p = 0` it says that a family
  of fractions that agree is an element of `𝒜 n`, i.e. `[H^1_m(R)]_n = 0` (and `H^0_m(R) = 0` for
  a domain of positive dimension).
* `GradedCM 𝒜 x e D` = `LocalCohPieceVanishes … p n` for all `n` and `p + 1 < D`;
  `AInvariantNeg 𝒜 x e D` = the same for `p = D − 1`, `n ≥ 0`.

What it does and does not say.
* It is the Čech description of local cohomology on the generators `x`, restricted to one degree.
  That this equals Mathlib's `localCohomology` (ungraded: for all `n` together) is the classical
  theorem "local cohomology = Čech cohomology" for Noetherian rings; it is **not** in Mathlib.
  Comparison targets: `GradedCMIffDepth` (appendix; with `Ideal.depth`, package G5) and the full
  comparison with `localCohomology` (package G6).  Until G6 is done this is an explicit gap; the
  theorems of §4.2 do not depend on it.
* It depends on the generators `x`.  Independence (same radical ⇒ same vanishing) is a lemma of
  package G2, not part of the definition.  The statements quantify over all `x` with
  `IsHomogeneousSystem`.
* Only for domains (fraction field).  For a non-domain `FractionRing` is the total ring of
  fractions and the definition is not the right one; every statement assumes `IsDomain`.
* Degenerate inputs: if `J` is empty, every cochain in positive degree is the empty function and
  the statements hold trivially; `IsHomogeneousSystem` then forces `R_+ ⊆ √0 = 0`, i.e. `R = R_0`.
  If some `x j = 0`, the piece is still a subgroup of the fraction field (`z·0 = a` forces
  `a = 0`, any `z`): the closure is everything; the statements about such systems are not the
  intended ones.  `IsHomogeneousSystem` does not exclude `x j = 0`; **add `∀ j, x j ≠ 0`** when
  the Spec file is drafted (noted, not done in the scratch file).
* The proof library (package G1) will define an honest `CochainComplex` for modules, with the
  alternating complex, and prove that its cohomology vanishing is equivalent to the Spec predicate.

### 4.2 Statements

| Name | Says | Does NOT say / degenerate cases |
|---|---|---|
| `HypersurfaceLocalCohomology` | `R = k[x_1..x_N]/(f)` a domain, `f ≠ 0` weighted homogeneous of degree `d > 0`, weights `w i > 0`, `N ≥ 2`, any field: `H^j_m(R) = 0` for `j < N−1`, and `[H^{N−1}_m(R)]_n = 0 ⇔ n > d − Σw`.  So `R` is CM and `a(R) = d − Σ w` | no smoothness hypothesis (none is needed); nothing about `Proj`; no resolution.  The grading `𝒜` is any grading with `x_i ∈ 𝒜 (w i)` (it is then unique) |
| `GradedCMIffDepth` | Čech-CM ⇔ `depth_m R = dim R` with Mathlib's `Ideal.depth` | link with the standard notion at the vertex only; CM of the local ring `R_m` (not in Mathlib) is not mentioned |
| `ResolutionCohomologyIffLocalCohomology` **[T062]** | in `QHSetting`, `R` a domain: there is a resolution with, for each `i > 0`, `H^i(X′, O) = 0 ⇔ [H^{i+1}_m(R)]_n = 0 ∀ n ≥ 0` | an equivalence of vanishing, not an isomorphism `H^i(X′,O) ≅ [H^{i+1}_m(R)]_{≥0}` (that needs the complex of G1 in the statement; planned as a strengthening); about the resolution of the proof only; `H'` on `⊤`, not `R^iπ_*` (package D converts) |
| `…Free` | the same under `FreeOffVertex` (no loop) | does not cover weights with non-trivial stabilisers off the vertex, e.g. `x²+y³+z⁵` |
| `RationalIffCMAndAInvariantNeg` **[T062]** | `dim R = D ≥ 2`: there is a resolution with (CM ∧ `R^iπ_*O = 0 ∀ i>0`) ⇔ (CM ∧ `a(R) < 0`) | "rational" in the sense (B) of the note; it is a corollary of the previous statement and of package D, the CM clause is the same on both sides.  Not the (K) notion (that needs ω, Tier 3).  Normality (`π_*O = O`) is not included: add `IsIntegrallyClosed R` or prove it from CM + `D ≥ 2` + smooth punctured cone (Serre's criterion, not in Mathlib) |
| `HypersurfaceRationalIff` **[T062]** | `N ≥ 3`, `QHSetting`: there is a resolution with `π_*O = O` and (`R^iπ_*O = 0 ∀ i > 0` ⇔ `d < Σ w`) | about the resolution of the proof; `d ≥ Σw` gives "this resolution has `R^{N−2}π_*O ≠ 0`", not "no resolution is rational".  `f ≠ 0`, `d > 0` are needed (for `f = 0` the statement is false).  `π_*O = O` needs normality of the hypersurface (isolated singularity, `N ≥ 3`): provable by the Čech computation `p = 0`, `p = 1` without Serre's criterion |
| `HypersurfaceRationalIffFree` | the same under `FreeOffVertex`, with `H^i(X′, O)` instead of `R^iπ_*` | depends only on A, G, P |
| `MultiCechVanishes 𝒜 x e p n` | the group-graded version of `LocalCohPieceVanishes` for the rings `A` of route C | definition only; the invariant (I5) of package S is stated with it |

### 4.3 How Tier 2 connects to Tier 1

For `S = ⊕_{j≥0} A_{jχ}` and homogeneous `F_j` of positive degree generating `S_+` up to radical:
`Γ(Proj S, D₊(F_σ)) = Away (F_σ)` (Mathlib: `basicOpenIsoAway`, `basicOpen_mul`), which is the
degree-0 part of `A[1/F_σ]`.  So Mathlib's `cechComplex (structureModule (Proj S)) (D₊ ∘ F)` is
the degree-0 algebraic Čech complex (package P1); `AffineVanishing` + `CechComparison` (package A)
turn its cohomology into `H'`; and for `A = R[s]`, `χ = 1` the degree-0 part of `A[1/(x s^{-e})]`
is `R[1/x]_{≥0}`, which gives `⊕_{n≥0}` of the pieces of §4.1 (package P3).

## 5. Tier 3 — ω

What exists: Kähler differentials and exterior powers of modules; a presheaf-of-modules
construction of relative differentials.  What does not: `Ω_{X/k}` and `ω_{X/k}` as
`Scheme.Modules`, any duality.

Statement schema that compiles today: `GRVanishing π ω := HigherDirectImagesVanish π ω`, for an
arbitrary module `ω`.  It becomes a statement about the singularity only with a definition of
`ω_{X′/k}`.

**Definition to build (W1).**  `canonicalModule k X D : X.Modules` := the sheafification of the
presheaf of modules `U ↦ ⋀^D Ω_{Γ(X,U)/k}`, with the comparison lemma: for `U` affine,
`Γ(ω, U) ≅ ⋀^D Ω_{Γ(X,U)/k}`, compatible with restriction (this is what makes the definition
faithful; it follows from `Ω` and `⋀` commuting with localisation).  A characterisation "for each
affine `U` separately `Γ(ω,U) ≅ ⋀^D Ω`" without compatibility is NOT faithful (on `ℙ¹` every
line bundle satisfies it) and must not be used as a Spec.

**Route without Grothendieck duality.**
* Free torus action on smooth `U ⊆ Spec A` with quotient `X′`: `ω_{X′}` is the degree-0 part of
  `⋀^{top} Ω_{A/k}` (graded by `deg da = deg a`), up to the trivial factor `det(Lie T)^∨` (W2).
  So `H^i(X′, ω)` is again a degree-0 Čech cohomology of a graded module.
* `FreeOffVertex` case: `H^i(X′, ω_{X′}) = [H^{i+1}_m(K_R)]_{>0}`, `K_R = ⊕_n H^0(P, ω_P(n))`.
* Hypersurface: on the punctured cone `⋀^{N−1}Ω_{R/k}` is free on the residue form
  `η = (−1)^{i} dx_1 ∧ … \widehat{dx_i} … ∧ dx_N / ∂_i f` of degree `Σw − d`, so `K_R = R(d − Σw)`
  and `[H^{i+1}_m(K_R)]_{>0} = [H^{i+1}_m(R)]_{> d−Σw} = 0` by `HypersurfaceLocalCohomology`.
  **So the algebraic content of (b) for hypersurfaces is already contained in Tier 2**; Tier 3 for
  hypersurfaces is the identification of `ω_{X′}` (W1–W3), no duality.
* General `R` (not CM, or CM without an explicit `K_R`): the formula
  `R^iπ_*ω ≅ ([H^{D−i}_m(R)]_{<0})^∨` needs a duality.  The note uses Grothendieck duality for `π`
  and graded local duality.  Plan (W4): replace both by **graded duality over a Noether
  normalisation** `P = k[y_1..y_D] ⊆ R` (homogeneous system of parameters): `K_R := Ext^0`/`Hom_P(R,
  P(−Σ deg y))` for CM `R` (in general `Ext^c` over a polynomial ring surjecting onto `R`),
  `[H^j_m(M)]_n^∨ ≅ [Ext^{D−j}_P(M, P(−Σ))]_{−n}` to be derived from the Čech computation for `P` (G3)
  and finite free resolutions, and the identification `K_R^~ = ω` on the smooth locus (trace for
  the finite map to `P`).  This is algebra over polynomial rings; it needs no derived categories
  of sheaves.  **[T062]** should say whether the route C argument can be put in this form.

## 6. What the loop needs: invariant (I5)  **[T062]**

To prove any Tier 2 bridge beyond `FreeOffVertex`, the existence proof must carry cohomological
information through `RouteCStepInv`.  Proposal (to be confirmed against the T062 note):

* (I5) for a datum `(A, 𝒜, x, d, G, Λ, χ, θ)`: for every `p ≥ 1`, the degree-0 Čech cohomology of
  `A` on a (any) finite set of homogeneous generators of `⊕_{j>0} A_{jχ}` up to radical
  (`MultiCechVanishes … p 0`) vanishes iff `∀ n ≥ 0, LocalCohPieceVanishes 𝒜_R x_R e_R p n`.
* Start (`RouteCStart`, `B = R[s]`): (I5) is package P3.
* Step (`IsStep`, `A″ = A[a t^{ω(a)}, t^{−r}]`): the claim is that the degree-0 Čech cohomology of
  `A″` on its semistable generators equals that of `A`.  Geometrically: a weighted blow-up of a
  smooth centre in a smooth space has `Rb_*O = O`, and invariants under a diagonalisable group are
  exact.  Proof plan in Čech terms: (1) monomial model (`MonomialWeightedRees`): explicit
  computation with multigraded pieces of a polynomial ring (reuses G3); (2) étale/flat base change
  of Čech cohomology along `WeightedReesEtaleOverMonomial`; (3) local-to-global by the general
  `CechComparison` for a cover whose members are preimages of charts (acyclic, not affine) — this
  is why package A proves Leray for acyclic covers, not only affine ones.
* End: `RouteCModel` is replaced by a new structure-valued conclusion (new name, e.g.
  `RouteCModelCoh`) that also carries the cohomological clause; `RouteCLoop`/`RouteCEnd` are
  redone for it by the same induction (the existing proofs are reused, not edited in place).

Whether (1)–(3) is the argument T062 arrives at is not known.  If T062 uses the stack-theoretic
results of the earlier note (BLS Lemma 4.5, Example 4.6), package S has to formalise their
content in the torus-quotient setting, which is the same computation in different words.

## 7. Work packages

Each package = a set of proof modules under `QHKernels/Rat/…`, one Spec file, lines in targets.txt.
"∥" = can run in parallel with everything not listed under "needs".

| WP | Content | Spec file / main targets | Needs | Lines | Risk |
|---|---|---|---|---|---|
| **A1** | Čech resolution by free sheaves is exact (extra degeneracy); Čech cohomology of an injective abelian sheaf vanishes; `H' F 0 U ≅ F(U)`; `H' F n ⊤ ≅ H F n` | `Spec/RatCech.lean`: `CechInjectiveVanishes` | ∥ | 900–1,500 | medium (Mathlib's `Ext`/`H'` API is new) |
| **A2** | long exact sequence of Čech cohomology for a short sequence exact on all finite intersections | same | ∥ | 400–600 | low |
| **A3** | Leray: `CechComparison` (dimension shifting with A1, A2) | `CechComparison` | A1, A2 | 800–1,200 | medium |
| **A4** | Cartan's criterion: a basis stable under finite intersection on which Čech cohomology of finite covers vanishes ⇒ `H'` vanishes on the basis | `CartanCriterion` | A1, A2 | 800–1,200 | medium |
| **A5** | algebra: for `g_1..g_r` generating the unit ideal of `B`, the Čech complex of localisations of a `B`-module is exact | `LocalizationCechExact` | ∥ | 500–800 | low |
| **A6** | `AffineVanishing` (A4 + A5 + `tilde`, `isQuasicoherent_iff_isIso_fromTildeΓ`, `restrict`) | `AffineVanishing` | A4, A5 | 600–1,000 | medium |
| **D** | `HigherDirectImagesVanishIff`: injective `O`-modules are flasque (extension by zero `j_!`), flasque ⇒ `H'`-acyclic; `R^iπ_*M` = sheafification of `V ↦ H^i(π⁻¹V, M)`; Čech cohomology localises on an affine base | `HigherDirectImagesVanishIff`, `HigherDirectImagesVanishOfAffine` | A3, A6 | 1,500–2,500 | medium–high |
| **G1** | algebraic Čech complex of a graded module on homogeneous elements as a `CochainComplex`; graded pieces; alternating vs unordered; equivalence with the Spec predicates; long exact sequence | `Spec/RatGraded.lean`: definitions of §4.1, `LocalCohPieceVanishesIff…` | ∥ | 1,000–1,400 | low–medium |
| **G2** | independence of generators with the same radical; behaviour under Veronese / finite extensions as needed | `LocalCohPieceIndep` | G1 | 500–800 | low |
| **G3** | polynomial ring with weights: `H^j_m = 0` for `j < N`; `[H^N_m]_n` has the basis of monomials with all exponents `< 0`; multigraded version (used by S) | `PolynomialLocalCohomology` | G1 | 1,000–1,500 | low |
| **G4** | `HypersurfaceLocalCohomology` (sequence `0 → P(−d) → P → R → 0`) | `HypersurfaceLocalCohomology` | G1, G3 | 500–800 | low |
| **G5** | `GradedCMIffDepth` (regular sequences, Mathlib `depth_eq_sSup_length_isRegular`) | `GradedCMIffDepth` | G1, G2 | 900–1,400 | medium |
| **G6** | comparison with Mathlib's `localCohomology` (ungraded, Noetherian) | `CechIsoLocalCohomology` | G1 | 2,000–3,500 | medium–high; optional link, no other WP needs it |
| **P1** | `cechComplex (structureModule (Proj S)) (D₊ ∘ F)` ≅ degree-0 algebraic Čech complex | `Spec/RatProj.lean`: `ProjCechIsoAlgebraic` | G1 | 700–1,100 | medium (Mathlib `cechComplexFunctor` API) |
| **P2** | `H'^i(Proj S, O)` ≅ degree-0 algebraic Čech cohomology | `ProjCohomologyIsoCech` | P1, A3, A6 | 200–400 | low |
| **P3** | `R[s]`/`reesSub`: degree-0 Čech of the start datum = `⊕_{n≥0}` pieces of `R`; `…IffLocalCohomologyFree`; `HypersurfaceRationalIffFree` | the two `…Free` statements | P2, G4 | 900–1,400 | low–medium |
| **S** | invariant (I5): monomial model, flat base change of Čech cohomology, step invariance, new loop/end (`RouteCModelCoh`); the general bridges of §4.2 | `Spec/RatLoop.lean`; `ResolutionCohomologyIffLocalCohomology`, `RationalIffCMAndAInvariantNeg`, `HypersurfaceRationalIff` | **[T062]**, A3, G3, P2, (D for the `R^iπ_*` form) | 5,000–9,000 | **high** |
| **W1** | `canonicalModule` and its affine sections | `Spec/RatOmega.lean`: `CanonicalModuleAffine` | ∥ | 1,500–2,500 | medium–high (sheafification of presheaves of modules, semilinear exterior powers) |
| **W2** | ω of a free torus quotient = degree-0 part of `⋀^{top}Ω_A`; residue generator for hypersurfaces | `CanonicalOfFreeQuotient`, `HypersurfaceCanonical` | W1, P1 | 2,000–3,500 | high |
| **W3** | `GRVanishing` for hypersurfaces: free case, then through the steps (behaviour of ω in a step = discrepancy computation on the monomial model) | `HypersurfaceGRVanishingFree`, `HypersurfaceGRVanishing` | W2, G4, A6; S for the general case | 500–800 + 3,000–5,000 | high |
| **W4** | graded duality over a Noether normalisation; `K_R`; `R^iπ_*ω` formula; (K) ⇔ (B) | `GradedLocalDuality`, `GRVanishingIff`, `RationalKIffCMAndAInvariantNeg` | G1–G3, W2, S | 8,000–12,000 | **high** |

Parallel start (no dependencies): **A1, A2, A5, G1, W1**.  Second wave: A3, A4, G2, G3, P1.
Third: A6, G4, G5, P2.  Fourth: P3, D.  Then S (after [T062]), W2, W3, W4.

Reuse from the repository.
* `RouteC/M2Main.lean` (`reesSub`, `reesZeroHom`, `statementMSchemeFree_of_pos`): the explicit
  `X′ = Proj (rayGrading (reesSub 𝒜) 1)` for P3.  The construction has to be exposed as a named
  definition (today it is inside an existence proof).
* `RouteC/Ray.lean`, `Spec/RouteCRay.lean` (`rayGrading`, `IsRaySubring`): degree-0 parts along a ray.
* `RouteC/M2Proj.lean` (`affineOpenCoverOfIrrelevantLERadical`, `iSup_basicOpen_eq_top_of_le_radical`):
  the cover of `Proj` by `D₊(F_j)` when the `F_j` generate up to radical — the cover of P1.
* `RouteC/M5Bridge.lean`, `ReesMonomial.lean`, `ReesCoords.lean`, `ReesDescent.lean`
  (`MonomialWeightedRees`, `WeightedReesEtaleOverMonomial`, `HomogeneousEtaleCoordinates`): the
  monomial model and the étale comparison for S and W3.
* `RouteC/Free.lean` (`exists_homogeneous_prime_of_basis`), `M5Lattice.lean`: unchanged.
* `Examples/A1*.lean`: the `A_1` cone (`d = 2 < Σw`) as the first test instance of P3/G4.

## 8. Risks

1. **[T062] is not written.**  The formula `R^iπ_*O_{X′} ≅ [H^{i+1}_m(R)]_{≥0}` is argued in the
   notes for Bergh's resolution through stacks.  For the route C `X′` it is expected (same
   weighted blow-up at the start, steps with smooth centres), but no paper proof existed when this
   plan was written.  Packages A, G, P and W1 do not depend on it.
2. **The loop is existential.**  Package S restates the loop and redoes its proof with a stronger
   conclusion.  If the step comparison needs an actual morphism `Proj S″ → Proj S` and its
   properties, that is new geometry in the formalisation (none of M3–M5 constructs it); the Čech
   formulation of §6 is designed to avoid it, and it is untested.
3. **Mathlib API youth.**  `Sheaf.H'`, `cechComplexFunctor` (2026) and `Scheme.Modules` are recent
   and have almost no lemmas; `H'` is defined through `Ext` in a category with `HasExt` chosen by
   instance.  A1 may cost more than estimated.  Fallback inside A: prove the comparison for
   `Functor.rightDerived` of global sections and connect to `Ext` once.
4. **Faithfulness of the Čech-form definitions.**  `LocalCohPieceVanishes` is linked to standard
   notions only through G5 (depth) and G6 (Mathlib's `localCohomology`).  If G6 is not done, the
   words "local cohomology" in the Tier 2 statements rest on a classical theorem that is not
   formalised; the statement `HypersurfaceRationalIff` does not mention local cohomology and is
   not affected.
5. **"Rational" has several definitions.**  (O), (B), (K) of the note.  Tier 2 targets (O) and (B)
   statements.  (K) and the equivalence (K) ⇔ (B) are W4.  Pseudo-rationality and independence of
   the resolution are not addressed.
6. **Normality.**  `π_*O = O` needs `R` normal; Serre's criterion is not in Mathlib.  For
   hypersurfaces the Čech computation gives it directly; in general it is an extra hypothesis
   (`IsIntegrallyClosed R`) or an additional lemma (depth ≥ 2 + smooth punctured cone ⇒ sections
   extend), which is the `p = 0, 1` part of the same Čech computation.
7. **ω.**  No sheaf of differentials on schemes in Mathlib.  W1 is foundational work with
   semilinear maps and sheafification of presheaves of modules; W2 needs the comparison of `Ω` for
   a torus quotient.  The hypersurface statement (b) is realistic after W1–W3; the general
   statement (b) depends on W4, whose paper argument in the duality-free form of §5 does not exist.
8. **Size.**  33,000–54,000 lines in total against 7,558 lines of RouteC proofs so far.  In one
   run the realistic deliverables are the first two waves of §7 and possibly `…Free` statements;
   this is an estimate of effort, not a limit on what is to be built.

## 9. Recommended order

1. Draft `Spec/RatGraded.lean` (definitions of §4.1 with `x j ≠ 0` added,
   `HypersurfaceLocalCohomology`, `GradedCMIffDepth`) and `Spec/RatCech.lean` (Tier 1), from the
   appendix.  Report them as agent-drafted, unreviewed.
2. G1 → G3 → G4 and, in parallel, A1/A2/A5 → A3/A4 → A6; W1 in parallel if an agent is free.
3. P1 → P2 → P3: `HypersurfaceRationalIffFree`, first test on the `A_1` cone.
4. Read the T062 note; confirm or replace §6; then S and D: the general Tier 2 bridges.
5. W2 → W3 (hypersurface ω), then W4.

## Appendix: Lean text of the statements (compiles against the pinned Mathlib)

Scratch file of this task (not in the repository):
`/private/tmp/claude-501/s/504680147326/scratchpad/ratplan/All.lean`.  Reproduced here because the
scratch directory is not durable.  In a Spec file the header becomes `module` / `public import …`
and `import Mathlib` is replaced by the specific imports.

```lean
import Mathlib
import QHKernels.Spec.StatementM
import QHKernels.Spec.RouteCM2
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace QHKernels.Spec


/-- The structure sheaf as an `X.Modules`. -/
noncomputable def structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The abelian sheaf underlying an `O_X`-module, on the site of opens of `X`. -/
noncomputable def abSheaf {X : Scheme.{u}} (M : X.Modules) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩

/-- `H^i(U, M) = 0` (Mathlib's `Sheaf.H'`: Ext from the free abelian sheaf on `U`). -/
def CohomologyVanishesOn {X : Scheme.{u}} (M : X.Modules) (i : ℕ) (U : X.Opens) : Prop :=
  Limits.IsZero (Sheaf.H'.{u} (abSheaf M) i U)

/-- (T1-a) `H^i(X, O_X) = 0` for all `i > 0`. -/
def HigherCohomologyVanishes (X : Scheme.{u}) : Prop :=
  ∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X) i ⊤

/-- (T1-b) `R^i π_* O_X = 0` for `i > 0`, in the form "over every affine open of the base". -/
def HigherDirectImagesVanishAffine {X Y : Scheme.{u}} (π : X ⟶ Y) (M : X.Modules) : Prop :=
  ∀ i : ℕ, 0 < i → ∀ V : Y.Opens, IsAffineOpen V → CohomologyVanishesOn M i (π ⁻¹ᵁ V)

/-- (T1-c) `R^i π_* M = 0` for `i > 0`, as right derived functors of
`Scheme.Modules.pushforward` (Hartshorne's definition, in `O`-modules). -/
def HigherDirectImagesVanish {X Y : Scheme.{u}} (π : X ⟶ Y) (M : X.Modules) : Prop :=
  ∀ i : ℕ, 0 < i → Limits.IsZero (((Scheme.Modules.pushforward π).rightDerived i).obj M)

/-- (T1-d) the reduction over an affine base (target of WP-D). -/
def HigherDirectImagesVanishIff : Prop :=
  ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (π : X ⟶ Spec R), QuasiCompact π → QuasiSeparated π →
    (HigherDirectImagesVanish π (structureModule X) ↔ HigherCohomologyVanishes X)

/-- `π_* O_X = O_Y`. -/
def PushforwardStructureIso {X Y : Scheme.{u}} (π : X ⟶ Y) : Prop :=
  ∀ V : Y.Opens, Function.Bijective (π.app V)

/-- Čech cochains: Mathlib's Čech complex of the structure presheaf for a family of opens. -/
noncomputable def cechComplex {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  (cechComplexFunctor U).obj M.presheaf

/-- (T1-e) Čech form of the vanishing, for one cover. -/
def CechVanishes {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) : Prop :=
  ∀ i : ℕ, 0 < i → Limits.IsZero ((cechComplex M U).homology i)

/-- (T1-f) Leray: Čech = derived for a finite cover with acyclic finite intersections. -/
def CechComparison : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (ι : Type u) [Finite ι] (U : ι → X.Opens), (⨆ i, U i) = ⊤ →
    (∀ (s : Finset ι), s.Nonempty → ∀ i : ℕ, 0 < i → CohomologyVanishesOn M i (s.inf U)) →
    ∀ i : ℕ, Nonempty ((cechComplex M U).homology i ≅ Sheaf.H'.{u} (abSheaf M) i ⊤)

/-- (T1-g) Serre vanishing for quasi-coherent modules on affine opens. -/
def AffineVanishing : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), M.IsQuasicoherent → ∀ U : X.Opens, IsAffineOpen U →
    ∀ i : ℕ, 0 < i → CohomologyVanishesOn M i U

/-- (T1-h) the statement asked for, O-version: the resolution of `StatementMSchemeIsoOffVertex`
can be chosen and then (vanishing of higher direct images ⇔ …) is added in Tier 2. -/
def HasRationalResolutionO (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)),
    Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧ IsProper π ∧
    Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧ IsIso (π ∣_ puncturedSpec 𝒜) ∧
    PushforwardStructureIso π ∧ HigherDirectImagesVanish π (structureModule X')



section Cech
variable {R : Type u} [CommRing R] {τ : Type*} [SetLike τ R] (𝒜 : ℕ → τ)
  {J : Type} [Fintype J] (x : J → R) (e : J → ℕ)

/-- Degree-`n` part of the localisation `R[1/∏_{i} x (s i)]`, as a subgroup of the fraction
field (so `R` should be a domain): fractions `a / (∏ x (s i))^m` with `a ∈ 𝒜 j`,
`j = n + m * Σ e (s i)`. -/
def cechPiece (n : ℤ) {p : ℕ} (s : Fin p → J) : AddSubgroup (FractionRing R) :=
  AddSubgroup.closure {z | ∃ (m j : ℕ) (a : R), a ∈ 𝒜 j ∧ (j : ℤ) = n + m * ∑ i, (e (s i) : ℤ) ∧
    z * algebraMap R (FractionRing R) ((∏ i, x (s i)) ^ m) = algebraMap R (FractionRing R) a}

/-- The Čech differential on (unordered) cochains with values in the fraction field. -/
def cechD {p : ℕ} (c : (Fin p → J) → FractionRing R) : (Fin (p + 1) → J) → FractionRing R :=
  fun t => ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • c (t ∘ i.succAbove)

/-- `[H^{p+1}_m(R)]_n = 0`, in Čech form on the homogeneous elements `x j ∈ 𝒜 (e j)`:
every degree-`n` Čech `p`-cocycle is the differential of a degree-`n` `(p-1)`-cochain
(for `p = 0`: is the image of an element of `𝒜 n`). -/
def LocalCohPieceVanishes (p : ℕ) (n : ℤ) : Prop :=
  ∀ c : (Fin (p + 1) → J) → FractionRing R, (∀ s, c s ∈ cechPiece 𝒜 x e n s) → cechD c = 0 →
    ∃ b : (Fin p → J) → FractionRing R, (∀ s, b s ∈ cechPiece 𝒜 x e n s) ∧ cechD b = c

/-- `x` is a system of homogeneous generators of positive degrees of the irrelevant ideal
(up to radical). -/
def IsHomogeneousSystem [AddSubgroupClass τ R] [GradedRing 𝒜] : Prop :=
  (∀ j, x j ∈ 𝒜 (e j)) ∧ (∀ j, 0 < e j) ∧
  (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range x)).radical

/-- Cohen–Macaulay at the vertex, Čech form: `H^j_m(R) = 0` for `1 ≤ j < D`. -/
def GradedCM (D : ℕ) : Prop := ∀ p : ℕ, p + 1 < D → ∀ n : ℤ, LocalCohPieceVanishes 𝒜 x e p n

/-- `a(R) < 0`: `[H^D_m(R)]_n = 0` for `n ≥ 0`. -/
def AInvariantNeg (D : ℕ) : Prop := ∀ n : ℤ, 0 ≤ n → LocalCohPieceVanishes 𝒜 x e (D - 1) n
end Cech

/-- (T2-link) comparison of the Čech form with Mathlib's depth. -/
def GradedCMIffDepth : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (J : Type) [Fintype J] (x : J → R) (e : J → ℕ)
    (D : ℕ), Algebra.FiniteType k R → IsHomogeneousSystem 𝒜 x e → ringKrullDim R = D → 0 < D →
    (GradedCM 𝒜 x e D ↔
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal.depth (ModuleCat.of R R) = D)

/-- (T2-a) the hypersurface computation; no geometry.  `N` variables of weights `w i > 0`,
`f` weighted homogeneous of degree `d`, `R = k[x]/(f)` a domain, graded by `𝒜` with
`x i ∈ 𝒜 (w i)`.  Then `H^j_m(R) = 0` for `j < N - 1` and `[H^{N-1}_m(R)]_n = 0 ⇔ n > d - Σ w`. -/
def HypersurfaceLocalCohomology : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    (∀ i, 0 < w i) → MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 2 ≤ N →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      (∀ p : ℕ, p + 2 < N → ∀ n : ℤ, LocalCohPieceVanishes 𝒜
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w p n) ∧
      (∀ n : ℤ, LocalCohPieceVanishes 𝒜
        (fun i => Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i)) w (N - 2) n ↔
          (d : ℤ) - ∑ i, (w i : ℤ) < n)


/-- A resolution in the sense of `StatementMSchemeIsoOffVertex`. -/
def IsResolution {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] {X' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of R)) : Prop :=
  Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧ IsProper π ∧
  Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧ IsIso (π ∣_ puncturedSpec 𝒜)

/-- (T2-b) main bridge: there is a resolution whose `H^i(X', O)` vanishes exactly when
`[H^{i+1}_m(R)]_{≥0}` does. -/
def ResolutionCohomologyIffLocalCohomology : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (J : Type) [Fintype J] (x : J → R) (e : J → ℕ),
    QHSetting k R 𝒜 → IsHomogeneousSystem 𝒜 x e →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)), IsResolution 𝒜 π ∧
      ∀ i : ℕ, 0 < i → (CohomologyVanishesOn (structureModule X') i ⊤ ↔
        ∀ n : ℤ, 0 ≤ n → LocalCohPieceVanishes 𝒜 x e i n)

/-- (T2-c) rationality in the sense (B) (Cohen–Macaulay and `Rπ_*O = O`) ⇔ CM and `a(R) < 0`. -/
def RationalIffCMAndAInvariantNeg : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (J : Type) [Fintype J] (x : J → R) (e : J → ℕ)
    (D : ℕ), QHSetting k R 𝒜 → IsHomogeneousSystem 𝒜 x e → ringKrullDim R = D → 2 ≤ D →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)), IsResolution 𝒜 π ∧
      ((GradedCM 𝒜 x e D ∧ HigherDirectImagesVanish π (structureModule X')) ↔
        (GradedCM 𝒜 x e D ∧ AInvariantNeg 𝒜 x e D))

/-- (T2-d) hypersurfaces: rational ⇔ `d < Σ w`, any characteristic. -/
def HypersurfaceRationalIff : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    (∀ i, 0 < w i) → MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 3 ≤ N →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜 →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))),
        IsResolution 𝒜 π ∧ PushforwardStructureIso π ∧
        (HigherDirectImagesVanish π (structureModule X') ↔ d < ∑ i, w i)

/-- (T3, schema) Grauert–Riemenschneider vanishing for a module `ω` on `X'`.  The definition of
the canonical module `ω_{X'/k}` is NOT in Mathlib; see the plan (WP-W). -/
def GRVanishing {X Y : Scheme.{u}} (π : X ⟶ Y) (ω : X.Modules) : Prop :=
  HigherDirectImagesVanish π ω

/-- (T2-b, free case) as `ResolutionCohomologyIffLocalCohomology`, under `FreeOffVertex`
(there `X' = Proj R^♮`, no loop). -/
def ResolutionCohomologyIffLocalCohomologyFree : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (J : Type) [Fintype J] (x : J → R) (e : J → ℕ),
    QHSetting k R 𝒜 → FreeOffVertex 𝒜 → IsHomogeneousSystem 𝒜 x e →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of R)), IsResolution 𝒜 π ∧
      ∀ i : ℕ, 0 < i → (CohomologyVanishesOn (structureModule X') i ⊤ ↔
        ∀ n : ℤ, 0 ≤ n → LocalCohPieceVanishes 𝒜 x e i n)

/-- (T2-d, free case). -/
def HypersurfaceRationalIffFree : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (w : Fin N → ℕ) (d : ℕ) (f : MvPolynomial (Fin N) k),
    (∀ i, 0 < w i) → MvPolynomial.IsWeightedHomogeneous w f d → f ≠ 0 → 0 < d → 3 ≤ N →
    ∀ [IsDomain (MvPolynomial (Fin N) k ⧸ Ideal.span {f})]
      (𝒜 : ℕ → Submodule k (MvPolynomial (Fin N) k ⧸ Ideal.span {f})) [GradedAlgebra 𝒜],
      (∀ i, Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X i) ∈ 𝒜 (w i)) →
      QHSetting k (MvPolynomial (Fin N) k ⧸ Ideal.span {f}) 𝒜 → FreeOffVertex 𝒜 →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) k ⧸ Ideal.span {f}))),
        IsResolution 𝒜 π ∧
        ((∀ i : ℕ, 0 < i → CohomologyVanishesOn (structureModule X') i ⊤) ↔ d < ∑ i, w i)

section MultiCech
variable {A : Type u} [CommRing A] {τ : Type*} [SetLike τ A] {ι : Type*} [AddCommGroup ι]
  (𝒜 : ι → τ) {J : Type} [Fintype J] (x : J → A) (e : J → ι)

/-- Group-graded version of `cechPiece` (for the rings `A` of route C, graded by `ι ≅ ℤ^r`). -/
def cechPieceG (n : ι) {p : ℕ} (s : Fin p → J) : AddSubgroup (FractionRing A) :=
  AddSubgroup.closure {z | ∃ (m : ℕ) (a : A), a ∈ 𝒜 (n + m • ∑ i, e (s i)) ∧
    z * algebraMap A (FractionRing A) ((∏ i, x (s i)) ^ m) = algebraMap A (FractionRing A) a}

/-- Degree-`n` Čech cohomology of `A` on the elements `x j ∈ 𝒜 (e j)` vanishes in Čech degree `p`.
For `n = 0`, `p ≥ 1` and `x` generating `⊕_{j>0} A_{jχ}` up to radical this is
`H^p(Proj ⊕_j A_{jχ}, O) = 0`. -/
def MultiCechVanishes (p : ℕ) (n : ι) : Prop :=
  ∀ c : (Fin (p + 1) → J) → FractionRing A, (∀ s, c s ∈ cechPieceG 𝒜 x e n s) → cechD c = 0 →
    ∃ b : (Fin p → J) → FractionRing A, (∀ s, b s ∈ cechPieceG 𝒜 x e n s) ∧ cechD b = c
end MultiCech

end QHKernels.Spec
```
