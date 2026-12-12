module

public import QHKernels.Spec.StatementM
public import QHKernels.Spec.RationalO
public import QHKernels.Spec.GeneralOmega
public import QHKernels.Spec.OmegaDuality
public import QHKernels.Spec.OmegaDualityCI
public import QHKernels.Spec.RationalOmega

/-!
# Start here: the headline statements

This file contains no definitions.  It imports the statement files of the headline results and
lists them, so that a reader knows which seven propositions to read first.  Each one is a
`def … : Prop` in the namespace `QHKernels.Spec`; its proof is the theorem paired with it in
`lean/targets.txt` (checked by `lean/scripts/verify.sh`: same type, standard axioms only, kernel
replay).  Status: drafted by AI, statements not yet reviewed by a human.

Setting: `k` a field of any characteristic, `R` a finitely generated `ℕ`-graded `k`-domain with
`R₀ = k` whose punctured spectrum is smooth over `k`, `X′ → Spec R` the resolution constructed in
`QHKernels/Resolution/` ("route C").  Paper: `paper/main.tex`.

| Lean name | defined at | meaning in one line | paper |
|---|---|---|---|
| `StatementMSchemeIsoOffVertex` | `Spec/StatementM.lean:77` | a smooth `X′` with a proper birational `X′ → Spec R`, an isomorphism off the vertex, exists | Thm A |
| `RouteCTheoremO` | `Spec/RationalO.lean:174` | `H^{i+1}(X′, 𝒪) = 0` iff the graded Čech complex of `R` is exact in degrees `n ≥ 0` at `H^{i+2}_𝔪` | Thm B |
| `RouteCTheoremOmega` | `Spec/GeneralOmega.lean:105` | the same for `ω = ⋀^D Ω_{X′/k}` and `⋀^D Ω_{R/k}` in degrees `n > 0` | Thm C |
| `OmegaCechDuality` | `Spec/OmegaDuality.lean:77` | with `ρ : ⋀^D Ω_{R/k} → R` of shift `a` generating top forms off the vertex, the `ω` condition in degree `n` is the `R` condition in degree `n + a` | Thm D |
| `CMGorensteinTypeRational` | `Spec/OmegaDuality.lean:128` | Cohen–Macaulay type with `a = a(R)`: `H^{i>0}(X′, ω) = 0` (Grauert–Riemenschneider type), and `H^{i>0}(X′, 𝒪) = 0` iff `a < 0` | Cor E |
| `CompleteIntersectionRationalBoth` | `Spec/OmegaDualityCI.lean:198` | weighted homogeneous complete intersections (`c + 2 ≤ N`): one `X′` with `H^{i>0}(X′, 𝒪) = 0` iff `Σ d_j < Σ w_i`, and `H^{i>0}(X′, ω) = 0` always | Thm F |
| `HypersurfaceRationalBoth` | `Spec/RationalOmega.lean:362` | hypersurfaces (`N ≥ 3`, every `x_i ≠ 0` in `R`): one `X′` with `H^{i>0}(X′, 𝒪) = 0` iff `d < Σ w_i`, and `H^{i>0}(X′, ω) = 0` always | Cor 7.4 |

Read with each of them: the definitions they use (same file, or the files it imports; the
constructions behind `ω` are in `Spec/OmegaDefs.lean`), the docstring above the `def`, and
`paper/main.tex`, Appendix "Correspondence between the paper and the Lean development", for the precise hypotheses.

What these statements do NOT say: they are about the particular `X′` constructed here (in an
existential form or "for every `X′` produced by the construction"); independence of the choice of
resolution is cited from the literature, not formalised.  See `lean/README.md`, "What is not
stated", and `lean/ARCHITECTURE.md` for how the library is organised.
-/
