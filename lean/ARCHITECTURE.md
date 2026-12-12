# Architecture of the Lean library

## Layers

```
Mathlib
  └─ Spec layer      QHKernels/Spec.lean, QHKernels/Spec/*.lean   what is claimed (def X : Prop) + the definitions it needs
       └─ proofs     QHKernels/<unit>/*.lean                      how it is proved (theorems)
            └─ Witness  QHKernels/Witness/*.lean                  that the hypotheses can be met (concrete objects)
lean/targets.txt    theorem ↔ statement pairs     lean/witnesses.txt   witness ↔ statement pairs
lean/scripts/verify.sh   the gate that checks both lists, the axioms, and replays every module
```

## Dependency rule

* A Spec file imports only Mathlib and other Spec files (`verify.sh` reports any other import, and
  `--strict` fails on it).  So the claims can be read without reading a single proof.
* Spec files contain no `theorem`/`lemma`.  A construction whose fields need proofs (for instance a
  presheaf of modules, whose restriction maps must be functorial) is still a definition and lives in
  the Spec layer (`Spec/OmegaDefs.lean`); reviewing a Spec file includes reviewing such definitions.
* Proof files may import anything in the library; they never change a statement.  A theorem counts
  only through its line in `targets.txt`, where the gate checks that its type is exactly the Spec
  proposition.

## Folders = mathematical units

| unit | folder | paper |
|---|---|---|
| construction of the resolution `X′` | `Resolution/` | Thm A |
| structure sheaf (`𝒪` side) | `StructureSheaf/` | Thm B |
| top forms (`ω` side) | `TopForms/{Hypersurface,ProjStart,StepRoot,StepFine,Chain,General}/` | Thm C |
| bridge `ω ↔ R`, Gorenstein / Cohen–Macaulay type | `Bridge/` | Thm D, Cor E, Thm F (combined) |
| complete intersections, `𝒪` side | `CompleteIntersection/` | Thm F |
| shared tools (sheaf cohomology, Čech, `Proj`, graded local cohomology, differentials) | `Foundations/` | §2–4 |
| examples, tests, independent recomputation | `Examples/{Basic,Rational,Tests,Independent}/` | §8 |
| rational singularities with SOME resolution; converse under the explicit hypothesis `ResolutionIndependenceCR` (`…_assuming_CR`, not targets) | `Rationality/` | §1 remarks |
| non-vacuity witnesses | `Witness/` | — |
| earlier results not used by the headline theorems | `Early/` | — |

Namespaces keep their historical names (e.g. `QHKernels.RouteC` in `Resolution/`,
`QHKernels.RationalOmega5` in `TopForms/StepFine/`) so that the names in `targets.txt` and
`witnesses.txt`, which may only grow, stay valid.

## Checking a headline claim in three steps

1. Open `QHKernels/Spec/Main.lean`; pick a statement, e.g. `HypersurfaceRationalBoth`, and go to the
   file:line given there.  Read the `def` and the definitions it uses (all in the Spec layer or
   Mathlib).
2. Find its line in `targets.txt` (`… QHKernels.Spec.HypersurfaceRationalBoth`) and its witness in
   `witnesses.txt`: the witness shows a concrete ring meeting every hypothesis.
3. Run `sh scripts/verify.sh` (see `README.md`): it builds everything, checks that each target has
   exactly the stated type and only the standard axioms, replays all modules with `leanchecker`,
   and checks the witnesses.  The last line is `DRAFT PASS` or `FAIL`.
