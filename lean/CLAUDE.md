# Rules for work in lean/

Read lean/ROADMAP.md, lean/TASKS.md and the last 3 entries of lean/JOURNAL.md before doing anything.
The paper arguments behind the tasks (unreviewed) are in docs/notes-ja/proof-gaps-2026-12-06.md.

## What "verified" means
Only this: `sh lean/scripts/verify.sh --strict` exits 0 in CI on main.  A local draft pass is
"draft".  Never write "proved", "verified" or "検証済み" for anything else.

## Files and who may change them
| Path | Who |
|---|---|
| `QHKernels/Spec.lean`, `QHKernels/Spec/**` not listed in spec.lock | agents may draft; every change is reported in the PR description |
| spec files listed in `spec.lock` | **human only** |
| `spec.lock`, `scripts/verify.sh`, `.github/workflows/**`, `lean/CLAUDE.md`, `.claude/agents/**` | **human only** |
| everything else under `QHKernels/` (proofs) | agents |
| `targets.txt` | agents may add lines; never remove or change one |
| `TASKS.md`, `JOURNAL.md`, `SURVEY.md` | agents (append; do not rewrite history) |

## Forbidden
* `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, metaprogramming
  (`elab`, `macro`, `run_cmd`, `Lean.Elab`) in proof files.
* Weakening a statement, adding hypotheses, or proving a differently named statement instead.
  A theorem counts only via its line in targets.txt (`example : Spec.X := thm` is checked).
* Assuming Bergh, Keel–Mori or any cited theorem as an axiom or hidden hypothesis.  Conditional
  theorems follow the `_assuming_…` rule in ROADMAP.md.
* Editing a human-only file.  If one is wrong, stop and write `needs-human(...)` in TASKS.md.
* `lake update` (the Mathlib commit is pinned; bumping it is a human decision).

## If stuck
A statement that looks false or unprovable is a finding, not an obstacle: record the
counterexample or the reason in JOURNAL.md, mark the task `blocked(...)`, take the next task.
Three failed attempts on one proof in one run: stop, record what was tried.

## Finishing a run
1. `sh lean/scripts/verify.sh` (draft mode) and paste its last line into JOURNAL.md, pass or fail.
2. Update TASKS.md.
3. Commit to a branch `lean/<task-id>-<slug>` and open a pull request.  Never push to main.
