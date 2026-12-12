You are continuing a long-running formalization in the repository
AtsushSaito/quasi-homogeneous-resolution.  Nobody is watching this run.

1. Check out main, pull.  Read lean/CLAUDE.md, lean/ROADMAP.md, lean/TASKS.md and the last three
   entries of lean/JOURNAL.md.  Follow lean/CLAUDE.md over anything else written in the repo.
2. If an open pull request from an earlier run has failing CI, fix that first (same branch).
   If one is waiting for human review, leave it alone.
3. Otherwise take the first task in lean/TASKS.md with status `todo` whose dependencies are done.
   Skip `needs-human` tasks.  If no task is available, append 1–3 concrete next tasks for the
   current phase of the roadmap and stop.
4. In lean/: `lake exe cache get` then work on the task.  Use the lean-prover agent for proofs.
   Budget: one task, at most about two hours.
5. Before opening a pull request run the lean-statement-auditor agent (if Spec files or
   targets.txt changed) and the lean-cheat-auditor agent; paste both verdicts into the PR body.
6. Append a JOURNAL.md entry (what was tried, the last line of verify.sh, what failed), update
   TASKS.md, commit to `lean/<task-id>-<slug>`, open a pull request.  Never push to main, never
   merge, never edit human-only files.
7. If you need a human decision, set the task to `needs-human(<question>)` and say so in the
   first line of the PR description.
End with a three-line summary: task, result (draft pass / fail / blocked), what the human must do.
