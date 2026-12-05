# Task queue

Statuses: `todo`, `doing(<date>)`, `blocked(<why>)`, `needs-human(<what>)`, `done(<commit>)`.
One run takes ONE task (the first `todo` whose dependencies are done), works on it, updates this file.
New tasks may be appended; existing lines are never deleted (mark them done or blocked).

| ID | Phase | Task | Depends | Status |
|---|---|---|---|---|
| T001 | P0 | Make QHKernels/Solution.lean compile (k1–k6); fix lemma names only | — | todo |
| T002 | P0 | Explain each of K1–K6 in Japanese for review (append to JOURNAL.md) | T001 | todo |
| T003 | P0 | Human: review QHKernels/Spec.lean, add its hash to spec.lock | T002 | needs-human(review Spec.lean) |
| T004 | P1 | Write lean/SURVEY.md: Mathlib coverage for each notion used in docs/MATH.md §3, with file paths | — | todo |
| T005 | P2 | Spec draft: extended Rees algebra B = R[s] with weights, statement `B_n ≅ R_{≥max(n,0)}` | T001 | todo |
| T006 | P2 | Spec draft: `Proj B≥0 → Spec R` is proper (using Mathlib's Proj and IsProper) | T004 | todo |
| T007 | P3 | Spec draft: Statement M, scheme version; list every definition it needs that Mathlib lacks | T004 | todo |
| T008 | P6 | Spec draft: stacky fans, star subdivision, root construction, Algorithms A/B (combinatorial) | T004 | todo |
| T009 | — | Read Bergh arXiv:1409.5713 §7 (Algorithm E): do centres avoid points with trivial stabiliser off the boundary? Report with page references | — | todo |
