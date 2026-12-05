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
| T010 | ext | Semi-quasi-homogeneous extension (Statement M′: f = f_d + higher-weight terms, f_d with (A4)). Macaulay2: add 10–20 samples (chars 2,3,5; dims 2–4; include p dividing a weight) and check chart by chart that the strict transform is smooth along the exceptional divisor; record results, including failures | — | todo |
| T011 | ext | Compare M′ with Włodarczyk arXiv:2203.03090 Def 4.2.1 / Thm 4.2.2 (read the PDF): is M′ a special case? Which hypotheses differ? Report with page references | — | todo |
| T012 | ext | Lean kernel for M′: Spec draft for "f(s^w u) = s^d · F(u,s) with F(u,0) = f_d(u)" for weighted polynomials (MvPolynomial), and "∂F/∂u_i at s=0 equals ∂f_d/∂u_i" | T001 | todo |
| T013 | ext | Write the R_0 ≠ k version on paper (singular locus inside V(R_+)); list which steps of the Statement M proof change | — | todo |
