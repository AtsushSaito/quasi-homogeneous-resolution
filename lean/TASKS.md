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
| T014 | rat | Rationality criterion, paper: write the argument "under (A4), X is rational iff H^i(Proj R, O(n)) = 0 for i > 0, n ≥ 0; for hypersurfaces iff d < Σ w_i, in every characteristic". Check each step against a source with page references: (a) blow-ups in smooth centres and root stacks preserve Rπ_*O (Bergh / Bergh–Rydh), (b) coarse map of a tame stack has exact pushforward with π_*O = O (AOV), (c) the weighted blow-up is affine over Proj R and H^i splits by degree — treat Proj R as a stack vs coarse space carefully (rounding in O(n)) | — | todo |
| T015 | rat | Rationality criterion, catalog check: for every surface row of results/summary.tsv with CONFIRM, compare `d < Σ w_i` with rationality of the computed resolution graph (Artin's criterion: p_a(Z) ≤ 0 for the fundamental cycle). Report the full table, including any disagreement | — | todo |
| T016 | rat | Literature: Flenner (1981) and K.-i. Watanabe, "Rational singularities with k*-action" (1983): is the a-invariant criterion already proved in characteristic p given a resolution? Also Hara / Watanabe on F-rationality vs a-invariant. State what is known, with references read in the original | — | todo |
| T017 | rat | Grauert–Riemenschneider, paper: write the argument "R^iπ_*ω = 0 for i > 0 iff Kodaira-type vanishing H^i(Proj R, ω(n)) = 0 for n ≥ 1; automatic when R is Cohen–Macaulay (hypersurfaces, complete intersections)". The step to verify first: for μ_r acting on smooth U with p dividing r, is ω_{U/μ_r} = (π_*ω_U)^{μ_r}? Find a source or a counterexample | T014 | todo |
| T018 | rat | Grauert–Riemenschneider, examples: Macaulay2 computation of H^i(Proj R, ω(n)) by graded local cohomology for (i) 10 hypersurfaces from the corpus (expected: vanishing), (ii) at least 2 non-Cohen–Macaulay graded R with (A4), e.g. cones over known Kodaira-vanishing counterexamples if a manageable one exists (expected: failure). Record what was computed and what could not be | T017 | todo |
| T019 | rat | F-rational vs rational: for the corpus rows with d < Σ w_i, test F-rationality (Fedder-type criterion / Macaulay2 TestIdeals) and tabulate where rational and F-rational differ, by characteristic | T015 | todo |
