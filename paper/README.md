# paper/

Draft paper: *Resolution and cohomological criteria for isolated quasi-homogeneous singularities in
arbitrary characteristic, with a formalisation in Lean*.

Status: **draft**. The Lean formalisation it describes is a draft (statement files not yet reviewed
by a human; the gate has not passed in CI on main; local gate results are recorded in
`lean/JOURNAL.md`). The text was written by an AI agent (Claude) under
human direction and has not been refereed. The author field is a placeholder (`\author{[Author]}`).

## Files

| file | content |
|---|---|
| `main.tex` | the paper (amsart, one file) |
| `refs.bib` | bibliography (BibTeX, 59 entries; not all are cited — BibTeX prints only the cited ones) |
| `main.pdf` | built output (30 pages at the time of writing) |
| `summary-ja.md` | Japanese summary of the results (setting, Theorems A–D, Corollaries E–F, examples, caveats) |

## Build

Requires a TeX Live installation with `latexmk`, `pdflatex`, `amsart`, `lmodern`, `booktabs`,
`longtable`, `enumitem`, `mathtools`, `xurl`, `hyperref` (on this machine: `/Library/TeX/texbin`).

```sh
cd paper
PATH=/Library/TeX/texbin:$PATH latexmk -pdf main.tex     # builds main.pdf
latexmk -c                                               # removes auxiliary files
```

The build should end with no errors and no undefined references or citations.

## Open markers in `main.tex`

Search for `TODO`:

- `TODO(author)` (2): author data; confirmation of the AI use statement.
- `TODO(status)` (1): a local gate run (`sh lean/scripts/verify.sh`) on the current tree was in
  progress when the paper was revised (2026-12-11); when it has finished, record its numbers
  (targets / propositions, modules replayed, witnesses) in §9.4 as read from `lean/JOURNAL.md`.

The six `TODO(lit)` markers of the previous draft were resolved on 2026-12-11 (see the tables
below); one point remains open and is *not* in the paper: secondary news reports (early
December 2026) of a large Lean development claiming resolution of singularities in positive
characteristic could not be checked against a primary source, so the paper does not mention it.
If it is confirmed, the sentence "The formalisation in Lean … is new" in §1.5 should be revisited.

Not re-counted for the paper: `results/qh_tests/run_all.out` was being extended at the time of the
revision (it now contains duplicate rows and rows with script errors), so §8.2 gives no counts.

## Bibliography: checking status of every entry

"checked at" = the bibliographic data (authors, title, journal/book, volume, year, pages, DOI/arXiv id)
were compared on 2026-12-11 with the named record by an AI agent, using the Crossref REST API
(`https://api.crossref.org/works/<DOI>`), the zbMATH Open API (record `Zbl …`), the arXiv API /
abs page, `doi.org`, or the page named. "partly" = the field named in brackets was not on the record.
This is a check of *metadata*. Whether a cited work *says* what the paper attributes to it is a
separate matter, listed in the next section.

| key | status |
|---|---|
| watanabe81 | checked at https://api.crossref.org/works/10.1017/S0027763000019498 |
| watanabe83 | checked at zbMATH Open, Zbl 0525.14001 — partly (publisher "Dekker, New York" not on the record) |
| flenner81 | checked at https://api.crossref.org/works/10.1007/BF01223666 |
| demazure88 | checked at zbMATH Open, Zbl 0686.14005 |
| gotowatanabe78 | checked at https://api.crossref.org/works/10.2969/jmsj/03020179 and Zbl 0371.13017 |
| kssw09 | checked at https://api.crossref.org/works/10.1016/j.jalgebra.2008.11.014 and https://arxiv.org/abs/0901.0687 |
| orlikwagreich71 | checked at https://api.crossref.org/works/10.2307/1970772 and Zbl 0212.53702 |
| pinkham77 | checked at https://api.crossref.org/works/10.1007/BF01350195 and Zbl 0338.14010 (records give "Pinkham, H.") |
| kkms73 | checked at https://api.crossref.org/works/10.1007/BFb0070318 and Zbl 0271.14017 (records give "Knudsen, F.") |
| gr70 | checked at https://api.crossref.org/works/10.1007/BF01403182 |
| raynaud78 | checked at zbMATH Open, Zbl 0441.14006 — partly (publisher not on the record) |
| cr11 | checked at https://api.crossref.org/works/10.2140/ant.2011.5.693 and https://arxiv.org/abs/0911.3599 |
| cr15 | checked at https://api.crossref.org/works/10.1112/S0010437X15007435 and https://arxiv.org/abs/1404.1827 |
| crwitt12 | checked at https://api.crossref.org/works/10.4171/dm/380 and https://arxiv.org/abs/1104.2145 |
| kovacs17 | checked at https://arxiv.org/abs/1703.02269 (withdrawn, v14, 2024-10-23) |
| lipman69 | checked at https://api.crossref.org/works/10.1007/BF02684604 and Zbl 0181.48903 |
| lipman78 | checked at https://api.crossref.org/works/10.2307/1971141 and Zbl 0349.14004 (issue number omitted: sources disagree) |
| hh90 | checked at https://api.crossref.org/works/10.2307/1990984 and Zbl 0701.13002 |
| fw89 | checked at https://api.crossref.org/works/10.1007/978-1-4612-3660-3_11 and Zbl 0738.13004 |
| smith97 | checked at https://api.crossref.org/works/10.1353/ajm.1997.0007 |
| hara98 | checked at https://api.crossref.org/works/10.1353/ajm.1998.0037 |
| ms97 | checked at https://api.crossref.org/works/10.4310/AJM.1997.v1.n2.a4 |
| singhwatanabe23 | checked at https://api.crossref.org/works/10.1007/s40306-023-00506-4 and https://arxiv.org/abs/2303.04331 |
| haconkovacs15 | checked at https://api.crossref.org/works/10.1017/CBO9781107416000.014, Zbl 1336.14015 and https://arxiv.org/abs/1212.5105 |
| lauritzenrao97 | checked at https://api.crossref.org/works/10.1007/BF02840470 and Zbl 0907.14005 |
| bernasconikollar23 | checked at https://api.crossref.org/works/10.1093/imrn/rnab316 and https://arxiv.org/abs/2012.08343 |
| mathlib20 | checked at https://api.crossref.org/works/10.1145/3372885.3373824 |
| lean4 | checked at https://api.crossref.org/works/10.1007/978-3-030-79876-5_37 and Zbl 1540.68264 |
| schemeslean | checked at https://api.crossref.org/works/10.1080/10586458.2021.1983489 |
| wieserzhang22 | checked at https://api.crossref.org/works/10.1007/978-3-031-16681-5_8 and Zbl 1548.68310 |
| zhangproj | checked at https://doi.org/10.4230/LIPIcs.ITP.2023.35 |
| riou25 | checked at https://api.crossref.org/works/10.46298/afm.13609, https://afm.episciences.org/13609 and Zbl 1578.68297 |
| bordg22 | checked at https://api.crossref.org/works/10.1080/10586458.2022.2062073 |
| bergh17 | checked at https://api.crossref.org/works/10.1112/S0010437X17007084 and https://arxiv.org/abs/1409.5713 |
| aov08 | checked at https://api.crossref.org/works/10.5802/aif.2378 |
| atw24 | checked at https://api.crossref.org/works/10.2140/ant.2024.18.1557 and https://arxiv.org/abs/1906.07106 |
| mcquillan20 | checked at https://api.crossref.org/works/10.1007/s00039-020-00523-7 |
| wlodarczyk22 | checked at https://api.crossref.org/works/10.4310/pamq.260122023643 and https://arxiv.org/abs/2203.03090 (the arXiv record has no journal reference; the journal data are Crossref's) |
| hironaka64 | checked at https://api.crossref.org/works/10.2307/1970486 (part I) and https://api.crossref.org/works/10.2307/1970547 (part II); the DOI in the entry is that of part I |
| cossartpiltant19 | checked at https://api.crossref.org/works/10.1016/j.jalgebra.2019.02.017 |
| hartshorneAG | checked at zbMATH Open, Zbl 0367.14001 |
| brunsherzog | checked at zbMATH Open, Zbl 0909.13005 |
| brodmannsharp | checked at https://api.crossref.org/works/10.1017/CBO9781139044059 and Zbl 1263.13014 |
| kunz86 | checked at zbMATH Open, Zbl 0587.13014 (not cited in the text) |
| matsumura89 | checked at zbMATH Open, Zbl 0666.13002 — partly (edition statement not on the record; removed from the entry) |
| kollarmori | checked at zbMATH Open, Zbl 0926.14003 (not cited in the text) |
| dolgachev82 | checked at https://api.crossref.org/works/10.1007/BFb0101508 and Zbl 0516.14014 (not cited in the text) |
| artin66 | checked at https://api.crossref.org/works/10.2307/2373050 and Zbl 0142.18602 |
| artin77 | checked at https://api.crossref.org/works/10.1017/CBO9780511569197.003 and Zbl 0358.14008 — partly (publisher: Crossref lists Cambridge University Press; "Iwanami Shoten, Tokyo" not on the records) |
| M2 | checked at https://macaulay2.com/Citing/ (the entry is the one recommended there) |
| stacks | checked at https://stacks.math.columbia.edu/tags (the site's recommended entry has year 2018; ours gives the year of access; not cited in the text) |
| berghrydh19 | added 2026-12-11; checked at https://arxiv.org/abs/1905.00872 (v1, no journal reference found) |
| hara98adv | added 2026-12-11; checked at https://api.crossref.org/works/10.1006/aima.1997.1682 |
| harawatanabe02 | added 2026-12-11; checked at https://api.crossref.org/works/10.1090/S1056-3911-01-00306-X and https://arxiv.org/abs/math/0002054 (the arXiv record has no journal reference) |
| tanaka15 | added 2026-12-11; checked at https://arxiv.org/abs/1502.07236 (master's thesis; no journal version found on Crossref) |
| bkr25 | added 2026-12-11; checked at https://arxiv.org/abs/2506.21381 (v1; no published version found on Crossref) |

No entry is "NOT checked" as far as metadata are concerned.

## Claims about the content of cited works

Re-checked on 2026-12-11 by AI agents (no human). "read in the source" = the agents extracted the
text of the arXiv/journal PDF named and quoted the passage; "secondary" = only a zbMATH review or a
citation in another paper was read (named); "NOT checked" = no source was read. Downloaded texts
were kept outside the repository.

| claim in the paper | source | status |
|---|---|---|
| Thm 1: k perfect, X, Y integral, smooth over k, properly birational over S ⇒ R^i f_*O and R^i f_*ω agree | cr11 | read in the source (arXiv:0911.3599, Thm 1) |
| non-perfect k with "regular": open question | cr11 (4.4.1) | read in the source: §4.4 "Open questions", 4.4.1 is a question |
| R^i f_*O = 0 for projective birational morphisms of excellent regular schemes (O only) | cr15 | read in the source (arXiv:1404.1827, Thm 1.1) |
| withdrawn | kovacs17 | checked at https://arxiv.org/abs/1703.02269 |
| Example 3.11 (cone over a smooth 6-fold from Lauritzen–Rao, R^q f_*ω ≠ 0, some 0<q<6, any p>0) | haconkovacs15 | read in the source (arXiv:1212.5105v2). "the cone is not CM" is our deduction (Serre duality), not in the source |
| construction of Lauritzen–Rao (incidence variety, dim 3n−3, n ≥ 3, p ≥ n−1) | lauritzenrao97 | read in the source (arXiv:alg-geom/9604012) |
| "G-R vanishing is known to fail for 3-folds in every positive characteristic …"; surfaces attributed to Lipman 1969 | bernasconikollar23 | read in the source (arXiv:2012.08343v3) |
| surfaces: R^1 f_*ω = 0 | lipman69, lipman78 | lipman69 read (Purdue PDF): no ω-vanishing found by keyword search, so the paper now gives the attribution as Bernasconi–Kollár's and adds lipman78 §2 (2.4), read in the source |
| CM klt-type ⇒ R^1π_*ω = 0; dim 3 ⇒ GR; "all known counterexamples fail to be CM" | bkr25 | read in the source (arXiv:2506.21381, Thm 1.2, Cor 1.4, introduction) |
| Prop. 4.7.2 (cones) | crwitt12 | read by the earlier literature check (not re-read) |
| §3 assumes characteristic 0; Thm 3.3 (sum over n ≥ 0) | watanabe81 | read in the source (Cambridge Core PDF); the index range of the sum is garbled in the OCR, n ≥ 0 follows from the proof shown there |
| Thm 5.1 (normal, char 0, rational ⇔ CM, a(R) < 0, R_p rational off R_+), attributed to Flenner and Watanabe | kssw09 | read in the source (arXiv:0901.0687) |
| content and hypotheses of the original criteria | flenner81, watanabe83 | **NOT read**: Springer and zbMATH pages could not be opened (login / 403); the paper says so and cites them as in kssw09 |
| F-rational graded ⇒ a(R) < 0, attributed to Flenner / Watanabe | singhwatanabe23 | read by the earlier literature check (not re-read) |
| excellent F-rational local ⇒ pseudo-rational | smith97 | secondary (zbMATH 0910.13004, quoting the abstract) |
| rational (char 0) ⇒ F-rational type | hara98, ms97 | ms97 read in the source (Thm 1.1); hara98 secondary (zbMATH 0942.13007) |
| F-rationality introduced by Fedder–Watanabe, via tight closure of Hochster–Huneke | fw89, hh90 | secondary (zbMATH 0738.13004; Aberbach–Huneke arXiv:math/0211329). The earlier draft attributed the notion to both; corrected |
| x²+y³+z⁵ is an RDP of type E_8 in every characteristic (E_8^0 in char 2, 3, 5) | artin66, artin77 | secondary (Matsumoto arXiv:2003.10344, Table 1, using Artin's notation); Artin not read |
| E_8 not F-regular / F-rational in char 2, 3, 5 | hara98adv via tanaka15; harawatanabe02 | tanaka15 read in the source (Prop. 2.3 = Hara Thm (1.1); Tables 3–5); Hara 1998 itself not read; harawatanabe02 Rem. 1.2(2) read in the source |
| resolution of excellent surfaces; quasi-excellent schemes of dim ≤ 3 | lipman78, cossartpiltant19 | lipman78 read in the source; cossartpiltant19 secondary (zbMATH review quoting Thm 1.1) |
| destackification: Thm 1.2 (smooth coarse space, diagonalisable stabilisers, any base) | bergh17 | read in the source (arXiv:1409.5713) |
| Thm B and Rem. 1.3 (projectivity) | berghrydh19 | read in the source (arXiv:1905.00872) |
| §1.5: destackification gives a smooth scheme projective over the base, any characteristic | atw24 | read in the source (arXiv:1906.07106v3) |
| tame = linearly reductive stabilisers; diagonalisable groups are linearly reductive | aov08 | read in the source (arXiv:math/0703310, Thm 3.2, Prop. 2.10) |
| cobordant blow-up (Def. 2.3.5), Thm 4.2.2, Ex. 4.4.3 | wlodarczyk22 | read in the source (arXiv:2203.03090v4); the identification with the starting ring R[s] is ours |
| weighted blow-ups in characteristic 0 | mcquillan20 | secondary (abstract of arXiv:1906.06745 only) |
| toric resolution, characteristic-free | kkms73 | secondary (arXiv:2611.18258, §3) |
| star-shaped resolution graphs, over C | orlikwagreich71, pinkham77 | read in the source |
| Čech complex computes local cohomology (§5.1) | brodmannsharp | partly: §5.1 "Use of Čech complexes" in the 2nd-edition table of contents; theorem number not checked |
| flat local A → B, B regular ⇒ A regular (Thm 23.7) | matsumura89 | secondary (arXiv:1810.08172) |
| Demazure's construction | demazure88 | secondary (as quoted in watanabe81) |
| a-invariant (Def. 3.1.4) | gotowatanabe78 | read in the source (J-STAGE) |
| GR vanishing (complex spaces) | gr70 | read in the source (Satz 2.3) |
| Raynaud's counterexample to Kodaira vanishing | raynaud78 | secondary (as quoted in lauritzenrao97) |
| Mathlib at the pinned commit 913696b2 (2026-12-05): Čech complex defined, no affine vanishing, no Čech comparison | — | checked by searching the Mathlib source in `lean/.lake/packages/mathlib` at that commit; PR #36345 (affine vanishing) open, checked on GitHub 2026-12-11 |
| Mathlib/Lean formalisations (schemes, graded rings, Proj, derived categories; Isabelle schemes) | schemeslean, wieserzhang22, zhangproj, riou25, bordg22 | titles only |
