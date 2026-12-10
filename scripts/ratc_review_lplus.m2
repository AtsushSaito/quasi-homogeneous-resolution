-- ratc_review_lplus.m2 -- condition (L+) of docs/notes-ja/rationality-route-c-2026-12-10.md section 3.2,
-- tested on route C runs made with the SMALLEST L that route C allows (the choice of routec_review_lib.m2).
-- For every step:  strong (L+): for all realised strata K in G and all generators i with omega_i != 0,
--                    L chi - r d_i in the rational cone of {d_j : j in K};
--                  weak (L+): the same only for the pairs (P, i) used in the proof of Prop. 3.4
--                    (P'' in G'' realised, y_i notin P'', omega_i != 0, P = the prime below P'');
--                  G'' subset U_chi'' on realised strata.
-- usage: RC_KIND=named|toric2|toric3|hyp RC_SEED=n M2 --script scripts/ratc_review_lplus.m2
load (currentFileDirectory | "routec_review_lib.m2");
quiet = true;
out0 = out;
out = line -> (if not quiet or match("^(LPLUS|SUMMARY)", line) then out0 line);
inCone = (D, K, v) -> (
    rho := numRows D; vq := transpose matrix {apply(v, a -> a_QQ)};
    any(subsets(K, rho), B -> (MB := sub(D_B, QQ); det MB != 0 and all(flatten entries(inverse(MB) * vq), a -> a >= 0))));
totals = new MutableHashTable from {"steps" => 0, "strongFail" => 0, "weakFail" => 0, "GnotU" => 0, "runs" => 0};
lplusRun = (name, p, vnames, w, trms, mode, pick, maxSteps) -> (
    st := startState(p, vnames, w, trms);
    R := mkR(p, #vnames + 1); F := polyOf(R, st#"terms");
    jac := if F == 0 then ideal(0_R) else ideal jacobian ideal F;
    if any(strataOf st, x -> x#1 and singMeets(R, F, jac, x#0)) then return;
    totals#"runs" = totals#"runs" + 1;
    (rmax, nN, top) := measure st; stepNo := 0;
    while rmax > 1 and stepNo < maxSteps do (
        stepNo = stepNo + 1;
        K0 := if pick == "first" then first top else if pick == "last" then last top else top#(random(#top));
        (r, c) := chooseOmega(st#"D", K0, mode);
        old := st; st = doStep(old, K0, r, c);
        h := last st#"hist"; Nold := h#0; om := h#1;
        L := (st#"chi"#0) // (old#"chi"#0);
        Dold := old#"D"; chi := old#"chi";
        tgt := i -> apply(#chi, a -> L * chi#a - r * Dold_(a,i));
        -- strong
        GS := apply(select(strataOf old, x -> x#1), x -> x#0);
        mov := select(Nold, i -> om#i != 0);
        sf := 0; sp := 0;
        for K in GS do for i in mov do (sp = sp + 1; if not inCone(Dold, K, tgt i) then sf = sf + 1);
        -- weak, and G'' subset U''
        ms := minSupports st;
        GS2 := apply(select(strataOf st, x -> x#1), x -> x#0);
        wf := 0; wp := 0; gnu := 0;
        for K2 in GS2 do (
            if not any(ms, a -> isSubset(a, K2)) then gnu = gnu + 1;
            P := pullK(h, K2);
            for i in select(K2, i -> i < Nold and om#i != 0) do (wp = wp + 1; if not inCone(Dold, P, tgt i) then wf = wf + 1));
        totals#"steps" = totals#"steps" + 1;
        if sf > 0 then totals#"strongFail" = totals#"strongFail" + 1;
        if wf > 0 then totals#"weakFail" = totals#"weakFail" + 1;
        if gnu > 0 then totals#"GnotU" = totals#"GnotU" + 1;
        out("LPLUS " | name | " p=" | toString p | " w=" | toString w | " step " | toString stepNo | " r=" | toString r | " L=" | toString L
            | "  strong (L+) fails " | toString sf | "/" | toString sp | "  weak (L+) fails " | toString wf | "/" | toString wp
            | "  G'' strata outside U'': " | toString gnu | "/" | toString(#GS2));
        (rmax, nN, top) = measure st));
kind = getenv "RC_KIND"; if getenv "RC_SEED" != "" then setRandomSeed value getenv "RC_SEED";
hyps = {
  ({"x","y","z"}, {21,14,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,7}}}, {0,2,7}),
  ({"x","y","z"}, {15,10,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,5}}}, {2,3,5}),
  ({"x","y","z"}, {4,3,6}, {{1,{3,0,0}},{1,{0,2,1}},{1,{0,0,2}}}, {2,3,5}),
  ({"x","y","z"}, {2,2,3}, {{1,{2,1,0}},{1,{1,2,0}},{1,{0,0,2}}}, {2,3,5}),
  ({"x","y","z"}, {6,4,9}, {{1,{3,0,0}},{1,{1,3,0}},{1,{0,0,2}}}, {2,5}),
  ({"x","y","z","w"}, {3,3,3,2}, {{1,{1,1,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}, {2,3,5}),
  ({"x","y","z"}, {9,6,2}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,9}}}, {5,2}),
  ({"x","y","z"}, {3,4,4}, {{1,{4,0,0}},{1,{0,3,0}},{1,{0,0,3}}}, {5,2}),
  ({"x","y","z"}, {5,2,2}, {{1,{2,0,0}},{1,{0,5,0}},{1,{0,0,5}}}, {2,3})
  };
if kind == "named" then (
    for h in hyps do for p in h#3 do for md in {"prime", "max"} do lplusRun("hyp", p, h#0, h#1, h#2, md, "first", 12)) else for trial from 1 to 20 do (
    md := if trial % 3 == 0 then "max" else "rand";
    if kind == "toric2" then lplusRun("toric2", 0, {"x","y"}, {random(1,12), random(1,12)}, {}, md, "rand", 9) else if kind == "toric3" then lplusRun("toric3", 0, {"x","y","z"}, {random(1,7), random(1,7), random(1,7)}, {}, md, "rand", 6) else (h := hyps#(random(#hyps)); lplusRun("hyp", (h#3)#(random(#(h#3))), h#0, h#1, h#2, md, "rand", 9)));
out("SUMMARY kind=" | kind | " seed=" | getenv "RC_SEED" | ": runs " | toString(totals#"runs") | ", steps " | toString(totals#"steps")
    | ", steps where strong (L+) fails for the minimal L: " | toString(totals#"strongFail")
    | ", steps where weak (L+) fails: " | toString(totals#"weakFail")
    | ", steps after which G'' is not inside U_chi'': " | toString(totals#"GnotU"));
