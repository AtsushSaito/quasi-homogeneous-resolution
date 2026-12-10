-- ratc_review_i6.m2 -- numerical test of the invariant (I6) proposed in the review
-- docs/notes-ja/rationality-route-c-review-2026-12-10.md:
--   (I6)  for every P in G:  { m in M_R : lambda(m) >= 0 for all lambda in Lambda }  is contained in cone(S_P).
-- (I6) and lambda(chi) > 0 give G subset U_chi with no condition (L+).
-- Tested at every stage (start included) on every realised stratum of G; L is the smallest value route C allows.
-- usage: RC_KIND=named|toric2|toric3|hyp RC_SEED=n M2 --script scripts/ratc_review_i6.m2
needsPackage "FourierMotzkin";
load (currentFileDirectory | "routec_review_lib.m2");
out0 = out;
out = line -> (if match("^(I6|SUMMARY)", line) then out0 line);
inCone = (D, K, v) -> (
    rho := numRows D; vq := transpose matrix {apply(v, a -> a_QQ)};
    any(subsets(K, rho), B -> (MB := sub(D_B, QQ); det MB != 0 and all(flatten entries(inverse(MB) * vq), a -> a >= 0))));
tot = new MutableHashTable from {"stages" => 0, "fail" => 0, "pairs" => 0, "runs" => 0};
i6check = (name, st, stepNo) -> (
    D := st#"D"; rho := numRows D;
    H := transpose matrix apply(st#"Lam", l -> apply(l, a -> -a));       -- columns -lambda:  Lambda^+ = {x : H^T x <= 0}
    (Z, ZE) := fourierMotzkin H;
    rays := apply(numColumns Z, j -> flatten entries Z_{j})
        | flatten apply(numColumns ZE, j -> {flatten entries ZE_{j}, apply(flatten entries ZE_{j}, a -> -a)});
    GS := apply(select(strataOf st, x -> x#1), x -> x#0);
    bad := 0;
    for K in GS do for v in rays do (tot#"pairs" = tot#"pairs" + 1; if not inCone(D, K, v) then bad = bad + 1);
    tot#"stages" = tot#"stages" + 1; if bad > 0 then tot#"fail" = tot#"fail" + 1;
    out("I6 " | name | " stage " | toString stepNo | ": |Lambda| = " | toString(#(st#"Lam")) | ", rays of Lambda^+ : " | toString(#rays)
        | ", strata of G: " | toString(#GS) | ", (stratum, ray) pairs outside the cone: " | toString bad));
i6Run = (name, p, vnames, w, trms, mode, pick, maxSteps) -> (
    st := startState(p, vnames, w, trms);
    R := mkR(p, #vnames + 1); F := polyOf(R, st#"terms");
    jac := if F == 0 then ideal(0_R) else ideal jacobian ideal F;
    if any(strataOf st, x -> x#1 and singMeets(R, F, jac, x#0)) then return;
    tot#"runs" = tot#"runs" + 1;
    nm := name | " p=" | toString p | " w=" | toString w | " " | mode;
    i6check(nm, st, 0);
    (rmax, nN, top) := measure st; stepNo := 0;
    while rmax > 1 and stepNo < maxSteps do (
        stepNo = stepNo + 1;
        K0 := if pick == "first" then first top else if pick == "last" then last top else top#(random(#top));
        (r, c) := chooseOmega(st#"D", K0, mode);
        st = doStep(st, K0, r, c);
        i6check(nm, st, stepNo);
        (rmax, nN, top) = measure st));
kind = getenv "RC_KIND"; if getenv "RC_SEED" != "" then setRandomSeed value getenv "RC_SEED";
hyps = {
  ({"x","y","z"}, {21,14,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,7}}}, {0,2,7}),
  ({"x","y","z"}, {15,10,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,5}}}, {2,3,5}),
  ({"x","y","z"}, {4,3,6}, {{1,{3,0,0}},{1,{0,2,1}},{1,{0,0,2}}}, {2,3,5}),
  ({"x","y","z"}, {2,2,3}, {{1,{2,1,0}},{1,{1,2,0}},{1,{0,0,2}}}, {2,3,5}),
  ({"x","y","z","w"}, {3,3,3,2}, {{1,{1,1,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}, {2,3,5}),
  ({"x","y","z"}, {3,4,4}, {{1,{4,0,0}},{1,{0,3,0}},{1,{0,0,3}}}, {5,2}),
  ({"x","y","z"}, {5,2,2}, {{1,{2,0,0}},{1,{0,5,0}},{1,{0,0,5}}}, {2,3})
  };
if kind == "named" then (for h in hyps do for p in h#3 do i6Run("hyp", p, h#0, h#1, h#2, "prime", "first", 6)) else for trial from 1 to 15 do (
    md := if trial % 3 == 0 then "max" else "rand";
    if kind == "toric2" then i6Run("toric2", 0, {"x","y"}, {random(1,12), random(1,12)}, {}, md, "rand", 6) else if kind == "toric3" then i6Run("toric3", 0, {"x","y","z"}, {random(1,7), random(1,7), random(1,7)}, {}, md, "rand", 5) else (h := hyps#(random(#hyps)); i6Run("hyp", (h#3)#(random(#(h#3))), h#0, h#1, h#2, md, "rand", 6)));
out("SUMMARY (I6) kind=" | kind | " seed=" | getenv "RC_SEED" | ": runs " | toString(tot#"runs") | ", stages " | toString(tot#"stages")
    | ", (stratum, ray) pairs " | toString(tot#"pairs") | ", stages where (I6) fails: " | toString(tot#"fail"));
