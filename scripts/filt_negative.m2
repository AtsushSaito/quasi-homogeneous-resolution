-- T027 negative control: the plane curve  f = (y^2 - x^3)^2 + x^5 y.
-- For every weight w = (a, b), 1 <= a, b <= wmax, the graded ring of the weight filtration of
-- k[x,y]_(x,y)/(f) is k[x,y]/(in_w f), in_w f = the lowest-weight form of f (a principal ideal: no
-- standard basis is needed).  Recorded: in_w f, whether it is reduced (squarefree), and (A4) for it
-- (dim V(in_w f, d in_w f) <= 0).  A positive control g = y^2 - x^3 + x^5 y is run through the same code.
-- usage (repo root):  M2 --script scripts/filt_negative.m2            (wmax = 15)
--                     M2 --script scripts/filt_negative.m2 -- wmax=30
-- Output: NEGW lines (one per p, polynomial and distinct initial form, with the list of weights giving it),
--         SUMMARY lines (one per p and polynomial).
opt = new MutableHashTable from {"wmax" => 15};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; opt#k = value (separate("=", a))#1);
wmax = opt#"wmax";
lowForm = (g, w) -> (ts := terms g; wt := m -> (e := first exponents m; e#0 * w#0 + e#1 * w#1);
    m := min apply(ts, wt); sum select(ts, a -> wt a == m));
for p in {2,3,5} do (
    kk := ZZ/p; R := kk[getSymbol "x", getSymbol "y"]; x := R_0; y := R_1;
    polys := {("f", (y^2 - x^3)^2 + x^5*y), ("g", y^2 - x^3 + x^5*y)};
    for pr in polys do (
        (nm, f) := pr;
        tab := new MutableHashTable;
        for a from 1 to wmax do for b from 1 to wmax do (
            g := lowForm(f, {a,b});
            if tab#?g then tab#g = append(tab#g, {a,b}) else tab#g = {{a,b}});
        nW := 0; nRed := 0; nA4 := 0;
        for g in sort keys tab do (
            red := (ideal g == radical ideal g);
            dS := dim(ideal g + ideal jacobian matrix{{g}});
            a4 := dS <= 0;
            ws := tab#g;
            nW = nW + #ws; if red then nRed = nRed + #ws; if a4 then nA4 = nA4 + #ws;
            << "NEGW\tp=" << p << "\t" << nm << "=" << toString f << "\tin_w=" << toString g << "\tfactor=" << toString factor g
               << "\treduced=" << red << "\tdimSing=" << dS << "\tA4=" << a4 << "\tweights=" << #ws
               << "\texamples=" << toString take(ws, 6) << (if #ws <= 12 then "\tall=" | toString ws else "") << endl);
        << "SUMMARY\tp=" << p << "\t" << nm << "=" << toString f << "\tweights tried (1<=a,b<=" << wmax << ")=" << nW
           << "\tdistinct in_w=" << #keys tab << "\tweights with gr reduced=" << nRed << "\tweights with A4(gr)=" << nA4 << endl));
