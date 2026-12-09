-- T020: search, in characteristic p only, for quasi-homogeneous f in 3 variables with (A4)
-- (isolated singularity) that are Newton DEGENERATE in the sense of qhReport (src/qh.m2):
-- some initial form In_v(f), v in the closed orthant, has a singular point on the torus.
-- The search is biased toward
--   (S) sparse random f (random subsets of the monomials of degree d),
--   (P) a face carrying a sum of p-th powers  x^(a p) + y^(b p)  (+ random other monomials),
--   (T) z^p + z*g(x,y) + h(x,y)  (no Tschirnhaus / completing the p-th power),
-- and toward weights/degrees with p | d or p | w_i.
-- usage: M2 --script scripts/deg_search.m2 -- p=2 seed=1 samples=30 wmax=6 dmax=24 verify=1
-- Output lines:  DEGCAND <tab> p <tab> family <tab> f <tab> w <tab> d <tab> convenient <tab> faces
--                L2RESULT <tab> p <tab> f <tab> w <tab> verdict <tab> notes      (if verify=1)
load(currentFileDirectory | "../src/qh.m2")
opt = new MutableHashTable from {"p" => 2, "seed" => 1, "samples" => 30, "wmax" => 6, "dmax" => 24, "verify" => 1, "maxcand" => 40};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; opt#k = value (separate("=", a))#1);
p = opt#"p"; setRandomSeed opt#"seed";
kk = ZZ/p; R = kk[x,y,z];

degenerateFaces = f -> (
    out := {};
    for g in initialForms f do (
        IJ := ideal g + ideal apply(3, i -> diff(R_i, g));
        if saturate(IJ, product gens R) != ideal(1_R) then out = append(out, g));
    out)
isConvenient = f -> (lf := listForm f; all(3, i -> any(lf, pr -> (e := pr#0; (e#i > 0) and all(3, j -> (j == i) or (e#j == 0))))))
isA4 = f -> (f != 0) and all(listForm f, pr -> sum(pr#0) >= 2) and (dim(ideal f + ideal jacobian f) <= 0)
randUnit = () -> (c := random kk; while c == 0 do c = random kk; c)

seen = new MutableHashTable; cands = {}; tried = 0; a4count = 0;
record = (fam, f, w, d) -> (
    tried = tried + 1;
    if not isA4 f then return;
    a4count = a4count + 1;
    key := toString f; if seen#?key then return; seen#key = 1;
    fs := degenerateFaces f;
    if #fs == 0 then return;
    cands = append(cands, (fam, f, w, d));
    << "DEGCAND\t" << p << "\t" << fam << "\t" << toString f << "\t" << toString w << "\t" << d << "\t"
       << isConvenient f << "\t" << toString fs << endl)

weightsList = {};
for w1 from 1 to opt#"wmax" do for w2 from w1 to opt#"wmax" do for w3 from 1 to opt#"wmax" do
    if gcd(gcd(w1,w2),w3) == 1 then weightsList = append(weightsList, {w1,w2,w3});

for w in weightsList do for d from max w to opt#"dmax" do (
    biased := (d % p == 0) or any(w, wi -> wi % p == 0);
    if not biased then continue;
    Rw := kk[x,y,z, Degrees => w];
    mons := apply(flatten entries basis(d, Rw), m -> sub(m, R)); use R;
    if #mons < 2 then continue;
    -- (S) sparse random
    for s from 1 to opt#"samples" do (
        k := 2 + random(max(1, min(#mons - 1, 4)));
        sub0 := take(shuffle mons, min(k, #mons));
        record("S", sum apply(sub0, m -> randUnit() * m), w, d));
    -- (P) face with a sum of p-th powers in x, y
    if (d % (p * w#0) == 0) and (d % (p * w#1) == 0) then (
        base := x^(d // w#0) + y^(d // w#1);
        others := select(mons, m -> (m != x^(d // w#0)) and (m != y^(d // w#1)));
        for s from 1 to opt#"samples" do (
            k := 1 + random(max(1, min(#others, 3)));
            record("P", base + sum apply(take(shuffle others, min(k, #others)), m -> randUnit() * m), w, d)));
    -- (T) z^p + z g + h
    if d == p * w#2 then (
        Rxy := kk[x,y, Degrees => {w#0, w#1}];
        gm := if d - w#2 >= 0 then apply(flatten entries basis(d - w#2, Rxy), m -> sub(m, R)) else {};
        hm := apply(flatten entries basis(d, Rxy), m -> sub(m, R)); use R;
        for s from 1 to opt#"samples" do (
            g := sum apply(take(shuffle gm, min(#gm, 1 + random 2)), m -> randUnit() * m);
            h := sum apply(take(shuffle hm, min(#hm, 1 + random 3)), m -> randUnit() * m);
            record("T", z^p + z * g + h, w, d))));

<< "SUMMARY\tp=" << p << "\ttried=" << tried << "\tA4=" << a4count << "\tA4&degenerate=" << #cands << endl;

if opt#"verify" == 1 then for c in take(cands, opt#"maxcand") do (
    (fam, f, w, d) := c;
    r := try qhVerify(f, w) else null;
    << "L2RESULT\t" << p << "\t" << toString f << "\t" << toString w << "\t"
       << (if r === null then "ERROR" else r#"verdict") << "\t"
       << (if r === null then "" else concatenate between("; ", r#"notes")) << endl);
