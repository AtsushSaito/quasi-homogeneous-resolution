-- T023, side check: for the samples of src/corpus.m2 (isolated case), is the fan that toricResolve uses
-- (makeSmooth of the star subdivision of the orthant at w) compatible with the normal fan of the Newton
-- polyhedron of f?  "Compatible" = on every maximal cone sigma the function v -> min_{e in supp f} <v, e>
-- is linear (one exponent e attains the minimum on all rays of sigma), i.e. sigma lies in one cone of the
-- normal fan.  This is the hypothesis of Aroca--Gomez-Morales--Mourtada Thm 1.3 that docs/MATH.md says is
-- "not checked".  No smoothness test is repeated here (that is results/summary.tsv).
-- usage (repo root):  M2 --script scripts/nonisol_compat_corpus.m2 -- maxd=60 maxn=4
--   maxd, maxn: skip samples of weighted degree > maxd or with more than maxn variables (recorded as SKIPPED)
-- Output: COMPAT lines (one per sample, flushed), SUMMARY at the end.
needsPackage "NormalToricVarieties";
load(currentFileDirectory | "../src/corpus.m2")
opt = new MutableHashTable from {"maxd" => 60, "maxn" => 4};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; opt#k = value (separate("=", a))#1);
vn = {"x","y","z","u","v","s","t"};
nAll = 0; nComp = 0; nConvComp = 0; nConv = 0; nSkip = 0;
for smp in corpus do (
    p := smp#"p"; n := smp#"n"; w := smp#"w";
    kk := ZZ/p; R := kk[apply(take(vn, n), getSymbol)]; use R;
    f := value smp#"f";
    lf := listForm f; es := unique apply(lf, pr -> pr#0);
    d := sum apply(n, i -> (es#0)#i * w#i);
    if d > opt#"maxd" or n > opt#"maxn" then (nSkip = nSkip + 1; << "SKIPPED\t" << smp#"name" << "\tn=" << n << "\td=" << d << endl << flush; continue);
    conv := all(n, i -> any(es, e -> e#i > 0 and all(n, j -> j == i or e#j == 0)));
    X := makeSmooth toricBlowup(toList(0..n-1), affineSpace n, w);
    rl := rays X; cl := max X;
    c := #select(cl, sigma -> (
        V := rl_sigma;
        vals := apply(V, v -> apply(es, e -> sum apply(n, i -> v#i * e#i)));
        any(#es, j -> all(#V, a -> (vals#a)#j == min(vals#a)))));
    nAll = nAll + 1; if conv then nConv = nConv + 1;
    if c == #cl then (nComp = nComp + 1; if conv then nConvComp = nConvComp + 1);
    << "COMPAT\t" << smp#"name" << "\tp=" << p << "\tn=" << n << "\tw=" << toString w << "\td=" << d << "\tf=" << smp#"f"
       << "\tconvenient=" << conv << "\tcones=" << #cl << "\tcompatCones=" << c << "\tcompatible=" << (c == #cl) << endl << flush);
<< "SUMMARY\tsamples examined=" << nAll << "\tskipped (maxd/maxn)=" << nSkip << "\tfan compatible with the Newton fan=" << nComp
   << "\tconvenient=" << nConv << "\tconvenient and compatible=" << nConvComp
   << "\tnot convenient=" << nAll - nConv << "\tnot convenient and compatible=" << nComp - nConvComp << endl;
