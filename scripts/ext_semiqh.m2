-- T010 (Statement M', docs/notes-ja/proof-gaps-2026-12-06.md section 5): semi-quasi-homogeneous samples.
--   f = f_d + h,  f_d w-homogeneous of degree d,  every monomial of h of w-degree > d.
--   f(s^w u) = s^d F(u, s);   V(F) in (A^n \ 0) x A^1 is the G_m-atlas of the strict transform of the
--   stacky weighted blow-up, E = {s = 0}.
-- For every sample this script records
--   A4fd      : dim k[x]/(f_d, d f_d) <= 0                      (hypothesis of M')
--   atlasE    : V(F) is smooth over k at every point of {s = 0, u != 0}
--               (ideal (F, dF/du_1..dF/du_n, dF/ds, s) saturated by (u_1..u_n) is the unit ideal).
--               This is the statement used in the paper proof (smooth atlas of the stack).
--   slices    : for each i, the same test on the slice u_i = 1 (ideal (F_i, dF_i, s) = 1 in k[u_j (j != i), s]).
--               The slice is a mu_{w_i}-torsor over the open {u_i != 0} of the stack; when p | w_i this
--               torsor is not etale, so a singular slice does NOT contradict atlasE (see the note).
--   opensD(u_i): the atlasE test on each G_m-stable open {u_i != 0} separately (u_i inverted, not set to 1)
--   singOffE  : dimension of the non-smooth locus of V(F) in {u != 0} (it is G_m-stable; -1 = empty)
--   singf     : dim of Sing V(f) in A^n (0 = at most finitely many singular points)
-- usage (from the repo root):  M2 --script scripts/ext_semiqh.m2            (all samples, fixed h and 2 random h)
--                              M2 --script scripts/ext_semiqh.m2 -- only=S07 (one sample)
-- Output: tab-separated lines starting with EXT (one per (sample, h)), and a final SUMMARY line.
opt = new MutableHashTable from {"only" => "", "nrand" => 2, "seed" => 20261209};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; v := (separate("=", a))#1;
    opt#k = if k == "only" then v else value v);
setRandomSeed opt#"seed";
names = {"x","y","z","t","v"};
-- (name, kind, p, w, f_d, fixed h)       kind: POS = f_d expected to satisfy (A4); NEG = negative control
samples = {
 ("S01","POS",2,{15,10,6},"x^2+y^3+z^5","x*y*z+z^6"),
 ("S02","POS",3,{15,10,6},"x^2+y^3+z^5","x*z^3+y*z^4"),
 ("S03","POS",5,{15,10,6},"x^2+y^3+z^5","x*y*z+y^2*z^2"),
 ("S04","POS",2,{14,6,21},"x^3+y^7+z^2","x*y^5+y^4*z"),
 ("S05","POS",2,{1,1,1},"x^2*y+y^2*z+z^2*x","x^4+y^2*z^2+z^5"),
 ("S06","POS",2,{3,4,5},"x^8+y^6+x*y^4*z+y*z^4","z^5+x^3*y^4"),
 ("S07","POS",2,{2,5,3},"x^10+x^7*z^2+y*z^5+x*y^3*z+y^4","z^7+x*y*z^5"),
 ("S08","POS",3,{3,3,2},"x^2+y^2+z^3","z^4+x*y*z"),
 ("S09","POS",5,{6,15,10},"x^5+y^2+z^3","x^6+x^2*y*z"),
 ("S10","POS",3,{4,3,3},"x^3+y^4+z^4","x*y^3+x^2*z^2"),
 ("S11","POS",2,{3,2,2,2},"x^2+y^3+z^3+t^3","x*y*z+t^4"),
 ("S12","POS",2,{3,3,3,2},"x*y+z^2+t^3","z*t^2+x^2*t"),
 ("S13","POS",3,{3,3,3,2},"x^2+y^2+z^2+t^3","t^4+x*y*t"),
 ("S14","POS",5,{6,15,15,10},"x^5+y^2+z^2+t^3","x^6+x*y*t"),
 ("S15","POS",2,{1,1,1,1},"x^2*y+y^2*z+z^2*t+t^2*x","x^4+y^4+z^3*t"),
 ("S16","POS",2,{1,1,1,1,1},"x*y+z*t+v^2","v^3+x^2*z+y*t*v"),
 ("S17","POS",3,{3,3,3,3,2},"x^2+y^2+z^2+t^2+v^3","v^4+x*y*v"),
 ("S18","POS",5,{15,15,15,10,6},"x^2+y^2+z^2+t^3+v^5","v^6+x*t*v"),
 ("N01","NEG",3,{1,1},"x^2","y^3"),
 ("N02","NEG",3,{1,1},"x^2","y^5"),
 ("N03","NEG",5,{1,1,1},"x^2+y^2","z^5"),
 ("N04","NEG",2,{1,1,1},"x^2+y^2+z^2","x^3+y^3+z^3"),
 ("N05","NEG",3,{1,1,1,1},"x^3+y^3+z^3+t^3","x^4+y^4+z^4+t^4+x*y*z*t")
};
tot = new MutableHashTable from {"POSrows" => 0, "POSatlasOK" => 0, "POSsliceBad" => 0, "POSsliceBadPnotW" => 0, "POSglobal" => 0, "NEGrows" => 0, "NEGatlasOK" => 0};
dimOrMinus1 = I -> if I == ideal(1_(ring I)) then -1 else dim I;
runOne = (nm, kind, p, w, fd, h, htag) -> (
    R := ring fd; n := numgens R; kk := coefficientRing R;
    d := first unique apply(listForm fd, pr -> sum apply(n, i -> (pr#0)#i * w#i));
    if #unique apply(listForm fd, pr -> sum apply(n, i -> (pr#0)#i * w#i)) != 1 then error(nm | ": f_d not w-homogeneous");
    if not all(listForm h, pr -> sum apply(n, i -> (pr#0)#i * w#i) > d) then error(nm | ": h has a monomial of weight <= d");
    f := fd + h;
    a4 := dim(ideal fd + ideal jacobian fd) <= 0;
    S := kk[apply(n, i -> (getSymbol "u")_i), getSymbol "s"]; sv := S_n;
    g := sub(f, matrix{apply(n, i -> sv^(w#i) * S_i)});
    F := g // sv^d; assert(F * sv^d == g);
    J := ideal F + ideal jacobian F;
    uu := ideal apply(n, i -> S_i);
    atlasE := saturate(J + ideal sv, uu) == ideal(1_S);
    -- chart by chart on the G_m-stable opens D(u_i) = {u_i != 0} of the atlas (u_i inverted, NOT set to 1)
    opens := apply(n, i -> saturate(J + ideal sv, S_i) == ideal(1_S));
    if atlasE != all(opens, b -> b) then error(nm | ": atlas test and chart-by-chart test disagree");
    Jsat := saturate(J, uu);
    singOffE := if Jsat == ideal(1_S) then -1 else dim Jsat;
    slices := apply(n, i -> (
        Fi := sub(F, S_i => 1_S);
        Ji := ideal Fi + ideal jacobian Fi + ideal sv;       -- d/du_i Fi = 0 automatically
        Ji == ideal(1_S)));
    singf := dimOrMinus1(ideal f + ideal jacobian f);
    pw := select(toList(0..n-1), i -> w#i % p == 0);
    badSl := select(toList(0..n-1), i -> not slices#i);
    << "EXT\t" << nm << "\t" << kind << "\t" << htag << "\tp=" << p << "\tn=" << n << "\tw=" << toString w << "\td=" << d
       << "\tp|w_i:" << toString pw << "\tp|d:" << (d % p == 0)
       << "\tfd=" << toString fd << "\th=" << toString h
       << "\tA4fd=" << a4 << "\tatlasE=" << atlasE << "\topensD(u_i)=" << toString opens << "\tslices=" << toString slices
       << "\tsingularSlices=" << toString badSl << "\tsingularSlicesWithPnotDividingW=" << toString select(badSl, i -> w#i % p != 0)
       << "\tsingOffE=" << singOffE << "\tsingf=" << singf << endl << flush;
    if kind == "POS" then (
        if not a4 then error(nm | ": POS sample fails (A4) for f_d -- fix the sample list");
        tot#"POSrows" = tot#"POSrows" + 1;
        if atlasE then tot#"POSatlasOK" = tot#"POSatlasOK" + 1;
        if #badSl > 0 then tot#"POSsliceBad" = tot#"POSsliceBad" + 1;
        if #select(badSl, i -> w#i % p != 0) > 0 then tot#"POSsliceBadPnotW" = tot#"POSsliceBadPnotW" + 1;
        if singOffE == -1 then tot#"POSglobal" = tot#"POSglobal" + 1)
    else (
        tot#"NEGrows" = tot#"NEGrows" + 1;
        if atlasE then tot#"NEGatlasOK" = tot#"NEGatlasOK" + 1));
for smp in samples do (
    (nm, kind, p, w, fds, hs) := smp;
    if opt#"only" != "" and opt#"only" != nm then continue;
    n := #w; kk := ZZ/p;
    R := kk[apply(take(names, n), getSymbol)];
    use R;
    fd := value fds; h := value hs;
    d := sum apply(n, i -> ((first listForm fd)#0)#i * w#i);
    runOne(nm, kind, p, w, fd, h, "fixed");
    if kind == "POS" then (
        Rw := kk[apply(take(names, n), getSymbol), Degrees => w];
        mons := flatten apply(toList(d+1 .. 2*d), e -> apply(flatten entries basis(e, Rw), m -> sub(m, R)));
        for r from 1 to opt#"nrand" do (
            k := 2 + random 3;
            hr := sum apply(take(shuffle mons, min(k, #mons)), m -> (c := random kk; while c == 0 do c = random kk; c) * m);
            runOne(nm, kind, p, w, fd, hr, "rand" | toString r))));
<< "SUMMARY\tPOSrows=" << tot#"POSrows" << "\tPOSatlasSmoothAlongE=" << tot#"POSatlasOK"
   << "\tPOSrowsWithSomeSingularSlice=" << tot#"POSsliceBad"
   << "\tPOSrowsWithSingularSliceAtIndexWithPnotDividingW=" << tot#"POSsliceBadPnotW"
   << "\tPOSrowsWithV(F)SmoothEverywhere=" << tot#"POSglobal"
   << "\tNEGrows=" << tot#"NEGrows" << "\tNEGatlasSmoothAlongE=" << tot#"NEGatlasOK" << endl;
