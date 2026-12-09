-- T023: non-isolated, Newton non-degenerate, quasi-homogeneous samples in characteristic p.
-- For every sample this script records
--   Q1/dimSing/nondeg : w-homogeneity, dim V(f, df), Newton non-degeneracy (same test as qhReport: every
--                       initial form In_v(f), v in the closed orthant, has no singular point on the torus)
--   routeA = toricResolve(f, w) of src/qh.m2, unchanged: smooth refinement of the star subdivision of the
--            orthant at w (the fan of the weighted blow-up).  This fan does not depend on f.
--   routeB = smooth refinement (makeSmooth) of the NORMAL FAN OF THE NEWTON POLYHEDRON  N(f) + R^n_{>=0}
--            (for a hypersurface this is the Groebner fan restricted to the orthant), built in this script.
--   compat = number of maximal cones sigma of the fan on which v -> min_{e in supp f} <v, e> is linear,
--            i.e. sigma lies in one cone of the normal fan of the Newton polyhedron (the "compatible with
--            the Groebner fan" hypothesis of Aroca--Gomez-Morales--Mourtada Thm 1.3, checked cone by cone).
--   smooth = strict transform smooth over k in every chart (Jacobian criterion with f in the ideal).
-- usage (repo root):  M2 --script scripts/nonisol_toric.m2            (all samples)
--                     M2 --script scripts/nonisol_toric.m2 -- only=Q03
-- Output: verbose text of toricResolve, and one tab-separated line  NONISOL ...  per sample; SUMMARY at the end.
load(currentFileDirectory | "../src/qh.m2")
opt = new MutableHashTable from {"only" => ""};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; opt#k = (separate("=", a))#1);
names = {"x","y","z","t","v"};
samples = {
 ("Q01",3,{2,1,2},"x^2+y^2*z"),
 ("Q02",5,{3,2,2},"x^2+y^2*z"),
 ("Q03",2,{3,3,4},"x^2*y^2+z^3"),
 ("Q04",3,{3,3,4},"x^2*y^2+z^3"),
 ("Q05",3,{1,1,1},"x^2+y^2"),
 ("Q06",5,{3,2,1},"x^2+y^3"),
 ("Q07",2,{1,1,1},"x*y*z+x^3+y^3"),
 ("Q08",5,{1,1,1},"x*y*z+x^3+y^3"),
 ("Q09",2,{2,2,1,1},"x*y+z^2*t^2"),
 ("Q10",3,{3,3,2,2},"x^2+y^2+z^2*t"),
 ("Q11",5,{2,2,2,3},"x*y*z+t^2"),
 ("Q12",2,{1,1,1,1},"x^3+y^3+z^3"),
 ("Q13",3,{2,2,2,3},"x*y*z+t^2"),
 ("Q14",2,{2,1,2},"x^2+y^2*z"),
 ("Q15",2,{1,2,3},"x^6+y^3+x*y*z"),
 ("Q16",3,{1,2,3},"x^2*y^2+x^3*z+y^3-x*y*z"),
 ("Q17",5,{1,2,3},"x^5*z+x^2*y^3+x^3*y*z+2*y*z^2"),
 ("Q18",3,{3,3,3,2,2},"x^2+y^2+z^2+t^2*v"),
 ("D01",2,{1,1,1},"x^2+y^2"),            -- control: Newton DEGENERATE ((x+y)^2 in char 2), outside the scope of the theorem
 ("D02",3,{1,1,1},"x^3+y^3+x*y*z")       -- control: Newton DEGENERATE in char 3 (edge x^3+y^3 = (x+y)^3)
};
-- maximal cones of the normal fan of the Newton polyhedron of f, as lists of primitive ray vectors
newtonFanCones = f -> (
    n := numgens ring f;
    es := unique apply(listForm f, pr -> pr#0);
    Gp := (convexHull transpose matrix es) + posHull id_(ZZ^n);
    vs := entries transpose vertices Gp;
    apply(vs, v0 -> (
        v := apply(v0, c -> lift(c, ZZ));
        gensC := apply(select(es, e -> e != v), e -> apply(e, v, (a,b) -> a - b)) | entries id_(ZZ^n);
        C := dualCone posHull transpose matrix gensC;      -- { u : <u, e - v> >= 0, u >= 0 }
        entries transpose rays C)));
compatCount = (f, rayList, coneList) -> (
    n := numgens ring f;
    es := unique apply(listForm f, pr -> pr#0);
    #select(coneList, sigma -> (
        V := rayList_sigma;
        vals := apply(V, v -> apply(es, e -> sum apply(n, i -> v#i * e#i)));
        any(#es, j -> all(#V, a -> (vals#a)#j == min(vals#a))))));
chartsSmooth = (f, rayList, coneList) -> (
    R := ring f; kk := coefficientRing R; n := numgens R;
    Yr := kk[apply(n, j -> (getSymbol "yy")_j)];
    bad := 0;
    for sigma in coneList do (
        V := rayList_sigma;
        g := sub(f, matrix{ apply(n, i -> product(n, j -> Yr_j^(V#j#i))) });
        ex := exponents g;
        mono := product(n, j -> Yr_j^(min apply(ex, e -> e#j)));
        ft := g // mono; assert(ft * mono == g);
        if dim(ideal ft + ideal jacobian ft) >= 0 then bad = bad + 1);
    bad);
tot = new MutableHashTable from {"rows" => 0, "nonisolNondeg" => 0, "A" => 0, "B" => 0, "Bcompat" => 0, "Acompat" => 0, "ctl" => 0, "ctlB" => 0};
for smp in samples do (
    (nm, p, w, fs) := smp;
    if opt#"only" != "" and opt#"only" != nm then continue;
    n := #w; kk := ZZ/p; R := kk[apply(take(names, n), getSymbol)]; use R; f := value fs;
    << endl << "######## " << nm << "  p=" << p << "  f=" << toString f << "  w=" << toString w << endl;
    degs := unique apply(listForm f, pr -> wdegOf(pr#0, w));
    if #degs != 1 then error(nm | ": not w-homogeneous");
    d := first degs;
    dimSing := dim(ideal f + ideal jacobian f);
    ifs := initialForms f;
    degFaces := select(ifs, g -> saturate(ideal g + ideal apply(n, i -> diff(R_i, g)), product gens R) != ideal(1_R));
    nondeg := (#degFaces == 0);
    -- route A: the code as it is
    rA := toricResolve(f, w);
    XA := makeSmooth toricBlowup(toList(0..n-1), affineSpace n, w);     -- the same fan toricResolve builds
    if sort rays XA != sort rA#"rays" then error "route A: fan differs from toricResolve's";
    cA := compatCount(f, rays XA, max XA);
    badA := chartsSmooth(f, rays XA, max XA);
    if (badA == 0) != rA#"allSmooth" then error "route A: chart test differs from toricResolve's";
    -- route B: refine the normal fan of the Newton polyhedron
    NC := newtonFanCones f;
    rl := unique flatten NC;
    X0 := normalToricVariety(rl, apply(NC, c -> apply(c, v -> position(rl, u -> u == v))));
    XB := makeSmooth X0;
    rB := rays XB; cB := max XB;
    smoothFanB := isSmooth XB;
    (properB, notesB) := refinesOrthantExact(rB, cB);
    compB := compatCount(f, rB, cB);
    badB := chartsSmooth(f, rB, cB);
    bdRays := select(rB, v -> any(v, c -> c == 0) and not member(v, entries id_(ZZ^n)));
    << "NONISOL\t" << nm << "\tp=" << p << "\tn=" << n << "\tw=" << toString w << "\td=" << d
       << "\tp|w_i:" << toString select(toList(0..n-1), i -> w#i % p == 0) << "\tp|d:" << (d % p == 0)
       << "\tf=" << toString f << "\tdimSing=" << dimSing << "\tnondeg=" << nondeg << "\tinitialForms=" << #ifs
       << "\tA:cones=" << #(max XA) << "\tA:isoOffVertex=" << rA#"isoOffVertex" << "\tA:proper=" << rA#"proper"
       << "\tA:compatCones=" << cA << "\tA:singularCharts=" << badA
       << "\tnewtonFan:maxCones=" << #NC << "\tnewtonFan:rays=" << toString rl
       << "\tB:rays=" << #rB << "\tB:cones=" << #cB << "\tB:smoothFan=" << smoothFanB << "\tB:proper=" << properB
       << "\tB:boundaryRaysAdded=" << #bdRays
       << "\tB:compatCones=" << compB << "\tB:singularCharts=" << badB << endl << flush;
    tot#"rows" = tot#"rows" + 1;
    if nondeg and dimSing >= 1 then (
        tot#"nonisolNondeg" = tot#"nonisolNondeg" + 1;
        if badA == 0 then tot#"A" = tot#"A" + 1;
        if cA == #(max XA) then tot#"Acompat" = tot#"Acompat" + 1;
        if compB == #cB then tot#"Bcompat" = tot#"Bcompat" + 1;
        if badB == 0 and smoothFanB and properB then tot#"B" = tot#"B" + 1)
    else (tot#"ctl" = tot#"ctl" + 1; if badB == 0 then tot#"ctlB" = tot#"ctlB" + 1));
<< "SUMMARY\tsamples=" << tot#"rows" << "\tnonIsolatedAndNondegenerate=" << tot#"nonisolNondeg"
   << "\tof these: routeA(toricResolve) smooth in every chart=" << tot#"A"
   << "\trouteA fan compatible with Newton fan=" << tot#"Acompat"
   << "\trouteB fan compatible with Newton fan=" << tot#"Bcompat"
   << "\trouteB smooth in every chart (fan smooth and proper)=" << tot#"B"
   << "\tother samples (degenerate controls)=" << tot#"ctl" << "\tof these routeB smooth in every chart=" << tot#"ctlB" << endl;
