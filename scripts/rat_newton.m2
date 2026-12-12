-- T015 (auxiliary): Newton polygons of the torus-visible exceptional curves of the toric resolution.
-- usage (from the repository root): M2 --script scripts/rat_newton.m2 -- <name>
-- For every exceptional ray u and every irreducible factor q of ft|_{y_u = 0} (the same recipe as toricResolve in
-- src/qh.m2, re-done here because toricResolve does not return the factors), print
--   NEWTON  name  ray  central?  p_a(plane closure)  closureSmooth  #interior lattice points of the Newton polygon of q
-- Baker's bound: the geometric genus of the curve {q = 0} is at most the number of interior lattice points of its
-- Newton polygon (used as a cited fact; valid over any field).  So "0 interior points" gives genus 0.
load(currentFileDirectory | "../src/corpus.m2")
load(currentFileDirectory | "../src/qh.m2")
name = last commandLine;
smp = corpusByName#name;
p = smp#"p"; n = smp#"n";
if n != 3 then exit 0;
R = (ZZ/p)[getSymbol "x", getSymbol "y", getSymbol "z"];
use R;
f = value smp#"f"; w = smp#"w";
-- same field extension as qhVerify
rep = qhReport(f, w);
pr = qhPredict(f, w, rep);
e = 1; for st in pr#"strata" do if st#"deg" > 0 then e = lcm(e, st#"deg");
if e > 1 then (R = (GF(p^e))[getSymbol "x", getSymbol "y", getSymbol "z"]; f = sub(f, R));
kk = coefficientRing R;
X2 = makeSmooth toricBlowup({0,1,2}, affineSpace 3, w);
rayList = rays X2; coneList = max X2;
Yr = kk[apply(n, j -> (getSymbol "yy")_j)];
isExc = v -> all(v, c -> c > 0);
monoOrder = (h, j) -> min apply(exponents h, e -> e#j);
interiorCount = (q, pu) -> (
    pts := apply(exponents q, ex -> drop(ex, {pu, pu}));
    M := transpose matrix pts;
    if rank(M - (M_{0} * matrix{toList(numColumns M : 1)})) < 2 then return 0;
    #(interiorLatticePoints convexHull M));
for u from 0 to #rayList - 1 do (
    if not isExc rayList#u then continue;
    conesU := select(coneList, sigma -> member(u, sigma));
    ftOf := sigma -> (
        V := rayList_sigma;
        g := sub(f, matrix{ apply(n, i -> product(n, j -> Yr_j^(V#j#i))) });
        g // product(n, j -> Yr_j^(min apply(exponents g, ex -> ex#j))));
    sigma0 := first conesU; pu := position(sigma0, a -> a == u);
    ft := ftOf sigma0;
    if not any(conesU, sigma -> dim(ideal ftOf sigma + ideal Yr_(position(sigma, a -> a == u))) >= 0) then continue;
    h := sub(ft, {Yr_pu => 0});
    if h == 0 then continue;
    hred := h // product(n, j -> Yr_j^(monoOrder(h, j)));
    for t in toList factor hred do (
        q := t#0;
        if ring q =!= Yr or first degree q == 0 then continue;
        others := select(toList(0..n-1), j -> j != pu);
        P2 := kk[apply(others, j -> Yr_j), getSymbol "t"];
        q2 := sub(q, P2);
        D := first degree q2;
        qh := sum apply(listForm q2, pr -> (ex := pr#0; promote(pr#1, P2) * P2_0^(ex#0) * P2_1^(ex#1) * P2_2^(D - ex#0 - ex#1)));
        << "NEWTON\t" << name << "\t" << toString rayList#u << "\t" << (rayList#u == w) << "\t" << genus ideal qh
           << "\t" << (dim(ideal qh + ideal jacobian qh) <= 0) << "\t" << interiorCount(q, pu) << "\t" << toString q << endl));
