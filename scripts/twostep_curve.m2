-- T028: two weighted blow-ups for the plane curve  f = (y^2 - x^3)^2 + x^a y   (a = 5 or 6),
-- following Abramovich-Quek-Schober, arXiv:2507.01232v3 (sections 2-5), then the package's
-- destackification on the local toric models, and a comparison with the graph of the classical
-- embedded resolution by point blow-ups (computed here, in the same characteristic).
-- usage (from the repository root):  M2 --script scripts/twostep_curve.m2 -- p=2 a=5      (p = 0: QQ)
--
-- What is computed and what is a hand formula is said at each step; the notes
-- docs/notes-ja/two-step-2026-12-09.md repeat it.
load(currentFileDirectory | "reembed_lib.m2")
needsPackage("ToricDestackification", FileName => currentFileDirectory | "../package/ToricDestackification.m2");
opt = new MutableHashTable from {"p" => 0, "a" => 5};
for s in commandLine do if match("=", s) then (k := (separate("=", s))#0; opt#k = value((separate("=", s))#1));
p = opt#"p"; a = opt#"a";
kk = if p == 0 then QQ else ZZ/p;
tg = "p=" | toString p | "\ta=" | toString a;
R = kk[x,y];
f = (y^2 - x^3)^2 + x^a*y;
<< "CURVE\t" << tg << "\tf=" << toString f << endl << flush;

-- ===================================================================== step 1: first centre
-- AQS Def 2.1: f = y^nu + sum c_{A,b} x^A y^b, projected polyhedron = hull of A/(nu - b), b < nu;
-- delta = its vertex; solvable only if delta is an integer and in_delta(f) = (Y - lambda X^delta)^nu.
-- invariant (a1, a2) = (nu, nu delta), centre J = (y^a1, x^a2), reduced centre weights w(y) : w(x) = a2 : a1.
projDelta = (g, R2, iy) -> (          -- iy = index of the "y" variable (maximal contact direction)
    lf := listForm g; ix := 1 - iy;
    nu := min apply(lf, pr -> sum pr#0);
    lowest := select(lf, pr -> sum pr#0 == nu);
    pure := (#lowest == 1 and ((first lowest)#0)#iy == nu);      -- condition (2.1): f = Y^nu mod m^(nu+1)
    pts := apply(select(lf, pr -> (pr#0)#iy < nu), pr -> ((pr#0)#ix) / (nu - (pr#0)#iy));
    dl := min pts;
    inForm := sum apply(select(lf, pr -> (pr#0)#ix == dl * (nu - (pr#0)#iy)), pr -> pr#1 * R2_(pr#0));
    (nu, pure, dl, inForm));
(nu, pure, dl, inF) = projDelta(f, R, 1);
<< "STEP1-CENTRE\t" << tg << "\torder nu=" << nu << "\t(2.1) holds: " << pure << "\tdelta=" << toString dl << "\tdelta integer (necessary for solvable): " << (denominator dl == 1)
   << "\tin_delta(f)=" << toString inF << "\tinvariant=(" << nu << "," << toString(nu*dl) << ")" << endl << flush;
w1 = {numerator dl, denominator dl};      -- candidate (w(x), w(y)) = (denominator, numerator) of delta
wx = denominator dl; wy = numerator dl;
<< "STEP1-WEIGHTS\t" << tg << "\tw(x)=" << wx << "\tw(y)=" << wy << endl << flush;

-- weighted blow-up as a stack:  B_+ = Spec k[x1,y1,s] minus V(x1,y1),  G_m weights (wx, wy, -1),
-- x = s^wx x1, y = s^wy y1  (AQS (4.2), Construction 4.4).
B = kk[x1,y1,s];
tot = sub(f, {x => s^wx*x1, y => s^wy*y1});
e1 = min apply(listForm tot, pr -> (pr#0)#2);
f1 = tot // s^e1; assert(f1 * s^e1 == tot);
irr = ideal(x1,y1);
sing1 = saturate(ideal f1 + ideal jacobian ideal f1, irr);
tang1 = saturate(ideal(f1, s) + minors(2, jacobian ideal(f1, s)), irr);
<< "STEP1-TRANSFORM\t" << tg << "\tf(s^" << wx << " x1, s^" << wy << " y1) = s^" << e1 << " * (" << toString f1 << ")" << endl << flush;
<< "STEP1-SING\t" << tg << "\tsingular locus of V(f1) on B_+ : " << (if sing1 == ideal 1_B then "empty" else toString radical sing1)
   << "\tnon-transverse locus of V(f1) and E1={s=0} : " << (if tang1 == ideal 1_B then "empty" else toString radical tang1) << endl << flush;
-- orders at the point P0 = (x1,y1,s) = (1,1,0) of B_+ (the non-transverse locus is its G_m-orbit).
-- They are taken in the 3-dimensional regular local ring of B_+ : B_+ -> [B_+/G_m] is smooth, so the
-- orders are those on the stack (AQS, proof of Thm 1.3(3)).
P0 = ideal(x1 - 1, y1 - 1, s);
onLocus = (tang1 != ideal 1_B and isSubset(tang1, P0));
ord3 = g -> (h := sub(g, {x1 => x1 + 1, y1 => y1 + 1}); if h == 0 then infinity else min apply(listForm h, pr -> sum pr#0));
<< "STEP1-ORDER\t" << tg << "\tP0=(1,1,0) lies on the non-transverse locus: " << onLocus << "\torder of f1 at P0 (on B_+) = " << ord3 f1
   << "\tlog order (order of f1 restricted to s=0) = " << ord3 sub(f1, {s => 0}) << "\t(order before = " << nu << ")" << endl << flush;
-- WARNING recorded on purpose: the slice x1 = 1 is a mu_wx-torsor over its image, which is NOT etale when
-- p divides wx; orders read on the slice are then wrong.
sl = kk[yy1, ss];
f1s = sub(f1, {x1 => 1_sl, y1 => yy1, s => ss});
ordSl = g -> (h := sub(g, {yy1 => yy1 + 1}); min apply(listForm h, pr -> sum pr#0));
<< "STEP1-SLICE-WARNING\t" << tg << "\ton the slice x1=1 at y1=1: order of f1 = " << ordSl f1s << ", of f1 restricted to s=0 = " << ordSl sub(f1s, {ss => 0})
   << "\tslice etale over the stack: " << (p == 0 or wx % p != 0) << endl << flush;
-- stabilisers: mu_wx at (x1,y1,s)=(1,0,0) acting on (y1,s) with weights (wy,-1) mod wx; mu_wy at (0,1,0) on (x1,s) with (wx,-1) mod wy
<< "STEP1-STAB\t" << tg << "\tpoint (1,0,0): mu_" << wx << " on (y1,s) weights " << toString {wy % wx, (-1) % wx} << "  f1 there = " << toString sub(f1, {x1 => 1, y1 => 0, s => 0})
   << "\tpoint (0,1,0): mu_" << wy << " on (x1,s) weights " << toString {wx % wy, (-1) % wy} << "  f1 there = " << toString sub(f1, {x1 => 0, y1 => 1, s => 0})
   << (if p > 0 and (wx % p == 0 or wy % p == 0) then "\tp divides a weight: that stabiliser is not reduced (tame, not Deligne-Mumford)" else "") << endl << flush;

-- ===================================================================== local coordinates at P
-- On the open substack x1 y1 != 0 the G_m-action is free (gcd(wx,wy) = 1) and the invariants of
-- k[x1^+-1, y1^+-1, s] are k[A^+-1, Bc] with A = y1^wx / x1^wy, Bc = s * (monomial of weight 1).
-- (lattice argument, by hand; the identity below is checked by the machine.)
-- For (wx,wy) = (2,3):  A = y1^2/x1^3,  Bc = s y1 / x1.
assert(wx == 2 and wy == 3);
FB = frac B;
Ael = (y1_FB)^2 / (x1_FB)^3; Bel = s_FB * y1_FB / x1_FB;
Lc = kk[t, b];                        -- t = A - 1, b = Bc
kpow = 2*a + 3 - 12;                  -- exponent of s in the second term of f1
gloc = if a == 5 then t^2 + b else (1 + t) * t^2 + b^kpow;     -- = A^(kpow-1)/... see identity
-- identity:  f1 / x1^6 * A^m = gloc(A - 1, Bc)  with m = 0 (a = 5), m = 1 (a = 6)
mA = if a == 5 then 0 else 1;
lhs = (sub(f1, FB) / (x1_FB)^6) * Ael^mA;
rhs = (map(FB, Lc, {Ael - 1, Bel})) gloc;
<< "LOCAL\t" << tg << "\tA=y1^2/x1^3, b=s*y1/x1, t=A-1 :  f1/x1^6 * A^" << mA << " == " << toString gloc << " : " << (lhs == rhs)
   << "\tE1 = {b=0} near P=(t,b)=(0,0)" << endl << flush;
if lhs != rhs then error "local identity failed";
(nu2, pure2, dl2, inF2) = projDelta(gloc, Lc, 0);
<< "STEP2-AQS\t" << tg << "\tcurve at P: " << toString gloc << "\torder nu=" << nu2 << "\t(2.1) holds: " << pure2
   << (if nu2 == 1 then "\tC_red is regular at P: the AQS sequence (Thm 1.2, non-logarithmic) has ENDED after one step"
       else "\tdelta=" | toString dl2 | "\tin_delta=" | toString inF2 | "\tinvariant=(" | toString nu2 | "," | toString(nu2*dl2) | ")  second AQS centre (t^" | toString nu2 | ", b^" | toString(nu2*dl2) | ")") << endl << flush;

-- ===================================================================== step 2: second centre
-- weights from the Newton polygon of the curve at P in the coordinates (t, b) adapted to E1 = {b = 0}.
-- a = 6: this is the AQS centre.  a = 5: the curve is already regular but tangent to E1; the centre
-- (t^2, b) is the one a LOGARITHMIC version would take (AQS Remark 1.4 say they do not pursue it):
-- this step is our choice, not a statement of AQS.
nrm = newtonNormals2D gloc;
assert(#nrm == 1);
(wt, wb) = toSequence first nrm;
<< "STEP2-WEIGHTS\t" << tg << "\tw(t)=" << wt << "\tw(b)=" << wb << "\tsource: " << (if nu2 == 1 then "our logarithmic choice (tangency with E1)" else "AQS centre") << endl << flush;
B2 = kk[t1, b1, sg];
tot2 = sub(gloc, {t => sg^wt*t1, b => sg^wb*b1});
e2 = min apply(listForm tot2, pr -> (pr#0)#2);
g2 = tot2 // sg^e2; assert(g2 * sg^e2 == tot2);
irr2 = ideal(t1, b1);
unitA = 1 + sg^wt*t1;                 -- A = 1 + t must stay invertible (we are on the open set x1 y1 != 0)
satAll = J -> saturate(saturate(J, irr2), unitA);
strata = {("C2", ideal g2), ("C2,E2", ideal(g2, sg)), ("C2,E1'", ideal(g2, b1)), ("C2,E1',E2", ideal(g2, b1, sg)), ("E1',E2", ideal(b1, sg))};
<< "STEP2-TRANSFORM\t" << tg << "\tg(sg^" << wt << " t1, sg^" << wb << " b1) = sg^" << e2 << " * (" << toString g2 << ")\tE2={sg=0}, E1'={b1=0}" << endl << flush;
sncOK = true;
for st in strata do (
    (nm, J) := st;
    Js := satAll J;
    c := #(flatten entries gens J);
    bad := if Js == ideal 1_B2 then ideal 1_B2 else satAll(J + minors(c, jacobian J));
    okk := (bad == ideal 1_B2);
    -- three divisors must not meet
    if nm == "C2,E1',E2" then okk = (Js == ideal 1_B2);
    if not okk then sncOK = false;
    << "STEP2-SNC\t" << tg << "\tstratum " << nm << "\t" << (if Js == ideal 1_B2 then "empty" else "nonempty") << "\tnormal crossings there: " << okk << endl << flush);
<< "STEP2-RESULT\t" << tg << "\tC2 + E1' + E2 has simple normal crossings on the stack: " << sncOK << endl << flush;
<< "STEP2-STAB\t" << tg << "\tpoint (t1,b1,sg)=(1,0,0) [on E1' and E2]: mu_" << wt << " on (b1,sg) weights " << toString {wb % wt, (-1) % wt} << "  g2 there = " << toString sub(g2, {t1 => 1, b1 => 0, sg => 0})
   << "\tpoint (0,1,0) [on E2 and the curvette t1=0]: mu_" << wb << " on (t1,sg) weights " << toString {wt % wb, (-1) % wb} << "  g2 there = " << toString sub(g2, {t1 => 0, b1 => 1, sg => 0})
   << (if p > 0 and (wt % p == 0 or wb % p == 0) then "\tp divides a weight: that stabiliser is not reduced" else "") << endl << flush;

-- ===================================================================== destackification (package)
-- (i) after step 1 the ambient stack is toric: stacky fan with rays (1,0), (wx,wy), (0,1), labels 1.
G1 = stackyFan({{1,0},{wx,wy},{0,1}}, {1,1,1}, {{0,1},{1,2}});
destackify G1;
ch1 = resolutionChain G1;
<< "DESTACK-GLOBAL1\t" << tg << "\tstacky fan of the first weighted blow-up: smooth after destackify: " << isSmoothStackyFan G1
   << "\trays=" << toString stackyRays G1 << "\tlabels=" << toString stackyLabels G1 << "\tchain (-self-intersections of interior rays, from (1,0) to (0,1)) = " << toString ch1 << endl << flush;
-- (ii) the second centre P is not a fixed point of the torus of step 1 (it lies in the 1-dimensional
-- orbit of E1, at A = 1), so the stack after step 2 is not toric for that torus.  It is locally toric
-- at each point with non-trivial stabiliser: [A^2/mu_r] with the weights printed above, the two
-- coordinate axes being the curves named below.
localModels = {};      -- (name, r, weights, axis1 name, axis2 name)
if wx > 1 then localModels = append(localModels, ("Q1", wx, {wy % wx, (-1) % wx}, "x-axis'", "E1"));
if wy > 1 then localModels = append(localModels, ("Q2", wy, {wx % wy, (-1) % wy}, "y-axis'", "E1"));
if wt > 1 then localModels = append(localModels, ("Q3", wt, {wb % wt, (-1) % wt}, "E1", "E2"));
if wb > 1 then localModels = append(localModels, ("Q4", wb, {wt % wb, (-1) % wb}, "cuspidal curvette {t=0}'", "E2"));
chains = new MutableHashTable;
cfrac = L -> (v := 0/1; for bb in reverse L do v = 1/(bb - v); v);     -- q/r with r/q = [b1,...,bk]
for lm in localModels do (
    (nm, r, wts, ax1, ax2) := lm;
    G := basicToricStackyFan(r, wts);
    r0 := toString stackyRays G; l0 := toString stackyLabels G;
    destackify G;
    ch := resolutionChain G;
    mn := contractMinusOneCurves ch;
    -- cyclic type 1/r(1,q): q = wts_1 / wts_0 mod r
    inv0 := first select(toList(1..r-1), c -> (c * wts#0) % r == 1);
    q := (inv0 * wts#1) % r;
    hj := hirzebruchJung(r, q);
    chains#nm = (mn, ax1, ax2);
    << "DESTACK-LOCAL\t" << tg << "\t" << nm << " = [A^2/mu_" << r << "] weights " << toString wts << "\taxes: " << ax1 << " , " << ax2
       << "\tstacky fan rays " << r0 << " labels " << l0 << "\tafter destackify: smooth " << isSmoothStackyFan G << ", " << #(stackyRays G) << " rays"
       << "\tchain " << toString ch << "\tminimal " << toString mn << "\tHirzebruch-Jung 1/" << r << "(1," << q << ") = " << toString hj
       << "\tagree: " << (mn == hj or mn == reverse hj) << endl << flush);

-- ===================================================================== assemble the graph (stack side)
-- vertices: E1, E2 and the curves of the minimal chains.  Edges: chain between its two axes.
-- Self-intersections of E1, E2 on the minimal resolution of the coarse space: HAND FORMULAS
--   weighted blow-up (w1,w2) of a smooth point: E^2 = -1/(w1 w2);
--   a curve with weighted multiplicity m through the centre loses m^2/(w1 w2);
--   a curve through 1/r(1,q) whose neighbour chain is [b1..bk] (b1 next to it) loses q'/r, r/q' = [b1..bk].
V = new MutableHashTable; Ed = {}; arrows = {};
selfE1 = -1/(wx*wy) - wb^2/(wt*wb);
selfE2 = -1/(wt*wb);
cnt = 0;
attach = (nm, mn, ax1, ax2) -> (
    -- chain mn runs from ax1 to ax2
    names := apply(#mn, i -> (cnt = cnt + 1; "F" | toString cnt));
    for i from 0 to #mn - 1 do V#(names#i) = -(mn#i);
    for i from 0 to #mn - 2 do Ed = append(Ed, {names#i, names#(i+1)});
    if ax1 == "E1" or ax1 == "E2" then Ed = append(Ed, {ax1, first names});
    if ax2 == "E1" or ax2 == "E2" then Ed = append(Ed, {last names, ax2});
    if ax1 == "E1" then selfE1 = selfE1 - cfrac mn;
    if ax1 == "E2" then selfE2 = selfE2 - cfrac mn;
    if ax2 == "E1" then selfE1 = selfE1 - cfrac reverse mn;
    if ax2 == "E2" then selfE2 = selfE2 - cfrac reverse mn);
for nm in sort keys chains do attach(nm, (chains#nm)#0, (chains#nm)#1, (chains#nm)#2);
if wt == 1 then Ed = append(Ed, {"E1", "E2"});       -- E1' and E2 meet at a point with trivial stabiliser
V#"E1" = selfE1; V#"E2" = selfE2;
arrows = {"E2"};                                      -- C2 meets E2 only (STEP2-SNC), at a point with trivial stabiliser
signature = (V, Ed, arrows) -> sort apply(keys V, v -> (
    nb := select(keys V, u -> member({u,v}, Ed) or member({v,u}, Ed));
    {V#v, sort apply(nb, u -> V#u), #select(arrows, u -> u == v)}));
-- does the weighted graph blow down to the empty graph by contracting (-1)-vertices of valency <= 2?
blowsDown = (V0, Ed0) -> (
    W := new MutableHashTable from pairs V0; E := Ed0;
    while #keys W > 0 do (
        cand := select(keys W, v -> W#v == -1 and #select(E, e -> member(v, e)) <= 2);
        if #cand == 0 then return false;
        v := first sort cand;
        nb := apply(select(E, e -> member(v, e)), e -> first select(e, u -> u != v));
        for u in nb do W#u = W#u + 1;
        E = select(E, e -> not member(v, e));
        if #nb == 2 then E = append(E, nb);
        remove(W, v));
    true);
sigStack = signature(V, Ed, arrows);
<< "GRAPH-STACK\t" << tg << "\tvertices(self-int)=" << toString sort apply(keys V, v -> (v, V#v)) << "\tedges=" << toString Ed << "\tcurve at " << toString arrows
   << "\tall self-intersections integral: " << all(values V, c -> denominator(c/1) == 1) << "\tblows down to a smooth point: " << (if all(values V, c -> denominator(c/1) == 1) then blowsDown(V, Ed) else "n/a") << endl << flush;

-- ===================================================================== classical resolution (point blow-ups)
-- Blow up closed points until the total transform has simple normal crossings.  Every centre met in
-- these examples is rational over the prime field; a non-rational centre stops the computation.
C = kk[X, Y];
cV = new MutableHashTable; cE = {}; cArrows = {}; cMult = {}; nE = 0; cFail = false;
ordOf = h -> min apply(listForm h, pr -> sum pr#0);
linCoef = (h, i) -> sub(diff(C_i, h), {X => 0, Y => 0});
removeEdge = (u, v) -> (cE = select(cE, e -> not (member(u, e) and member(v, e))));
-- divs: list of (id, variable index) of the exceptional divisors through the origin
resolvePoint = (h, divs) -> (
    if sub(h, {X => 0, Y => 0}) != 0 then return;                       -- curve does not pass
    m := ordOf h;
    snc := (m == 1 and #divs <= 1 and (#divs == 0 or linCoef(h, 1 - (first divs)#1) != 0));
    if snc then (if #divs == 1 then cArrows = append(cArrows, (first divs)#0); return);
    nE = nE + 1; e := "E" | toString nE; cV#e = -1; cMult = append(cMult, m);
    for d in divs do (cV#(d#0) = cV#(d#0) - 1; cE = append(cE, {d#0, e}));
    if #divs == 2 then removeEdge((divs#0)#0, (divs#1)#0);
    -- chart 1: (X, Y) -> (X, X Y); new divisor X = 0; old divisor {Y = 0} stays {Y = 0}
    t1 := sub(h, {Y => X*Y}); h1 := t1 // X^m;
    r1 := sub(h1, {X => 0});
    if r1 != 0 then for fc in toList factor r1 do (
        q := fc#0;
        if ring q =!= C or first degree q == 0 then continue;
        if first degree q > 1 then (cFail = true; continue);
        c := - sub(q, {Y => 0}) / leadCoefficient q; c = lift(c, kk);
        newdivs := {(e, 0)} | (if c == 0 then apply(select(divs, d -> d#1 == 1), d -> (d#0, 1)) else {});
        resolvePoint(sub(h1, {Y => Y + c}), newdivs));
    -- chart 2: (X, Y) -> (X Y, Y); only its origin; new divisor Y = 0; old divisor {X = 0} stays {X = 0}
    t2 := sub(h, {X => X*Y}); h2 := t2 // Y^m;
    resolvePoint(h2, {(e, 1)} | apply(select(divs, d -> d#1 == 0), d -> (d#0, 0))));
resolvePoint(sub(f, {x => X, y => Y}), {});
sigClass = signature(cV, cE, cArrows);
<< "GRAPH-CLASSICAL\t" << tg << "\tblow-ups=" << nE << "\tmultiplicities=" << toString cMult << "\tvertices(self-int)=" << toString sort apply(keys cV, v -> (v, cV#v))
   << "\tedges=" << toString cE << "\tcurve at " << toString cArrows << "\tnon-rational centre met: " << cFail << endl << flush;
<< "COMPARE\t" << tg << "\tsignature(stack)=" << toString sigStack << "\tsignature(classical)=" << toString sigClass << "\tequal: " << (sigStack == sigClass) << endl << flush;
<< "DONE\t" << tg << endl << flush;
