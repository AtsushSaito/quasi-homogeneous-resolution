-- T030, plane curve  f = (y^2 - x^3)^2 + x^a y   (a = 5: the curve of the task; a = 6: a companion whose
-- strict transform in the plane is singular, not only tangent).
-- usage (from the repository root):  M2 --script scripts/reembed_curve.m2 -- p=2 a=5
--   p = 0 means QQ.
-- (a) given coordinates: src toricResolve(f, {2,3}) and chartCheck on two regular fans
-- (b) coordinate changes: a finite family (see below); Newton degeneracy and chartCheck for each
-- (c) re-embedding  u = y^2 - x^3 : I = (u - (y^2 - x^3), u^2 + x^a y) in A^3, weights (4, 6, 2a+3)
load(currentFileDirectory | "reembed_lib.m2")
opt = new MutableHashTable from {"p" => 0, "a" => 5, "cap" => 300};
for s in commandLine do if match("=", s) then (k := (separate("=", s))#0; opt#k = value((separate("=", s))#1));
p = opt#"p"; a = opt#"a";
kk = if p == 0 then QQ else ZZ/p;
R = kk[x,y];
f = (y^2 - x^3)^2 + x^a*y;
uu = y^2 - x^3;
<< "CURVE\tp=" << p << "\ta=" << a << "\tf=" << toString f << endl << flush;

-- ---- invariants computed, not assumed
m = ideal(x,y);
ix = lengthAtOrigin ideal(f, x); iy = lengthAtOrigin ideal(f, y); iu = lengthAtOrigin ideal(f, uu);
ord = min apply(listForm f, pr -> sum pr#0);
-- delta at the origin.  p > 0: length of O/conductor (normalisation computed by M2).
-- p = 0: integralClosure over QQ did not return within 100 s here, so delta is taken from Milnor's formula
-- mu = 2 delta - r + 1 with r = 1 branch (r = 1 is what the C-CHECK lines below show: one reduced point).
deltaHow = "";
if p > 0 then (
    A = R/ideal f;
    cnd = conductor icMap A;
    use R;
    cndR = sub(cnd, R) + ideal f;
    delta0 = lengthAtOrigin cndR;
    deltaHow = "length of O/conductor") else (
    mu0 = lengthAtOrigin ideal jacobian ideal f;
    delta0 = mu0 / 2;
    deltaHow = "Milnor formula, mu=" | toString mu0 | ", assuming one branch");
singAff = ideal f + ideal jacobian ideal f;
<< "INV\tp=" << p << "\ta=" << a << "\torder=" << ord << "\tI(f,x)=" << ix << "\tI(f,y)=" << iy << "\tI(f,y^2-x^3)=" << iu
   << "\tdelta_at_origin=" << toString delta0 << " (" << deltaHow << ")"
   << "\tlengthSing_at_origin(Tjurina)=" << lengthAtOrigin singAff << "\tdegSing_affine=" << degree singAff << endl << flush;
-- gaps of the numerical semigroup <ix, iy, iu>
gens3 = {ix, iy, iu};
inS = n -> any(0..(n // gens3#0), i -> any(0..((n - i*gens3#0) // gens3#1), j -> (n - i*gens3#0 - j*gens3#1) % gens3#2 == 0));
gapsS = select(toList(1..200), n -> not inS n);
<< "SEMIGROUP\tp=" << p << "\ta=" << a << "\tgenerators=" << toString gens3 << "\tgcd=" << gcd gens3 << "\tgaps=" << #gapsS << "\tconductor=" << (if #gapsS > 0 then 1 + max gapsS else 0) << endl << flush;

-- ---- (a) given coordinates
dg = degenerateFaces f;
<< "A-NEWTON\tp=" << p << "\ta=" << a << "\tdegenerateFaces=" << toString dg << "\tnormals=" << toString newtonNormals2D f << endl << flush;
rsrc = toricResolve(f, {2,3});
<< "A-SRC\tp=" << p << "\ta=" << a << "\ttoricResolve(f,{2,3}).allSmooth=" << rsrc#"allSmooth" << "\tcharts=" << rsrc#"charts" << endl << flush;
(rl, cl) = fan2D newtonNormals2D f;
reportCheck("A-CHECK", {"p=" | toString p, "a=" | toString a, "fan=newton2D rays=" | toString rl}, chartCheck(ideal f, rl, cl));
(rl, cl) = fanWeighted(2, {2,3});
reportCheck("A-CHECK", {"p=" | toString p, "a=" | toString a, "fan=srcWeighted(2,3) rays=" | toString rl}, chartCheck(ideal f, rl, cl));
(rl, cl) = fan2D {{1,1},{1,2}};
reportCheck("A-CHECK", {"p=" | toString p, "a=" | toString a, "fan=without(2,3) rays=" | toString rl}, chartCheck(ideal f, rl, cl));
(rl, cl) = fan2D {{2,3},{3,4},{3,5},{4,5},{5,7},{5,8}};
reportCheck("A-CHECK", {"p=" | toString p, "a=" | toString a, "fan=finer rays=" | toString rl}, chartCheck(ideal f, rl, cl));

-- ---- (b) coordinate changes
-- family F1 ("filtered", weights (2,3)):  x -> a1 x + c1 y + c2 x^2 + c3 x y,   y -> b1 y + d1 x^2 + d2 x y
--   (over QQ: coefficients in {-1,0,1}, units +-1, and no x y terms)
-- family F2: all invertible linear maps (over F_p; over QQ entries in {-1,0,1})
F = if p == 0 then {-1_kk, 0_kk, 1_kk} else apply(p, c -> c_kk);
units = select(F, c -> c != 0);
tuples = (L, k) -> (T := {{}}; for i from 1 to k do T = flatten apply(T, t -> apply(L, e -> append(t, e))); T);
withXY = (p != 0);
fam1 = {}; fam2 = {};
for ab in tuples(units, 2) do for c in tuples(F, if withXY then 5 else 3) do (
    imgs := if withXY then {ab#0*x + c#0*y + c#1*x^2 + c#2*x*y, ab#1*y + c#3*x^2 + c#4*x*y}
            else {ab#0*x + c#0*y + c#1*x^2, ab#1*y + c#2*x^2};
    fam1 = append(fam1, ("F1", imgs)));
for mm in tuples(F, 4) do if mm#0*mm#3 - mm#1*mm#2 != 0 then fam2 = append(fam2, ("F2", {mm#0*x + mm#1*y, mm#2*x + mm#3*y}));
-- families larger than cap are sampled (fixed seed), and the log says so
setRandomSeed 20261209;
sample = (Lst, k) -> if #Lst <= k then Lst else take(random Lst, k);
<< "B-FAMILY\tp=" << p << "\ta=" << a << "\tF1 size=" << #fam1 << " (xy terms: " << withXY << ")" << "\tF2 size=" << #fam2
   << "\tcap=" << opt#"cap" << "\tF1 " << (if #fam1 <= opt#"cap" then "exhaustive" else "sampled") << "\tF2 " << (if #fam2 <= opt#"cap" then "exhaustive" else "sampled") << endl << flush;
fam = sample(fam1, opt#"cap") | sample(fam2, opt#"cap");
nNondeg = 0; nSmooth = 0; nTransExc = 0; nTried = 0; witnesses = {};
for t in fam do (
    g := (map(R, R, t#1)) f;
    nTried = nTried + 1;
    nd := (#degenerateFaces g == 0);
    if nd then nNondeg = nNondeg + 1;
    (rl, cl) = fan2D newtonNormals2D g;
    ck := chartCheck(ideal g, rl, cl);
    if ck#"smooth" then nSmooth = nSmooth + 1;
    if ck#"transverseExc" then (nTransExc = nTransExc + 1; witnesses = append(witnesses, t#1));
    if nd or ck#"transverseExc" then << "B-HIT\tp=" << p << "\ta=" << a << "\tchange=" << toString(t#1) << "\tnondegenerate=" << nd << "\ttransverseExc=" << ck#"transverseExc" << endl << flush);
<< "B-SUMMARY\tp=" << p << "\ta=" << a << "\ttried=" << nTried << "\tnondegenerate=" << nNondeg << "\tstrictTransformSmooth=" << nSmooth
   << "\tsmoothAndTransverseToExceptional=" << nTransExc << endl << flush;

-- ---- (c) re-embedding
S = kk[x,y,u];
h1 = u - (y^2 - x^3); h2 = u^2 + x^a*y;
I = ideal(h1, h2);
w3 = {ix, iy, iu};
<< "C-IDEAL\tp=" << p << "\ta=" << a << "\tI=" << toString I << "\tweights=" << toString w3
   << "\teliminates to f: " << (sub(eliminate(u, I), R) == ideal f) << endl << flush;
-- initial forms of the two generators for the weight w3 (minimum convention); if they form a regular
-- sequence they generate the initial ideal (Valabrega-Valla), and the torus test applies to them.
inW = (h, w) -> (lf := listForm h; mn := min apply(lf, pr -> wdegOf(pr#0, w)); sum apply(select(lf, pr -> wdegOf(pr#0, w) == mn), pr -> pr#1 * S_(pr#0)));
J = ideal(inW(h1, w3), inW(h2, w3));
singT = saturate(J + minors(2, jacobian J), product gens S);
<< "C-INITIAL\tp=" << p << "\ta=" << a << "\tin_w(h1)=" << toString inW(h1, w3) << "\tin_w(h2)=" << toString inW(h2, w3)
   << "\tcodim=" << codim J << "\tsingular on the torus: " << (singT != ideal 1_S) << endl << flush;
rsrc3 = toricResolveIdeal(I, w3);
<< "C-SRC\tp=" << p << "\ta=" << a << "\ttoricResolveIdeal(I," << toString w3 << ").allSmooth=" << rsrc3#"allSmooth" << "\tcharts=" << rsrc3#"charts" << endl << flush;
(rl, cl) = fanWeighted(3, w3);
reportCheck("C-CHECK", {"p=" | toString p, "a=" | toString a, "fan=srcWeighted" | toString w3 | " nrays=" | toString(#rl)}, chartCheck(I, rl, cl));
(rl, cl) = fanNewton {h1, h2};
reportCheck("C-CHECK", {"p=" | toString p, "a=" | toString a, "fan=newtonProduct nrays=" | toString(#rl) | " has w: " | toString member(w3, rl)}, chartCheck(I, rl, cl));
-- control: a regular fan in which w3 is NOT a ray (weights (2,3,6) = first divisor only)
(rl, cl) = fanWeighted(3, {2,3,6});
reportCheck("C-CONTROL", {"p=" | toString p, "a=" | toString a, "fan=srcWeighted{2,3,6} nrays=" | toString(#rl) | " has w: " | toString member(w3, rl)}, chartCheck(I, rl, cl));
<< "DONE\tp=" << p << "\ta=" << a << endl << flush;
