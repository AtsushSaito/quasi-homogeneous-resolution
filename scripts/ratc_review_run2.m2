-- ratc_review_run2.m2 -- same computation as ratc_review_run.m2 for rings R with several relations
-- (uses the route C implementation scripts/routec_lib.m2 of task T049, which handles ideals).
-- usage: RC_EX=<name> [RC_BMAX=4] [RC_LO=-3] [RC_HI=6] M2 --script scripts/ratc_review_run2.m2
-- The loop below is the loop of scripts/routec_run.m2 (rchoice "prime", pick "first"), without its checks.
load (currentFileDirectory | "routec_lib.m2");
genv = (nm, dflt) -> if getenv nm == "" then dflt else getenv nm;
ex = getenv "RC_EX"; bmax = value genv("RC_BMAX", "4"); lo = value genv("RC_LO", "-3"); hi = value genv("RC_HI", "6");
-- kernel of a monomial map, as strings in the given variable names
kerStrings = (p, names, wts, tvars, imgs) -> (
    T := (ZZ/p)[apply(tvars, getSymbol)];
    P := (ZZ/p)[apply(names, getSymbol), Degrees => wts];
    I := trim kernel map(T, P, apply(imgs, m -> value m));
    apply(flatten entries gens I, toString));
smps = new HashTable from {
    -- k[a,b]^{mu_5}, weights (1,2): generators a^5, a^3 b, a b^2, b^5 with deg a = 1, deg b = 3
    "cyc5_12_p5" => (5, {"x","y","z","u"}, {5,6,7,15}, {"y^2 - x*z", "z^3 - y*u", "y*z^2 - x*u"}),
    "cyc5_12_p3" => (3, {"x","y","z","u"}, {5,6,7,15}, {"y^2 - x*z", "z^3 - y*u", "y*z^2 - x*u"}),
    "wci2345a_p3" => (3, {"x","y","z","u"}, {2,3,4,5}, {"y*u + z^2 + x^4", "z*u + y^3 + x^3*y"}),
    "wci2345a_p5" => (5, {"x","y","z","u"}, {2,3,4,5}, {"y*u + z^2 + x^4", "z*u + y^3 + x^3*y"}),
    "wci2345b_p2" => (2, {"x","y","z","u"}, {2,3,4,5}, {"x^4 + x^2*z + z^2 + y*u", "x^3*y + y^3 + z*u"}),
    "twcubic_p2" => (2, {"x","y","z","u"}, {1,1,1,1}, {"x*z - y^2", "y*u - z^2", "x*u - y*z"}),
    -- NON-NORMAL: R = k[b, a^2, a*b, a^3] in k[a,b], deg a = 1, deg b = 2 (functions with d/da = 0 at the origin);
    -- X minus the vertex = plane minus the origin, normalisation k[a,b]
    "nonnormal_p3" => (3, {"x","y","z","u"}, {2,2,3,3}, null),
    "nonnormal_p2" => (2, {"x","y","z","u"}, {2,2,3,3}, null),
    -- NOT Cohen-Macaulay, dimension 3: Segre product of the cubic cone x^3+y^3+z^3 and k[s,t] (cone over E x P^1), 0 steps expected
    "segre_p5" => (5, {"x","y","z","u","v","w"}, {1,1,1,1,1,1}, "segre")
    };
sm = smps#ex; p = sm#0; vnames = sm#1; wts = sm#2;
segreStrings = (p, names) -> (
    T := (ZZ/p)[getSymbol "aa", getSymbol "bb", getSymbol "cc", getSymbol "dd", getSymbol "ee"];
    T = T/ideal(T_0^3 + T_1^3 + T_2^3);
    P := (ZZ/p)[apply(names, getSymbol)];
    I := trim kernel map(T, P, {T_0*T_3, T_0*T_4, T_1*T_3, T_1*T_4, T_2*T_3, T_2*T_4});
    apply(flatten entries gens I, toString));
gstr = if sm#3 === "segre" then segreStrings(p, vnames) else if sm#3 === null then kerStrings(p, vnames, wts, {"aa","bb"}, {"bb", "aa^2", "aa*bb", "aa^3"}) else sm#3;
smp = new HashTable from {"name" => ex, "p" => p, "vars" => vnames, "w" => wts, "gens" => gstr};
out("START " | ex | " p=" | toString p | " w=" | toString wts | " gens=" | toString gstr);
st = startState smp;
st#"dim" = dim((st#"R")/(st#"I"));
I0 = st#"I"; R0 = st#"R"; hist = {}; free = false;
while true do (
    degs := st#"degs";
    if #(singOnGood st) > 0 then (out "NOT COMPUTED: singular point on the good set (hypothesis fails)"; exit 0);
    strata := goodStrata st;
    idx := apply(strata, sig -> latIndex(degs, sig));
    rmax := if #idx == 0 then 1 else max idx;
    if rmax === infinity then (out "NOT COMPUTED: (I2) fails"; exit 0);
    if rmax == 1 then (free = true; break);
    if st#"step" >= 15 then (out "NOT COMPUTED: more than 15 steps"; exit 0);
    top := select(#strata, i -> idx#i == rmax);
    (r, om) := charFor(degs, strata#(first top), "prime", 1);
    hist = append(hist, r);
    out("STEP " | toString(st#"step" + 1) | " r=" | toString r | " omega=" | toString om | " p|r=" | toString(r % p == 0));
    st = stepState(st, r, om));
out("TAG " | ex | " p=" | toString p | "  steps r = " | toString hist | "  p|r at steps " | toString select(#hist, i -> (hist#i) % p == 0));
Rf = st#"R"; N = numgens Rf; q = #vnames; degs = st#"degs"; rho = #(degs#0);
fdegs = apply(N, j -> degs#j | {if j < q then wts#j else 0});
Pol = (ZZ/p)[vv_0..vv_(N-1), Degrees => fdegs];
I = (map(Pol, Rf, gens Pol)) st#"I";
if not isHomogeneous I then error "final ideal not homogeneous for (M, weight)";
out("final ideal: " | toString I);
sups = chiSupports st;
Bg = apply(sups, sig -> product(sig, j -> Pol_j));
Gi = monomialIdeal apply(st#"G", g -> product(g, j -> Pol_j));
out("irrelevant ideal: " | toString(#Bg) | " monomial generators; equals the monomial ideal of G: " | toString(monomialIdeal Bg == Gi)
    | "; equal modulo I: " | toString(all(st#"G", g -> saturate(I + ideal Bg, product(g, j -> Pol_j)) == 1)));
A = Pol^1/I; D = dim(Pol/I) - rho;
PR = (ZZ/p)[apply(vnames, getSymbol), Degrees => wts];
IR = (map(PR, R0, (gens PR) | {0_PR})) I0;
sigma = sum wts; c = q - D;
isCI = (numgens trim IR == c) and (numgens trim I == c);
a = if isCI then sum apply(flatten entries gens trim IR, f -> first degree f) - sigma else 0;
lcR = (j, n) -> hilbertFunction(-n, Ext^(q-j)(PR^1/IR, PR^{-sigma}));
out("R: dim " | toString D | ", weights " | toString wts | ", complete intersection: " | toString isCI | (if isCI then ", a = " | toString a else "")
    | ", dim H^1_m(R)_n (n = 0..6): " | toString apply(toList(0..6), n -> lcR(1, n)));
win = toList(lo..hi);
expO0 = apply(win, n -> hilbertFunction(n, PR^1/IR) - lcR(0, n) + lcR(1, n));      -- dim H^0(X minus v, O)_n
expO = apply(toList(1..D-1), i -> apply(win, n -> if n >= 0 then lcR(i+1, n) else 0));
expW0 = if isCI then apply(win, n -> if n > 0 then hilbertFunction(n + a, PR^1/IR) else 0) else {};
expW = if isCI then apply(toList(1..D-1), i -> apply(win, n -> if n > 0 then lcR(i+1, n + a) else 0)) else apply(toList(1..D-1), i -> {});
kap = if isCI then sum apply(flatten entries gens trim I, f -> first degrees source matrix {{f}}) - sum degrees Pol else {};
lst = L -> "[" | demark(",", apply(L, x -> if instance(x, List) or instance(x, Sequence) then lst(toList x) else toString x)) | "]";
out("META " | lst {q, rho, D, a, lo, hi, p});
out("DEGS " | lst degrees Pol);
out("KAPPA " | lst kap);
out("EXPO " | lst({expO0} | expO));
out("EXPW " | lst({expW0} | expW));
pterms = Mod -> (pp := poincare Mod; apply(listForm pp, t -> {t#1, t#0}));
out("POINC A 0 0 " | lst pterms A);
for b from 1 to bmax do (
    t0 := cpuTime();
    Bb := ideal apply(Bg, m -> m^b);
    for j from 1 to D do (
        E := Ext^j(Pol^1/Bb, A);
        out("POINC E " | toString b | " " | toString j | " " | lst pterms E));
    out("   b=" | toString b | " cpu " | toString(cpuTime() - t0)));
out("END");
