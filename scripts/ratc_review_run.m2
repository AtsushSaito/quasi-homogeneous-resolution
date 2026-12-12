-- ratc_review_run.m2 -- direct computation of H^i(X', O) and H^i(X', omega) on a route C output,
-- compared with the predictions of docs/notes-ja/rationality-route-c-2026-12-10.md (Theorem O, Theorem omega-a).
-- usage: RC_EX=<name> RC_P=<char> [RC_MODE=prime|max|rand] [RC_PICK=first|last|rand] [RC_SEED=n]
--        [RC_BMAX=4] [RC_LO=-3] [RC_HI=6]  M2 --script scripts/ratc_review_run.m2
-- Output lines "DIRECT b=.." are the raw dimensions for the exponent b of B^[b]; "EXPECT" the prediction
-- computed from R alone; "VERDICT" compares the last b with the prediction and says whether the last two b agree.
load (currentFileDirectory | "ratc_review_lib.m2");
exs = new HashTable from {
    "plane12"  => ({"x","y"}, {1,2}, {}),
    "plane23"  => ({"x","y"}, {2,3}, {}),
    "A2w2_3_6" => ({"x","y","z"}, {2,3,6}, {}),
    "x2y3z7"   => ({"x","y","z"}, {21,14,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,7}}}),
    "E8"       => ({"x","y","z"}, {15,10,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,5}}}),
    "E6"       => ({"x","y","z"}, {4,3,6},   {{1,{3,0,0}},{1,{0,4,0}},{1,{0,0,2}}}),
    "cubic"    => ({"x","y","z"}, {1,1,1},   {{1,{3,0,0}},{1,{0,3,0}},{1,{0,0,3}}}),
    "Et8"      => ({"x","y","z"}, {1,2,3},   {{1,{6,0,0}},{1,{0,3,0}},{1,{0,0,2}}}),
    "x3y3z6"   => ({"x","y","z"}, {2,2,1},   {{1,{3,0,0}},{1,{0,3,0}},{1,{0,0,6}}}),            -- a = 1
    "x4y4z8"   => ({"x","y","z"}, {2,2,1},   {{1,{4,0,0}},{1,{0,4,0}},{1,{0,0,8}}}),            -- a = 3
    "x3y4z12"  => ({"x","y","z"}, {4,3,1},   {{1,{3,0,0}},{1,{0,4,0}},{1,{0,0,12}}}),           -- a = 4
    "x2y5z5"   => ({"x","y","z"}, {5,2,2},   {{1,{2,0,0}},{1,{0,5,0}},{1,{0,0,5}}}),            -- a = 1
    "w469"     => ({"x","y","z"}, {4,6,9},   {{1,{9,0,0}},{1,{0,6,0}},{1,{0,0,4}}}),            -- a = 17
    "3fold"    => ({"x","y","z","w"}, {3,3,3,2}, {{1,{2,0,0,0}},{1,{0,2,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}),
    "3f5_10"   => ({"x","y","z","w"}, {2,2,2,1}, {{1,{5,0,0,0}},{1,{0,5,0,0}},{1,{0,0,5,0}},{1,{0,0,0,10}}}),  -- a = 3
    "3f4_8"    => ({"x","y","z","w"}, {2,2,2,1}, {{1,{4,0,0,0}},{1,{0,4,0,0}},{1,{0,0,4,0}},{1,{0,0,0,8}}}),   -- a = 1
    "3f3_6"    => ({"x","y","z","w"}, {2,2,2,1}, {{1,{3,0,0,0}},{1,{0,3,0,0}},{1,{0,0,3,0}},{1,{0,0,0,6}}})    -- a = -1
    };
ex = getenv "RC_EX"; p = value getenv "RC_P";
genv = (nm, dflt) -> if getenv nm == "" then dflt else getenv nm;
mode = genv("RC_MODE", "prime"); pick = genv("RC_PICK", "first");
if getenv "RC_SEED" != "" then setRandomSeed value getenv "RC_SEED";
bmax = value genv("RC_BMAX", "4"); lo = value genv("RC_LO", "-3"); hi = value genv("RC_HI", "6");
e = exs#ex; vnames = e#0; wts = e#1; trms = e#2;
st = runExample(ex, p, vnames, wts, trms, mode, pick, 40);
if st === null then (out "NOT COMPUTED: hypothesis rejected"; exit 0);
steps = st#"hist";
out("TAG " | ex | " p=" | toString p | " " | mode | "/" | pick | "  steps r = " | toString apply(steps, h -> h#2)
    | "  p|r at steps " | toString select(#steps, i -> p != 0 and (steps#i#2) % p == 0));
(Pol, F) = gradedRing(st, wts);
rho = numRows st#"D"; N = numgens Pol; q = #vnames;
Bg = irrelevantGens(st, Pol);
gI = goodIdeal(st, Pol);
out("irrelevant ideal: " | toString(#Bg) | " monomial generators; equals the monomial ideal of G (note 3.1): "
    | toString(monomialIdeal Bg == gI));
A = if F == 0 then Pol^1 else Pol^1/ideal F;
D = if F == 0 then q else q - 1;
-- predictions from R alone
PR = (kkOf p)[apply(vnames, getSymbol), Degrees => wts];
FR = polyOf(PR, apply(trms, t -> {t#0, t#1}));
IR = ideal FR; sigma = sum wts; dF = if FR == 0 then 0 else first degree FR; a = dF - sigma;
out("R: dim " | toString D | ", weights " | toString wts | ", deg f = " | toString dF | ", a = " | toString a);
win = toList(lo..hi);
expO = apply(toList(1..D-1), i -> apply(win, n -> if n >= 0 then lcR(PR, IR, i+1, n) else 0));
expW = apply(toList(1..D-1), i -> apply(win, n -> if n > 0 then lcR(PR, IR, i+1, n + a) else 0));
expW0 = apply(win, n -> if n > 0 then hilbertFunction(n + a, PR^1/IR) else 0);
expO0 = apply(win, n -> hilbertFunction(n, PR^1/IR));
out("EXPECT weights n = " | toString lo | ".." | toString hi);
for i from 1 to D-1 do out("EXPECT O     i=" | toString i | ": " | toString(expO#(i-1)) | "   (dim [H^" | toString(i+1) | "_m(R)]_n, n >= 0)");
for i from 1 to D-1 do out("EXPECT omega i=" | toString i | ": " | toString(expW#(i-1)) | "   (dim H^" | toString(i+1) | "_m(R)_{n+a}, n > 0)");
out("EXPECT O     i=0: " | toString expO0 | "   (dim R_n; R normal)");
out("EXPECT omega i=0: " | toString expW0 | "   (dim R_{n+a}, n > 0)");
zeroM = toList(rho:0);
kap = (if F == 0 then toList((rho+1):0) else first degrees source matrix {{F}}) - sum degrees Pol;   -- deg F - sum deg v
degO = apply(win, n -> zeroM | {n});
degW = apply(win, n -> apply(rho, l -> kap#l) | {kap#rho - a + a + n - (kap#rho - a)});
-- weight part of kap is a (= wt F - sigma); the weight-n part of omega sits in A-degree (kap_M, a + n)
degW = apply(win, n -> apply(rho, l -> kap#l) | {a + n});
if kap#rho != a then error "weight of the residue generator is not -a";
-- The graded pieces are NOT extracted with `basis` (too slow with 10 variables and this multigrading).
-- We emit the numerator of the Hilbert series (poincare) of each Ext module; scripts/ratc_review_count.py
-- then computes dim E_d = sum_e c_e * #{monomials of Pol of degree d - e} by enumerating the exponents of the
-- generators x_1..x_q of R (the exponents of s and of the tau_k are then determined: their degrees are a Z-basis of M).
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
