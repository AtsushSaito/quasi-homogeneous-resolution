-- qh_run.m2 -- one test of the criteria (O) and (omega).  See qh_lib.m2 for what is computed and how.
-- usage: QH_EX=<name> QH_P=<char, 0 = QQ> [QH_BMAX=6] [QH_CPU=<cpu seconds for the b-loop>] [QH_RHS2=1] [QH_MAXSTEPS=25]
--        M2 --script scripts/qh_tests/qh_run.m2          (normally called through run_one.sh)
load (currentFileDirectory | "qh_lib.m2");
load (currentFileDirectory | "qh_examples.m2");
genv = (nm, dflt) -> if getenv nm == "" then dflt else getenv nm;
ex = getenv "QH_EX"; p = value getenv "QH_P";
bmax = value genv("QH_BMAX", "6"); cpuB = value genv("QH_CPU", "300"); rhs2 = genv("QH_RHS2", "1") == "1";
maxSteps = value genv("QH_MAXSTEPS", "25");
if not exs#?ex then (out("STATUS ERROR unknown example " | ex); exit 0);
(vnames, wts, gstr) = (exs#ex) p;
q = #vnames;
out("START " | ex | " p=" | toString p | " w=" | toString wts | " gens=" | toString gstr);

------------------------------------------------------------------ the ring R and the hypotheses
PR = (kkOf p)[apply(vnames, getSymbol), Degrees => wts];
use PR;
IR = trim ideal apply(gstr, g -> value g);
if IR == 0 then IR = ideal(0_PR);
if not isHomogeneous IR then (out "STATUS REJECTED not weighted homogeneous"; exit 0);
D = dim(PR/IR); c = q - D;
if D < 2 then (out "STATUS REJECTED dimension < 2"; exit 0);
-- "trusted" examples (see qh_examples.m2): the Jacobian criterion is too expensive; isolatedness is known from the construction
trust = if trusted#?ex then trusted#ex else null;
(iso, isoHow) = if trust =!= null then (true, "NOT machine-checked: " | trust) else isolatedCheck(PR, IR, c);
if not iso then (out(if isoHow == "full" then "STATUS REJECTED not an isolated singularity (Jacobian criterion, all minors)"
    else "STATUS UNDECIDED isolatedness not established (Jacobian criterion with a random subset of the minors)"); exit 0);
-- domain: a complete intersection with an isolated singularity and D >= 2 is normal (Serre: S2 and R1), and a normal
-- graded ring with R_0 = k is a domain; so isPrime (slow) is only called for the other small ideals.
primeHow = (if numgens IR == c then "normal by Serre's criterion (complete intersection, isolated, D >= 2)"
    else if numgens IR <= 3 then (if isPrime IR then "isPrime" else "NOT PRIME") else "kernel of a map to a domain (by construction)");
if primeHow == "NOT PRIME" then (out "STATUS REJECTED R is not a domain"; exit 0);
isCI = numgens IR == c;
degF = apply(flatten entries gens IR, f -> first degree f);
out("R: D=" | toString D | " embdim=" | toString q | " codim=" | toString c | " CI=" | toString isCI | " degrees of equations=" | toString degF
    | " sum w=" | toString sum wts | "; domain: " | primeHow | "; isolated: Jacobian criterion (" | isoHow | " minors)");

------------------------------------------------------------------ right sides, from R alone
LC = apply(toList(0..D), j -> lcData(PR, IR, j));
for j from 0 to D do out("RHS local duality: H^" | toString j | "_m(R): finite length=" | toString(LC#j#"finite")
    | " degrees " | toString(LC#j#"min") | ".." | toString(LC#j#"max") | "  sum_{n>=0}=" | toString(LC#j#"ge0") | "  sum_{n<0}=" | toString(LC#j#"lt0"));
if any(toList(0..D-1), j -> not LC#j#"finite") then (out "STATUS REJECTED H^j_m(R) not of finite length for some j < D (not isolated / not equidimensional)"; exit 0);
ext := max(apply(toList(0..D), j -> if LC#j#"max" === null then 0 else abs(LC#j#"max")) | apply(toList(0..D-1), j -> if LC#j#"min" === null then 0 else abs(LC#j#"min")));
W = max(5, ext + 3);
win = toList(-W..W);
hfR = apply(toList(0..D), j -> apply(win, n -> hilbertFunction(-n, LC#j#"E")));
-- expected weight-by-weight (finer than the criterion): H^i(X',O)_n = H^{i+1}_m(R)_n (n >= 0); H^i(X',omega)_n = H^{D-i}_m(R)_{-n} (n > 0)
lcAt = (j, n) -> if j < 0 or j > D then 0 else hilbertFunction(-n, LC#j#"E");
expO = apply(toList(1..D), i -> apply(win, n -> if n >= 0 then lcAt(i+1, n) else 0));
expW = apply(toList(1..D), i -> apply(win, n -> if n > 0 then lcAt(D-i, -n) else 0));
totO = apply(toList(1..D), i -> if i+1 > D then 0 else LC#(i+1)#"ge0");
totW = apply(toList(1..D), i -> if D-i < 0 then 0 else LC#(D-i)#"lt0");
aInv = LC#D#"max";
out("RHSTOT O " | lst totO);
out("RHSTOT W " | lst totW);
out("RHSFINE O " | lst expO);
out("RHSFINE W " | lst expW);
out("AINV " | toString aInv | (if isCI then "  (CI: sum deg - sum w = " | toString(sum degF - sum wts) | ")" else ""));

------------------------------------------------------------------ route C
smp = new HashTable from {"name" => ex, "p" => p, "vars" => vnames, "w" => wts, "gens" => gstr};
st = startState smp;
st#"dim" = D + 1;
hist = {};
while true do (
    degs := st#"degs";
    (bad, how) := if trust =!= null and st#"step" == 0 then ({}, "trusted") else singOnGoodQ st;
    if #bad > 0 then (out("STATUS NOTCOMPUTED good set not shown smooth at step " | toString(st#"step") | " (" | how | " minors)"); exit 0);
    strata := goodStrata st;
    idx := apply(strata, sig -> latIndex(degs, sig));
    rmax := if #idx == 0 then 1 else max idx;
    if rmax === infinity then (out "STATUS NOTCOMPUTED (I2) fails"; exit 0);
    if rmax == 1 then break;
    if st#"step" >= maxSteps then (out("STATUS NOTCOMPUTED more than " | toString maxSteps | " steps"); exit 0);
    top := select(#strata, i -> idx#i == rmax);
    (r, om) := charFor(degs, strata#(first top), "prime", 1);
    hist = append(hist, r);
    out("STEP " | toString(st#"step" + 1) | " r=" | toString r | " omega=" | toString om | " p|r=" | toString(p != 0 and r % p == 0) | "  cpu " | toString cpuTime());
    st = stepState(st, r, om));
out("TAG " | ex | " p=" | toString p | " steps r = " | toString hist | "  p|r at steps " | toString select(#hist, i -> p != 0 and (hist#i) % p == 0));
out("FREE: all good strata have index 1; good set smooth at every stage (" | (if trust =!= null then "step 0 " | isoHow else "Jacobian criterion") | ")");

------------------------------------------------------------------ the final ring, graded by (M, weight)
Rf = st#"R"; N = numgens Rf; degs = st#"degs"; rho = #(degs#0);
fdegs = apply(N, j -> degs#j | {if j < q then wts#j else 0});
Pol = (kkOf p)[vv_0..vv_(N-1), Degrees => fdegs];
I = (map(Pol, Rf, gens Pol)) st#"I";
if not isHomogeneous I then error "final ideal not homogeneous for (M, weight)";
dA = D + rho;
if I != 0 and dim(Pol/I) != dA then error "dimension of the final ring is not D + rank M";
sups = chiSupports st;
Bg = apply(sups, sig -> product(sig, j -> Pol_j));
Gi = monomialIdeal apply(st#"G", g -> product(g, j -> Pol_j));
uEqG = all(st#"G", g -> saturate(I + ideal Bg, product(g, j -> Pol_j)) == 1) and all(sups, sig -> isGood(st#"G", sig) or saturate(I + ideal gens Gi, product(sig, j -> Pol_j)) == 1);
out("final ring: " | toString N | " variables, " | toString numgens I | " relations, rank M = " | toString rho | "; irrelevant ideal: " | toString(#Bg)
    | " monomial generators; U_chi = G (as open sets of Spec A): " | toString uEqG);
if not uEqG then out "WARNING U_chi != G";
A = Pol^1/I;
cA = N - dA;
-- (K) top exterior power of the Kaehler differentials of A over k
F0 = Pol^(apply(N, j -> -(degree Pol_j)));
Om1 = if I == 0 then F0 else (coker map(F0, , jacobian gens I)) ** A;
if not isHomogeneous Om1 then error "Kaehler module not homogeneous";
OmK = exteriorPower(dA, Om1);
if not isHomogeneous OmK then error "top forms not homogeneous";
-- (C) canonical module, in the model ((g):I)/(g) for a regular sequence g_1..g_c among the generators of I,
-- with the explicit map  K -> C,  dv_S |-> sign * (minor of the Jacobian matrix of g on the rows not in S)
-- (eta |-> h with eta ^ dg_1 ^ .. ^ dg_c = h dv_1 ^ .. ^ dv_N).  The harness checks that the map is well defined,
-- of degree 0, and that its kernel and cokernel are killed by a power of B: then K~ = C~ on D(B), i.e. C computes
-- the cohomology of the honest top forms.  Fallback (no regular sequence found): C = Ext^c(A, Pol(-sum deg)), not compared with K.
kcIso = "not tested";
OmC = null;
if I == 0 then (OmC = Pol^{-(sum degrees Pol)}; kcIso = "true") else (
    gl := flatten entries gens I;
    reg := null;
    -- greedy search for a regular sequence among the generators (all subsets when there are few)
    if binomial(#gl, cA) <= 300 then (for sub in subsets(#gl, cA) do if codim ideal gl_sub == cA then (reg = gl_sub; break))
    else (
        cur := {};
        for g in gl do if #cur < cA and codim ideal(cur | {g}) == #cur + 1 then cur = cur | {g};
        if #cur == cA then reg = cur);
    if reg === null then (
        OmC = Ext^cA(Pol^1/I, Pol^{-(sum degrees Pol)});
        kcIso = "not tested (no regular sequence among the generators)")
    else (
        gid := ideal reg;
        Qc := if cA == numgens I then ideal(1_Pol) else gid : I;
        tsh := sum apply(reg, g -> degree g) - sum degrees Pol;
        OmC = (subquotient(gens Qc, gens gid)) ** Pol^{tsh};
        jg := jacobian matrix {reg};              -- N x c
        Ss := subsets(N, dA);
        if numgens OmK != #Ss then error "unexpected number of generators of the exterior power";
        hs := apply(Ss, S -> (
            Sc := select(N, j -> not member(j, S));
            perm := S | Sc;
            sgn := (-1)^(number(subsets(N, 2), pr -> position(perm, x -> x == pr#0) > position(perm, x -> x == pr#1)));
            sgn * det submatrix(jg, Sc, )));
        -- ((g):I)/(g) embeds in A = Pol/I when (g) is generically equal to I along V(I) (checked: some minor of jac(g) is not in I);
        -- the class of eta is the element of ((g):I)/(g) that is congruent to h modulo I.
        GQ := (gens Qc) | (gens I);
        co0 := (matrix {hs}) // GQ;
        co := co0^(toList(0..numColumns gens Qc - 1));
        if all(hs, h -> h % I == 0) then kcIso = "not tested (g not generically equal to I)"
        else if GQ * co0 != matrix {hs} then kcIso = "false (minor not in (g):I + I)" else (
            phi := map(OmC, OmK, co);
            if not isWellDefined phi then kcIso = "false (map not well defined)"
            else if not isHomogeneous phi or degree phi != toList((rho+1):0) then kcIso = "false (not of degree 0)"
            else (
                tors := Mm -> (Mm == 0) or (aI := ann Mm; all(Bg, g -> saturate(aI, g) == 1));
                kcIso = toString(tors coker phi and tors kernel phi)))));
out("omega modules: K = top exterior power of Kaehler differentials (" | toString numgens OmK | " generators); C = canonical module (" | toString numgens OmC | " generators)");
out("META " | lst {q, rho, D, W, p});
out("DEGS " | lst degrees Pol);
out("KCISO " | kcIso | "   (K~ = C~ on D(B), by the explicit map of top forms)");
kext = genv("QH_KEXT", if #hist == 0 and numgens OmK <= 15 then "1" else "0") == "1";
mods = if kext then {("O", A), ("K", OmK), ("C", OmC)} else {("O", A), ("C", OmC)};

t0 = cpuTime(); tprev = 0;
for b from 1 to bmax do (
    Bb := ideal apply(Bg, m -> m^b);
    for tm in mods do for j from 2 to D + 1 do (
        E := Ext^j(Pol^1/Bb, tm#1);
        out("POINC " | tm#0 | " " | toString b | " " | toString j | " " | lst pterms E));
    tb := cpuTime() - t0 - tprev; tprev = cpuTime() - t0;
    out("BDONE " | toString b | " cpu " | toString(cpuTime() - t0));
    -- the cost grows quickly with b: stop when the next b would clearly exceed the budget
    if b >= 2 and b < bmax and (cpuTime() - t0) + 4 * tb > cpuB then (out("b-loop stopped by the cpu budget after b = " | toString b); break));
out("END");

------------------------------------------------------------------ second method for the right side (optional)
if rhs2 then (
    prev := null; stable := false; bb := 1; t1 := cpuTime();
    while bb <= 8 and not stable and cpuTime() - t1 < 120 do (
        bb = bb + 1;
        cur := apply(toList(1..D), j -> lcDirect(PR, IR, j, bb, win));
        stable = (cur === prev); prev = cur);
    ok := prev === apply(toList(1..D), j -> hfR#j);
    -- for j = D the module is not finite: compare on the window only
    out("RHS2 direct limit Ext^j(P/(x^b), R), window " | toString(-W) | ".." | toString W | ": b up to " | toString bb | ", stable=" | toString stable
        | ", equals local duality: " | toString ok));
out("FINISHED");
