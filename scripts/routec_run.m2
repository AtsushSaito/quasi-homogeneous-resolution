-- routec_run.m2 -- task T049: run "route C" (lean/PLAN-scheme-M.md §3) on one sample.
-- usage (repo root):  M2 --script scripts/routec_run.m2 -- name=E8_p5 [phase=iter|charts|exc]
--        [maxsteps=25] [stopat=K] [rchoice=max|prime] [umult=1] [pick=first|last] [elim=0|1] [list=1]
--        [ext=e] [prunecert=0|1]
-- prunecert=1  : NOT in the plan: after each step keep only a subfamily of the certificates Lambda that
--                still certifies every maximal non-good subset (the plan's Lambda has 2^(k+1)-1 elements
--                after k steps)
-- phase=iter   : the loop, the invariants at every stage, final slice charts + Jacobian criterion
-- phase=charts : the loop, then for every chart the degree-0 ring from a Hilbert basis (4ti2) and the
--                Jacobian criterion on its presentation (independent of the slice)
-- phase=exc    : the loop, then the components of the fibre over the vertex and their incidences
-- phase=deg0   : the loop, then the degree-0 monomials of the final ring (A_0 = R)
-- stopat=K     : stop after K steps even if the action is not free (control experiment)
-- Every line of output is flushed; a time limit is imposed by the caller (scripts/routec_run.sh).
load (currentFileDirectory | "routec_lib.m2");
load (currentFileDirectory | "routec_samples.m2");

args = new MutableHashTable from {"name" => null, "phase" => "iter", "maxsteps" => "25", "stopat" => "-1",
    "rchoice" => "max", "umult" => "1", "pick" => "first", "elim" => "0", "list" => "0", "ext" => "1", "prunecert" => "0"};
for a in scriptCommandLine do (m := regex("^([a-z]+)=(.*)$", a); if m =!= null then args#(substring(m#1, a)) = substring(m#2, a));
if args#"list" == "1" then (for s in routecSamples do out("JOB " | s#"name"); exit 0);
smp = routecByName#(args#"name");
maxsteps = value(args#"maxsteps"); stopat = value(args#"stopat"); umult = value(args#"umult");
tag = smp#"name";
out tab {"START", tag, "p=" | toString(smp#"p"), "w=" | toString(smp#"w"), "gens=" | toString(smp#"gens"),
    "phase=" | args#"phase", "rchoice=" | args#"rchoice", "umult=" | args#"umult", "pick=" | args#"pick", "stopat=" | args#"stopat", "prunecert=" | args#"prunecert"};

T0 = cpuTime();
st = startState smp;
st#"dim" = dim((st#"R")/(st#"I"));
I0 = st#"I"; R0 = st#"R";
prevMeasure = null; measureOK = true; free = false; failNote = "";
history = {};

while true do (
    t0 := cpuTime();
    R := st#"R"; N := numgens R; degs := st#"degs";
    (rho, p0) := snfData(degs, #(degs#0));
    dimNow := dim(R/(st#"I"));
    strata := goodStrata st; finalStrata = strata;
    idx := apply(strata, sig -> latIndex(degs, sig));
    rmax := if #idx == 0 then 1 else max idx;
    top := select(#strata, i -> idx#i == rmax);
    lats := {};
    if rmax =!= infinity and rmax > 1 then for i in top do (
        Lm := image transpose matrix degs_(strata#i);
        if not any(lats, l -> l == Lm) then lats = append(lats, Lm));
    sing := singOnGood st;
    if st#"step" == 0 then out tab {"A4", tag, "singular locus of R[s] meets D(x_i) for no generator x_i of R (isolated singularity): " | toString(#sing == 0)};
    (ncert, certbad) := certFailures st;
    meas := (rmax, #lats);
    drop := if prevMeasure === null then "-" else if rmax === infinity then "n/a"
        else toString(rmax < prevMeasure#0 or (rmax == prevMeasure#0 and #lats < prevMeasure#1));
    if drop == "false" then measureOK = false;
    out tab {"STAGE", tag, "step=" | toString(st#"step"), "N=" | toString N, "rank=" | toString rho,
        "dim=" | toString dimNow, "dimPredicted=" | toString(st#"dim"), "numgensI=" | toString numgens st#"I",
        "goodStrataNonempty=" | toString(#strata), "rmax=" | toString rmax, "nTopLattices=" | toString(#lats),
        "measureDropped=" | drop, "singOnGood=" | (if #sing == 0 then "none" else demark(" ", apply(sing, g -> fmtSig(st, g)))),
        "I3maximalNonGood=" | toString ncert, "I3withoutCertificate=" | toString(#certbad),
        "chi=" | toString(st#"chi"), "nLambda=" | toString(#(st#"Lambda")), "sec=" | toString(cpuTime() - t0)};
    out tab {"GOOD", tag, "step=" | toString(st#"step"), "vars=" | demark(",", st#"names"), "degs=" | toString degs, "G=" | fmtG st};
    out tab {"IDEAL", tag, "step=" | toString(st#"step"), toString st#"I"};
    prevMeasure = meas;
    if rmax === infinity then (
        failNote = "I2 fails: a nonempty good stratum has a stabiliser lattice of smaller rank: " |
            demark(" ", apply(select(#strata, i -> idx#i === infinity), i -> fmtSig(st, strata#i)));
        out tab {"FAIL", tag, failNote}; break);
    if rmax == 1 then (free = true; break);
    if st#"step" == stopat then (out tab {"STOPAT", tag, "stopped by stopat with rmax=" | toString rmax}; break);
    if st#"step" >= maxsteps then (failNote = "no termination within " | toString maxsteps | " steps";
        out tab {"FAIL", tag, failNote}; break);
    i0 := if args#"pick" == "last" then last top else first top;
    sig0 := strata#i0;
    (r, om) := charFor(degs, sig0, args#"rchoice", umult);
    out tab {"STEP", tag, "step=" | toString(st#"step" + 1), "P0=" | fmtSig(st, sig0), "indexP0=" | toString rmax,
        "r=" | toString r, "omega=" | toString om, "p|r=" | toString(r % (smp#"p") == 0)};
    history = append(history, (r, r % (smp#"p") == 0));
    st2 := stepState(st, r, om);
    if args#"elim" == "1" then (
        te := cpuTime();
        (E, K, imgs) := stepElim(st, r, om);
        K2 := sub(st2#"I", apply(numgens st2#"R", i -> (st2#"R")_i => imgs#i));
        out tab {"ELIM", tag, "step=" | toString(st2#"step"), "saturation==elimination:" | toString(ideal K == K2), "sec=" | toString(cpuTime() - te)});
    if args#"prunecert" == "1" then pruneLambda st2;
    st = st2);

-- ---------------------------------------------------------------- final stage
R = st#"R"; N = numgens R; degs = st#"degs"; chiF = st#"chi";
(rho, p0) = snfData(degs, #(degs#0));
-- Lemma 1 for this instance: (I3) holds for all maximal non-good subsets (STAGE line) and lambda(chiF) > 0
lamPos = all(st#"Lambda", l -> dot(l, chiF) > 0);
(ncertF, certbadF) = certFailures st;
lemma1 = lamPos and #certbadF == 0;
-- G inside U_chi, combinatorially: chiF lies in the cone of deg(g) for every generator g of the good ideal
inCone = g -> (
    b := transpose matrix {apply(chiF, c -> c_QQ)};
    m := sub(transpose matrix degs_g, QQ);
    rk := rank m;
    if rank(m | b) != rk then return false;
    any(subsets(g, rk), sg -> (
        ms := sub(transpose matrix degs_sg, QQ);
        rank ms == rk and all(flatten entries solve(ms, b), e -> e >= 0))));
gInU = all(st#"G", inCone);
-- direct computation of the minimal supports of chiF (only when the number of subsets is small)
direct = "not computed";
if N <= 11 then (
    sups = chiSupports st;
    Bchi = ideal apply(sups, sig -> product(sig, a -> R_a));
    Gi = ideal apply(st#"G", g -> product(g, a -> R_a));
    direct = "U_chi in G:" | toString all(sups, sig -> isGood(st#"G", sig)) | ", monomial ideals equal:" | toString(Bchi == Gi)
        | ", equal mod I:" | toString(all(st#"G", g -> saturate(st#"I" + Bchi, product(g, a -> R_a)) == 1)));
Bid = ideal apply(st#"G", g -> product(g, a -> R_a));
-- (I4): the support of every tracked monomial x_i s^{w_i} generates M
i4 = all(st#"track", a -> latIndex(degs, positions(a, e -> e > 0)) == 1);
-- A_0: the tracked monomials satisfy exactly the relations of R
q = st#"q";
Ro = (coefficientRing R)[apply(take(st#"names", q), getSymbol)];
kerTrack = kernel map(R/(st#"I"), Ro, apply(st#"track", a -> R_a));
a0 = kerTrack == (map(Ro, R0, (gens Ro) | {0_Ro})) I0;
out tab {"FINAL", tag, "steps=" | toString(st#"step"), "free=" | toString free, "measureAlwaysDropped=" | toString measureOK,
    "nCharts=" | toString(#(st#"G")), "Lemma1(I3 and lambda(chi)>0)=" | toString lemma1, "G in U_chi=" | toString gInU,
    "directUchi=" | direct, "I4 units=" | toString i4, "trackedRelations==I_R:" | toString a0, "chi=" | toString chiF,
    "rList=" | toString apply(history, h -> h#0), "anyP|r=" | toString any(history, h -> h#1), "sec=" | toString(cpuTime() - T0)};

needsPackage "FourTiTwo";
-- degree-0 part of A_f, f = prod sigma, from a Hilbert basis (4ti2) of the degree-0 monoid of
-- k[x_i, xb_j] (xb_j = inverse of the j-th variable of sigma); presentation as a kernel; Jacobian criterion.
chartHB = (st, sig) -> (
    R := st#"R"; N := numgens R; degs := st#"degs";
    k := #sig;
    A := transpose matrix (degs | apply(sig, i -> -(degs#i)));
    H := entries hilbertBasis A;
    triv := apply(k, j -> apply(N + k, c -> if c == sig#j or c == N + j then 1 else 0));
    H = select(H, h -> not member(h, triv));
    nH0 := #H;
    -- remove redundant generators.  Modulo x_i * xb_i = 1 an element is (Laurent exponent on sigma,
    -- exponent "oth" on the other variables), and every degree-0 Laurent monomial with oth >= 0 lies
    -- in the monoid.  So h is redundant if another generator g has 0 != oth(g) <= oth(h), oth(g) != oth(h)
    -- (then h/g is in the monoid and smaller), or oth(g) = oth(h) (then h = g * unit; units are kept).
    oth := h -> apply(select(N, c -> not member(c, sig)), c -> h#c);
    isU := h -> all(oth h, e -> e == 0);
    Hu := select(H, isU); Hn := select(H, h -> not isU h);
    Hn = select(Hn, h -> not any(Hn, g -> oth g != oth h and all(#(oth h), c -> (oth g)#c <= (oth h)#c)));
    seen := {}; Hn = select(Hn, h -> if member(oth h, seen) then false else (seen = append(seen, oth h); true));
    H = Hu | Hn;
    T := (coefficientRing R)[(symbol xa)_0..(symbol xa)_(N-1), (symbol xb)_0..(symbol xb)_(k-1)];
    J := sub(st#"I", apply(N, i -> R_i => T_i)) + ideal apply(k, j -> T_(sig#j) * T_(N+j) - 1);
    U := (coefficientRing R)[(symbol uu)_0..(symbol uu)_(#H-1)];
    K := kernel map(T/J, U, apply(H, h -> T_h));
    -- remove generators that are polynomials in the others (minimalPresentation), then the Jacobian criterion
    Q := minimalPresentation(U/K);
    (d, sm) := jacSmooth(ambient Q, ideal Q);
    (sm, tab {"hilbertBasis=" | toString nH0, "generatorsKept=" | toString(#H), "units=" | toString(#Hu), "dim=" | toString d,
        "numgensKernel=" | toString numgens K, "embDimAfterPruning=" | toString numgens ambient Q, "smooth=" | toString sm}));


-- a subset beta of sig with |beta| = rank M and deg(beta) a Z-basis of M, or null
basisIn = sig -> (
    if #sig < rho then return null;
    for bt in subsets(sig, rho) do if latIndex(degs, bt) == 1 then return bt;
    null);
-- singular locus of the slice A/(x_i - 1 : i in beta) outside V(prod rest): is it empty?
-- (A_f)_0 for f = prod(beta) * prod(rest) is the localisation of the slice at prod(rest).
sliceSmoothOn = (bt, rest) -> (
    (Sl, K) := sliceChart(st, bt);
    oth := select(N, i -> not member(i, bt));
    loc := product(rest, i -> Sl_(position(oth, j -> j == i)));
    d := if K == 0 then numgens Sl else dim(Sl/K);
    if K == 0 then return (d, true, K);
    Js := K + minors(numgens Sl - d, jacobian K);
    (d, saturate(Js, loc) == 1, K));

-- charts D(g), g a generator of the good ideal (all inside U_chi if "G in U_chi" is true)
nSm = 0; nSing = 0; nEmpty = 0; nHBs = 0; nHBsing = 0;
charts = {};
for g in st#"G" do (
    t0 := cpuTime();
    if saturate(st#"I", product(g, a -> R_a)) == 1 then (nEmpty = nEmpty + 1; out tab {"CHART", tag, fmtSig(st, g), "empty chart"}; continue);
    charts = append(charts, g);
    bt := basisIn g;
    if bt =!= null then (
        (d, sm, K) := sliceSmoothOn(bt, select(g, i -> not member(i, bt)));
        if sm then nSm = nSm + 1 else nSing = nSing + 1;
        out tab {"CHART", tag, fmtSig(st, g), "slice at " | fmtSig(st, bt), "dim=" | toString d, "smooth=" | toString sm,
            "ideal=" | toString K, "sec=" | toString(cpuTime() - t0)})
    else (
        -- cover D(g) by D(prod sigma'), sigma' the minimal nonempty strata containing g
        above := select(finalStrata, s -> isSubset(g, s));
        above = select(above, s -> not any(above, s2 -> s2 != s and isSubset(s2, s)));
        res := apply(above, s -> (b2 := basisIn s; if b2 === null then (s, null, null) else (
            (d, sm, K) := sliceSmoothOn(b2, select(s, i -> not member(i, b2))); (s, b2, sm))));
        if all(res, x -> x#1 =!= null) then (
            sm := all(res, x -> x#2);
            if sm then nSm = nSm + 1 else nSing = nSing + 1;
            out tab {"CHART", tag, fmtSig(st, g), "index=" | toString latIndex(degs, g), "covered by " | toString(#res) | " strata charts, slices at " |
                demark(" ", apply(res, x -> fmtSig(st, x#1))), "smooth=" | toString sm, "sec=" | toString(cpuTime() - t0)})
        else (
            (sm, txt) := chartHB(st, g);
            if sm then nHBs = nHBs + 1 else nHBsing = nHBsing + 1;
            out tab {"CHART", tag, fmtSig(st, g), "index=" | toString latIndex(degs, g), "no slice; Hilbert basis: " | txt,
                "sec=" | toString(cpuTime() - t0)})));
out tab {"RESULT", tag, "steps=" | toString(st#"step"), "free=" | toString free, "charts=" | toString(#(st#"G")), "empty=" | toString nEmpty,
    "sliceSmooth=" | toString nSm, "sliceSingular=" | toString nSing, "hbSmooth=" | toString nHBs, "hbSingular=" | toString nHBsing,
    "allChartsSmooth=" | toString(nSing == 0 and nHBsing == 0), "fail=" | failNote, "sec=" | toString(cpuTime() - T0)};

-- ---------------------------------------------------------------- phase charts: degree-0 ring by a Hilbert basis, all charts
if args#"phase" == "charts" then (
    nh = 0; nhs = 0;
    for sig in charts do (
        t0 := cpuTime();
        (sm, txt) := chartHB(st, sig);
        nh = nh + 1; if sm then nhs = nhs + 1;
        out tab {"CHARTHB", tag, fmtSig(st, sig), txt, "sec=" | toString(cpuTime() - t0)});
    out tab {"RESULTHB", tag, "charts=" | toString nh, "smooth=" | toString nhs, "singular=" | toString(nh - nhs)});

-- ---------------------------------------------------------------- phase exc: fibre over the vertex
if args#"phase" == "exc" then (
    t0 = cpuTime();
    ext = value(args#"ext");
    -- ext=e: components over GF(p^e) instead of the prime field
    if ext > 1 then (
        Rx = GF((smp#"p")^ext)[apply(st#"names", getSymbol)];
        toRx = map(Rx, R, gens Rx);
        st#"I" = toRx st#"I"; Bid = toRx Bid; R = Rx);
    E = st#"I" + ideal apply(st#"track", a -> R_a);
    Es = saturate(E, Bid);
    comps = minimalPrimes Es;
    out tab {"EXC", tag, "field=GF(" | toString(smp#"p") | "^" | args#"ext" | ")", "components=" | toString(#comps), "dims(after quotient)=" | toString apply(comps, P -> dim(R/P) - rho),
        "sec=" | toString(cpuTime() - t0)};
    for i from 0 to #comps - 1 do out tab {"EXCCOMP", tag, i, toString comps#i};
    edges = {};
    for i from 0 to #comps - 1 do for j from i+1 to #comps - 1 do (
        Q := saturate(comps#i + comps#j, Bid);
        if Q != 1 then (
            mp := minimalPrimes Q;
            edges = append(edges, (i, j));
            out tab {"EXCEDGE", tag, i, j, "orbits(over this field)=" | toString(#mp), "dims=" | toString apply(mp, P -> dim(R/P) - rho)}));
    triple = 0;
    for i from 0 to #comps - 1 do for j from i+1 to #comps - 1 do for l from j+1 to #comps - 1 do
        if saturate(comps#i + comps#j + comps#l, Bid) != 1 then triple = triple + 1;
    val = apply(#comps, i -> #select(edges, e -> e#0 == i or e#1 == i));
    out tab {"EXCGRAPH", tag, "field=GF(" | toString(smp#"p") | "^" | args#"ext" | ")", "curves=" | toString(#comps), "edges=" | toString(#edges), "valencies=" | toString sort val,
        "triplePoints=" | toString triple, "sec=" | toString(cpuTime() - t0)});
-- ---------------------------------------------------------------- phase deg0: A_0 = R
-- Hilbert basis of the monoid of degree-0 monomials of k[v_0..v_{N-1}]; it should be exactly the set of the
-- tracked monomials x_i s^{w_i}.  Together with "trackedRelations==I_R" this says A_0 = R.
if args#"phase" == "deg0" then (
    H0 = entries hilbertBasis transpose matrix degs;
    out tab {"DEG0", tag, "steps=" | toString(st#"step"), "hilbertBasis=" | toString(#H0), "tracked=" | toString(#(st#"track")),
        "hilbertBasis==tracked:" | toString(set H0 === set(st#"track")), "trackedRelations==I_R:" | toString a0});
out tab {"END", tag, "phase=" | args#"phase", "sec=" | toString(cpuTime() - T0)};
