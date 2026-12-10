-- routec_review_lib.m2 -- task T048 (adversarial review of docs/notes-ja/route-c-proof-2026-12-10.md).
-- Independent re-implementation of the "route C" step for A = k[gens]/(F) (one relation, or F = 0).
-- Written from the note's definitions only; does not load scripts/routec_lib.m2 (T049).
-- STATUS: experiment.  Passing asserts are evidence on the listed examples, nothing more.
--
-- A state is a HashTable with
--   p      characteristic (0 = QQ)
--   names  generator names
--   D      rho x N integer matrix; column j = degree of generator j in a basis of M (columns span ZZ^rho)
--   terms  list of {coefficient, exponent list}: the relation F (empty list = polynomial ring)
--   q      number of original generators f_1..f_q of R (indices 0..q-1); index q is s
--   hist   list of {Nold, omega list, r} for the steps done
--   chi    list (length rho);  Lam  list of linear forms (lists of length rho)
--   rhoT   exponent lists of the images of rho_i = f_i s^{d_i} (the set "Rho" of (I4))
-- A stratum is a sorted list K of generator indices = the generators NOT in P.

out = line -> (stdio << line << endl << flush;);
kkOf = p -> if p == 0 then QQ else ZZ/p;
mkR = (p, N) -> (kkOf p)[vv_0..vv_(N-1)];
supp = e -> select(#e, j -> e#j != 0);
dotL = (a, b) -> sum(#a, i -> a#i * b#i);
colL = (D, j) -> flatten entries D_{j};
polyOf = (R, terms) -> if #terms == 0 then 0_R else
    sum(terms, t -> (t#0)_R * product(#(t#1), j -> (R_j)^(t#1#j)));
showMon = (names, e) -> (
    L := select(#e, j -> e#j != 0);
    if #L == 0 then "1" else demark("*", apply(L, j -> if e#j == 1 then names#j else names#j | "^" | toString(e#j))));
showF = st -> if #(st#"terms") == 0 then "0" else
    demark(" + ", apply(st#"terms", t -> (if t#0 == 1 then "" else toString(t#0) | "*") | showMon(st#"names", t#1)));
showK = (st, K) -> "{" | demark(",", apply(K, j -> st#"names"#j)) | "}";

-- a stratum K is realised (some homogeneous prime has exactly the generators of K outside it)
-- iff F restricted to K is 0 or has at least 2 terms (a non-monomial Laurent polynomial is a non-unit).
realised = (terms, K) -> (#terms == 0) or (#select(terms, t -> isSubset(supp(t#1), K)) != 1);

-- index of the column span of D_K in ZZ^rho (infinity if the rank drops)
idxOf = (D, K) -> (
    rho := numRows D;
    if #K < rho then return infinity;
    S := smithNormalForm(D_K, ChangeMatrix => {false, false});
    d := apply(rho, i -> S_(i,i));
    if any(d, e -> e == 0) then infinity else product(d, abs));

-- P of Lemma S2 as a stratum of the previous pair
pullK = (h, K) -> (
    Nold := h#0; om := h#1; tauIn := member(Nold, K);
    select(K, i -> i < Nold and (om#i == 0 or tauIn)));

-- membership in G, by the recursive definition of G'' (note section 4)
inG = (hist, q, K) -> (
    if #hist == 0 then any(K, i -> i < q)
    else (
        h := last hist; Nold := h#0; om := h#1;
        if not any(K, i -> i < Nold and om#i != 0) then false
        else inG(drop(hist, -1), q, pullK(h, K))));

-- does the singular locus V(F, dF) meet the stratum K ?
singMeets = (R, F, jac, K) -> (
    if F == 0 then return false;
    N := numgens R;
    phi := map(R, R, apply(N, j -> if member(j, K) then R_j else 0_R));
    J := ideal(phi F) + phi jac;
    if J == 0 then return true;
    m := if #K == 0 then 1_R else product(K, j -> R_j);
    J1 := saturate(J, m);
    not (1_R % J1 == 0));

startState = (p, vars, w, terms) -> (
    q := #vars;
    tt := select(apply(terms, t -> {t#0, t#1 | {0}}), t -> p == 0 or (t#0) % p != 0);
    new HashTable from {
        "p" => p, "names" => vars | {"s"}, "D" => matrix {w | {-1}}, "terms" => tt, "q" => q,
        "hist" => {}, "chi" => {1}, "Lam" => {{1}},
        "rhoT" => apply(q, i -> apply(q+1, j -> if j == i then 1 else if j == q then w#i else 0))});

-- all realised strata, with G-membership and index
strataOf = st -> (
    N := numColumns st#"D";
    L := select(subsets N, K -> realised(st#"terms", K));
    apply(L, K -> (K, inG(st#"hist", st#"q", K))));

-- distinct lattices among D_K, K in a list
distinctLattices = (D, Ks) -> (
    reps := {};
    for K in Ks do (
        I := image D_K;
        if not any(reps, J -> J == I) then reps = append(reps, I));
    #reps);

-- measure (r_max, |N|) and the list of strata of G with maximal index
measure = st -> (
    D := st#"D";
    GS := select(strataOf st, x -> x#1);
    idx := apply(GS, x -> idxOf(D, x#0));
    if any(idx, e -> e === infinity) then error "infinite index on G: (I2) fails";
    rmax := max idx;
    top := apply(select(#GS, i -> idx#i == rmax), i -> GS#i#0);
    (rmax, if rmax == 1 then 0 else distinctLattices(D, top), top));

smallestPrime = n -> (d := 2; while n % d != 0 do d = d + 1; d);
divisorsGt1 = n -> select(toList(2..n), d -> n % d == 0);

-- choose (r, c): omega-bar(m) = c.m mod r, surjective onto ZZ/r, zero on the lattice of K0
chooseOmega = (D, K0, mode) -> (
    rho := numRows D;
    (S, U, V) := smithNormalForm(D_K0);
    s := apply(rho, i -> abs S_(i,i));
    cand := select(rho, i -> s#i > 1);
    r := 0; b := {};
    if mode == "prime" then (
        i := first cand; r = smallestPrime(s#i); b = apply(rho, l -> if l == i then 1 else 0))
    else if mode == "max" then (
        i = first select(cand, l -> s#l == max s); r = s#i; b = apply(rho, l -> if l == i then 1 else 0))
    else (
        ok := false;
        while not ok do (
            i = cand#(random(#cand));
            dv := divisorsGt1(s#i);
            r = dv#(random(#dv));
            b = apply(rho, l -> (stp := r // gcd(r, s#l); stp * random(r // stp)));
            ok = (gcd(append(b, r)) == 1)));
    c := apply(rho, a -> (sum(rho, l -> b#l * U_(l,a))) % r);
    for j in K0 do if dotL(c, colL(D, j)) % r != 0 then error "omega-bar does not kill M_P0";
    if gcd(append(apply(numColumns D, j -> dotL(c, colL(D, j)) % r), r)) != 1 then error "omega-bar not surjective";
    (r, c));

ceilDiv = (a, b) -> (a + b - 1) // b;

-- one step A -> A''.  Returns the new state.  Checks (d), (e), (g) on all realised strata.
doStep = (st, K0, r, c) -> (
    D := st#"D"; N := numColumns D; rho := numRows D;
    om := apply(N, j -> dotL(c, colL(D, j)) % r);
    newD := matrix apply(rho, a -> apply(N, j -> D_(a,j)) | {0})
         || matrix {apply(N, j -> (om#j - dotL(c, colL(D, j))) // r) | {-1}};
    wt := e -> dotL(e, om);
    terms := st#"terms";
    newTerms := {};
    if #terms > 0 then (
        wmin := min apply(terms, t -> wt(t#1));
        newTerms = apply(terms, t -> (
            if (wt(t#1) - wmin) % r != 0 then error "relation is not omega-homogeneous";
            {t#0, t#1 | {(wt(t#1) - wmin) // r}})));
    newRho := apply(st#"rhoT", e -> (
        if wt(e) % r != 0 then error "rho not of omega-degree 0";
        e | {wt(e) // r}));
    chi := st#"chi"; Lam := st#"Lam";
    Cs := apply(Lam, l -> max(0, max apply(N, j -> dotL(l, colL(D, j)))));
    L := r * max apply(#Lam, i -> (r * (Cs#i)) // (r * dotL(Lam#i, chi)) + 1);
    for i from 0 to #Lam - 1 do if L * dotL(Lam#i, chi) <= r * (Cs#i) then error "L too small";
    if (r - L * dotL(c, chi)) % r != 0 then error "chi'' not in M''";
    newChi := apply(chi, a -> L * a) | {(r - L * dotL(c, chi)) // r};
    newLam := unique({c | {r}} | apply(Lam, l -> l | {0})
        | apply(#Lam, i -> apply(rho, a -> (Lam#i#a) - (Cs#i) * (c#a)) | {-(Cs#i) * r}));
    for l in newLam do if dotL(l, newChi) <= 0 then error "certificate not positive on chi''";
    new HashTable from {
        "p" => st#"p", "names" => st#"names" | {"t" | toString(#(st#"hist") + 1)}, "D" => newD,
        "terms" => newTerms, "q" => st#"q", "hist" => st#"hist" | {{N, om, r}},
        "chi" => newChi, "Lam" => newLam, "rhoT" => newRho});

-- checks on a new state against the old one.  Returns a list of failure strings (empty = no failure seen).
checkStep = (old, st, doSing) -> (
    fails := {};
    D := st#"D"; N := numColumns D; h := last st#"hist"; Nold := h#0; om := h#1; r := h#2;
    R := mkR(st#"p", N); F := polyOf(R, st#"terms");
    jac := if F == 0 then ideal(0_R) else ideal jacobian ideal F;
    if F != 0 and not isPrime ideal F then fails = append(fails, "relation not irreducible: " | showF st);
    nG := 0; nSingChecked := 0;
    for K in subsets N do if realised(st#"terms", K) then (
        P := pullK(h, K);
        if not realised(old#"terms", P) then fails = append(fails, "S2: P not realised for " | showK(st, K));
        PinG := inG(old#"hist", old#"q", P);
        g := inG(st#"hist", st#"q", K);
        iNew := idxOf(D, K);
        if g then (
            nG = nG + 1;
            iOld := idxOf(old#"D", P);
            if member(Nold, K) then (
                if iNew =!= iOld then fails = append(fails, "(e) fails at " | showK(st, K)))
            else (
                wmin := min apply(select(K, i -> i < Nold and om#i != 0), i -> om#i);
                if iNew === infinity or iNew * r > iOld * wmin then
                    fails = append(fails, "(d) fails at " | showK(st, K) | " new " | toString iNew | " old " | toString iOld)))
        else (
            if not any(st#"Lam", l -> all(K, j -> dotL(l, colL(D, j)) <= 0)) then
                fails = append(fails, "(g) no certificate at " | showK(st, K)));
        -- F1 + descent predicts: A'' is smooth at every P'' whose P lies in G (also outside G'')
        if doSing and PinG then (
            nSingChecked = nSingChecked + 1;
            if singMeets(R, F, jac, K) then fails = append(fails, "(I1)/F1: singular point on " | showK(st, K))));
    -- (I4): units of every degree on D(rho)
    for e in st#"rhoT" do if idxOf(D, supp e) =!= 1 then fails = append(fails, "(I4) fails");
    out("   strata in G'': " | toString nG | "; strata over G tested for singular points: " | toString nSingChecked);
    fails);

-- minimal supports of chi in the cone of the degrees (Caratheodory: bases)
minSupports = st -> (
    D := st#"D"; N := numColumns D; rho := numRows D;
    chi := transpose matrix {apply(st#"chi", a -> a_QQ)};
    sup := {};
    for B in subsets(N, rho) do (
        MB := sub(D_B, QQ);
        if det MB != 0 then (
            x := flatten entries (inverse(MB) * chi);
            if all(x, a -> a >= 0) then sup = append(sup, B_(select(rho, i -> x#i > 0)))));
    sup = unique sup;
    select(sup, a -> not any(sup, b -> b != a and isSubset(b, a))));

-- explicit chart (A localised at the generators of K)_0 = kk[z_j (j not in K), w^{+-1}]/(F0)
-- returns (ring, F0, number of z, number of w)
chartOf = (st, K) -> (
    D := st#"D"; N := numColumns D; p := st#"p";
    Kc := select(N, j -> not member(j, K));
    DK := D_K;
    U := apply(Kc, j -> (u := D_{j} // DK; if DK * u != D_{j} then error "chart: degree not in M_K"; flatten entries u));
    W := gens kernel DK; e := numColumns W;
    Rc := (kkOf p)[apply(#Kc, i -> zz_i) | apply(e, i -> ww_i)];
    terms := st#"terms";
    if #terms == 0 then return (Rc, 0_Rc, #Kc, e);
    beta := t -> (b := apply(K, j -> t#1#j);
        for i from 0 to #Kc - 1 do b = apply(#K, l -> b#l + (t#1#(Kc#i)) * (U#i#l)); b);
    b0 := beta(first terms);
    gam := apply(terms, t -> (
        dlt := transpose matrix {apply(#K, l -> (beta t)#l - b0#l)};
        if e == 0 then (if dlt != 0 then error "chart: not degree 0"; {})
        else (g := dlt // W; if W * g != dlt then error "chart: not in kernel"; flatten entries g)));
    gmin := apply(e, i -> min apply(gam, g -> g#i));
    F0 := sum(#terms, k -> (terms#k#0)_Rc
        * product(#Kc, i -> (Rc_i)^(terms#k#1#(Kc#i)))
        * product(e, i -> (Rc_(#Kc + i))^(gam#k#i - gmin#i)));
    (Rc, F0, #Kc, e));

chartSingular = (Rc, F0, nz, e) -> (
    if F0 == 0 then return false;
    J := ideal(F0) + ideal jacobian ideal F0;
    m := if e == 0 then 1_Rc else product(e, i -> Rc_(nz + i));
    J1 := saturate(J, m);
    not (1_Rc % J1 == 0));

-- final checks when r_max = 1
finalChecks = st -> (
    fails := {};
    D := st#"D"; N := numColumns D;
    ms := minSupports st;
    R := mkR(st#"p", N); F := polyOf(R, st#"terms");
    jac := if F == 0 then ideal(0_R) else ideal jacobian ideal F;
    SS := strataOf st;
    semi := select(SS, x -> any(ms, a -> isSubset(a, x#0)));
    nU := #semi; nG := #select(SS, x -> x#1);
    for x in semi do (
        if not x#1 then fails = append(fails, "Lemma 1: semistable stratum outside G: " | showK(st, x#0));
        if idxOf(D, x#0) =!= 1 then fails = append(fails, "index > 1 on U_chi: " | showK(st, x#0));
        if singMeets(R, F, jac, x#0) then fails = append(fails, "singular point on U_chi: " | showK(st, x#0)));
    for e in st#"rhoT" do if not any(ms, a -> isSubset(a, supp e)) then fails = append(fails, "D(rho) not semistable");
    semiK := apply(semi, x -> x#0);
    minK := select(semiK, a -> not any(semiK, b -> b != a and isSubset(b, a)));
    out("   U_chi strata: " | toString nU | "; G strata: " | toString nG | (if nU == nG then " (U_chi = G)" else " (U_chi smaller than G)"));
    out("   charts (minimal realised semistable strata): " | toString(#minK));
    k := 0;
    for K in minK do (
        (Rc, F0, nz, e) := chartOf(st, K);
        bad := chartSingular(Rc, F0, nz, e);
        if bad then fails = append(fails, "chart singular: vanishing set " | showK(st, select(N, j -> not member(j, K))));
        if k < 4 or bad then out("   chart, vanishing " | showK(st, select(N, j -> not member(j, K)))
            | ": k[z_0..z_" | toString(nz-1) | ", w^(+-1) x" | toString e | "]/(" | toString F0 | ")  singular=" | toString bad);
        k = k + 1);
    fails);

-- full run.  mode: "prime", "max", "rand".  pick: "first", "last", "rand" (choice of P0 among maximal strata)
runExample = (name, p, vars, w, terms, mode, pick, maxSteps) -> (
    out("== " | name | "  p=" | toString p | "  weights=" | toString w | "  mode=" | mode | "/" | pick);
    st := startState(p, vars, w, terms);
    allFails := {};
    -- hypothesis: smooth on G at the start
    R := mkR(p, #vars + 1); F := polyOf(R, st#"terms");
    jac := if F == 0 then ideal(0_R) else ideal jacobian ideal F;
    if any(strataOf st, x -> x#1 and singMeets(R, F, jac, x#0)) then (
        out("RESULT " | name | " p=" | toString p | ": REJECTED, hypothesis not satisfied (singular point on G)");
        return null);
    (rmax, nN, top) := measure st;
    out("start: F = " | showF st | "   (r_max,|N|) = " | toString(rmax, nN));
    stepNo := 0;
    while rmax > 1 and stepNo < maxSteps do (
        stepNo = stepNo + 1;
        K0 := if pick == "first" then first top else if pick == "last" then last top else top#(random(#top));
        (r, c) := chooseOmega(st#"D", K0, mode);
        old := st;
        st = doStep(old, K0, r, c);
        om := (last st#"hist")#1;
        out("step " | toString stepNo | ": r=" | toString r | "  P0 nonvanishing " | showK(old, K0)
            | "  omega!=0: " | demark(" ", apply(select(#om, j -> om#j != 0), j -> old#"names"#j | ":" | toString(om#j)))
            | "  F'' = " | showF st);
        fl := checkStep(old, st, true);
        allFails = allFails | fl;
        (rmax2, nN2, top2) := measure st;
        if not (rmax2 < rmax or (rmax2 == rmax and nN2 < nN)) then
            allFails = append(allFails, "(f) measure did not drop: " | toString(rmax, nN) | " -> " | toString(rmax2, nN2));
        out("   (r_max,|N|) = " | toString(rmax2, nN2) | (if st#"p" != 0 and r % st#"p" == 0 then "   [p | r]" else ""));
        rmax = rmax2; nN = nN2; top = top2);
    if rmax == 1 then (
        out("final: " | toString(numColumns st#"D") | " generators, rank " | toString(numRows st#"D") | ", F = " | showF st);
        allFails = allFails | finalChecks st)
    else out("stopped before r_max = 1");
    out("RESULT " | name | " p=" | toString p | " " | mode | "/" | pick | ": steps=" | toString stepNo
        | " failures=" | toString(#allFails));
    for f in allFails do out("   FAIL " | f);
    st);
