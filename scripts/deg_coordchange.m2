-- T021: for each Newton-degenerate candidate (DEGCAND lines of a deg_search log), run through the
-- weight-preserving coordinate changes over F_q (q = p or p^2) and record whether one of them makes f
-- Newton non-degenerate (same test as qhReport: no initial form In_v, v in the closed orthant, has a
-- singular point on the torus).
-- A graded automorphism is  x_i -> g_i,  g_i weighted-homogeneous of weight w_i; it is invertible iff
-- for every weight value the block of coefficients of the variables of that weight is invertible.
-- If the group has more than `cap` elements, `cap` random elements are tried instead ("sampled").
-- usage: M2 --script scripts/deg_coordchange.m2 -- file=results/deg/T020_p2.log q=2 cap=4000 [limit=N]
-- Output: COORD <tab> p <tab> q <tab> f <tab> w <tab> groupOrder <tab> tried <tab> mode <tab> result <tab> witness
load(currentFileDirectory | "../src/qh.m2")
opt = new MutableHashTable from {"file" => "", "q" => 0, "cap" => 4000, "limit" => 100000};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; v := (separate("=", a))#1; opt#k = if k == "file" then v else value v);
L = select(lines get opt#"file", l -> match("^DEGCAND\t", l));
L = take(L, opt#"limit");

degenerate = (f, S) -> (
    any(initialForms f, g -> (
        IJ := ideal g + ideal apply(3, i -> diff(S_i, g));
        saturate(IJ, product gens S) != ideal(1_S))))

seenKey = new MutableHashTable;
for l in L do (
    t := separate("\t", l);
    p := value t#1; q := if opt#"q" == 0 then p else opt#"q";
    kk := if q == p then ZZ/p else GF(q, Variable => getSymbol "a");
    S := kk[x,y,z]; use S;
    f0 := value t#3; w := value t#4;
    key := toString(f0) | toString(w) | toString q;
    if seenKey#?key then continue; seenKey#key = 1;
    Sw := kk[x,y,z, Degrees => w];
    bases := apply(3, i -> apply(flatten entries basis(w#i, Sw), m -> sub(m, S))); use S;
    F := if q == p then apply(p, c -> c_kk) else (gen := kk_0; {0_kk} | apply(q - 1, j -> gen^j));
    sizes := apply(bases, b -> #b);
    order0 := q ^ (sum sizes);   -- all tuples; invertible ones counted below
    exhaustive := order0 <= opt#"cap";
    randomTuple := () -> apply(3, i -> apply(sizes#i, j -> F#(random q)));
    allTuples := if exhaustive then (
        T := {{}};
        for i from 0 to 2 do (
            Ci := {{}};
            for j from 1 to sizes#i do Ci = flatten apply(Ci, c -> apply(F, e -> append(c, e)));
            T = flatten apply(T, tt -> apply(Ci, c -> append(tt, c))));
        T) else apply(opt#"cap", s -> randomTuple());
    invertible := tup -> (
        ok := true;
        for wv in unique w do (
            idx := select(3, i -> w#i == wv);
            M := matrix apply(idx, i -> apply(idx, j -> (
                pos := position(bases#i, m -> m == S_j);
                if pos === null then 0_kk else (tup#i)#pos)));
            if det M == 0 then ok = false);
        ok);
    nInv := 0; tried := 0; witness := null;
    for tup in allTuples do (
        if not invertible tup then continue;
        nInv = nInv + 1;
        if witness =!= null then continue;
        tried = tried + 1;
        imgs := apply(3, i -> sum apply(sizes#i, j -> (tup#i)#j * (bases#i)#j));
        phi := map(S, S, imgs);
        g := phi f0;
        if not degenerate(g, S) then witness = (imgs, g));
    << "COORD\t" << p << "\t" << q << "\t" << toString f0 << "\t" << toString w << "\t"
       << (if exhaustive then toString nInv else "~" | toString order0) << "\t" << tried << "\t"
       << (if exhaustive then "exhaustive" else "sampled") << "\t"
       << (if witness =!= null then "NONDEG-REACHABLE" else if exhaustive then "DEGENERATE-FOR-ALL" else "NONE-FOUND-IN-SAMPLE") << "\t"
       << (if witness =!= null then toString(witness#0) | " -> " | toString(witness#1) else "") << endl);
