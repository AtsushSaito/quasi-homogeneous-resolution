-- T030, the surfaces of T021/T022 (characteristic 2).  Index i selects one of the six rows of
-- scripts/deg_T022.m2: i = 1, 3, 4, 5 are the four "degenerate for every graded change" candidates,
-- i = 0, 2 are controls (degenerate over F_2, non-degenerate after a graded change over F_4).
-- usage (from the repository root):  M2 --script scripts/reembed_surf.m2 -- i=3
-- (a) given coordinates: chartCheck on the fan of src toricResolve (makeSmooth of the weighted blow-up)
-- (b) every graded coordinate change over F_q (q = 4, or q = 2 when the group over F_4 has more than
--     `cap` elements): Newton degeneracy and chartCheck for each
-- (c) re-embedding with u = q, where the degenerate face is q^2:  I = (u - q, u^2 + (f - q^2)) in A^4
load(currentFileDirectory | "reembed_lib.m2")
opt = new MutableHashTable from {"i" => 0, "cap" => 200};
for s in commandLine do if match("=", s) then (k := (separate("=", s))#0; opt#k = value((separate("=", s))#1));
idx = opt#"i";
kk = ZZ/2; R = kk[x,y,z];
L = {(x^6+y^4+x^2*y*z+x*z^2, {2,3,5}, "control"), (x*z^18+x*y*z^13+x^10+x^2*y^3*z+y^4, {2,5,1}, "candidate"),
     (x^6+x^2*y*z+z^4+x*y^2, {2,5,3}, "control"), (x^10+x^7*z^2+y*z^5+x*y^3*z+y^4, {2,5,3}, "candidate"),
     (x^8+y^6+x*y^4*z+y*z^4, {3,4,5}, "candidate"), (x^8+x^5*y*z+x^3*y^3+z^6+y^4*z, {3,5,4}, "candidate")};
(f, w, kind) = L#idx;
tagf = "i=" | toString idx | "\t" | kind | "\tf=" | toString f | "\tw=" | toString w;
<< "SURF\t" << tagf << endl << flush;
dg = degenerateFaces f;
<< "A-NEWTON\ti=" << idx << "\tdegenerateFaces=" << toString dg << endl << flush;
(rl, cl) = fanWeighted(3, w);
ckA = chartCheck(ideal f, rl, cl);
reportCheck("A-CHECK", {"i=" | toString idx, "fan=srcWeighted" | toString w | " nrays=" | toString(#rl)}, ckA);
-- the same test on a regular refinement of the dual fan of the Newton polyhedron (for a hypersurface this
-- is the Groebner fan asked for by Aroca-Gomez-Morales-Mourtada Thm 1.3)
(rl, cl) = fanNewton {f};
reportCheck("A-CHECK", {"i=" | toString idx, "fan=newtonDual nrays=" | toString(#rl) | " has w: " | toString member(w, rl)}, chartCheck(ideal f, rl, cl));

-- ---- (b) graded coordinate changes (enumeration as in scripts/deg_coordchange.m2)
runB = q -> (
    k2 := if q == 2 then kk else GF(q, Variable => getSymbol "a");
    S := k2[x,y,z]; use S;
    f0 := sub(f, S);
    Sw := k2[x,y,z, Degrees => w];
    bases := apply(3, i -> apply(flatten entries basis(w#i, Sw), m -> sub(m, S))); use S;
    F := if q == 2 then {0_k2, 1_k2} else ({0_k2} | apply(q - 1, j -> (k2_0)^j));
    sizes := apply(bases, b -> #b);
    T := {{}};
    for i from 0 to 2 do (
        Ci := {{}};
        for j from 1 to sizes#i do Ci = flatten apply(Ci, c -> apply(F, e -> append(c, e)));
        T = flatten apply(T, tt -> apply(Ci, c -> append(tt, c))));
    invertible := tup -> all(unique w, wv -> (
        ids := select(3, i -> w#i == wv);
        M := matrix apply(ids, i -> apply(ids, j -> (
            pos := position(bases#i, m -> m == S_j);
            if pos === null then 0_k2 else (tup#i)#pos)));
        det M != 0));
    T = select(T, invertible);
    if #T > opt#"cap" then return (#T, null);
    (rl, cl) := fanWeighted(3, w);
    nNondeg := 0; nSmooth := 0; nExc := 0; nAll := 0; witnessDone := false;
    for tup in T do (
        imgs := apply(3, i -> sum apply(sizes#i, j -> (tup#i)#j * (bases#i)#j));
        g := (map(S, S, imgs)) f0;
        nd := (#degenerateFaces g == 0);
        ck := chartCheck(ideal g, rl, cl);
        if nd then nNondeg = nNondeg + 1;
        if nd and not witnessDone then (
            -- first non-degenerate change: also test it on a regular refinement of ITS Newton dual fan
            witnessDone = true;
            (rw, cw) := fanNewton {g};
            reportCheck("B-WITNESS", {"i=" | toString idx, "q=" | toString q, "change=" | toString imgs, "g=" | toString g, "fan=newtonDual(g) nrays=" | toString(#rw)}, chartCheck(ideal g, rw, cw)));
        if ck#"smooth" then nSmooth = nSmooth + 1;
        if ck#"transverseExc" then nExc = nExc + 1;
        if ck#"transverseAll" then nAll = nAll + 1;
        << "B-ONE\ti=" << idx << "\tq=" << q << "\tchange=" << toString imgs << "\tnondegenerate=" << nd << "\tsmooth=" << ck#"smooth"
           << "\ttransverseExc=" << ck#"transverseExc" << "\ttransverseAll=" << ck#"transverseAll"
           << "\tbadStrata=" << toString unique apply(ck#"badAll", b -> b#1) << endl << flush);
    (#T, (nNondeg, nSmooth, nExc, nAll)));
for q in {4, 2} do (
    (ord, r) := runB q;
    if r === null then (<< "B-SUMMARY\ti=" << idx << "\tq=" << q << "\tgroupOrder=" << ord << "\tnot run (group larger than cap " << opt#"cap" << ")" << endl << flush; continue);
    << "B-SUMMARY\ti=" << idx << "\tq=" << q << "\tgroupOrder=" << ord << "\tnondegenerate=" << r#0 << "\tsmooth=" << r#1
       << "\ttransverseExc=" << r#2 << "\ttransverseAll=" << r#3 << endl << flush;
    break);

-- ---- (c) re-embedding
use R;
-- the degenerate face that is a square (characteristic 2): q = its square root
sq = select(dg, g -> all(listForm g, pr -> all(pr#0, e -> e % 2 == 0)));
if #sq == 0 then (<< "C-SKIP\ti=" << idx << "\tno degenerate face is a square" << endl << flush; exit 0);
g0 = first sq;
q0 = sum apply(listForm g0, pr -> pr#1 * R_(apply(pr#0, e -> e // 2)));
assert(q0^2 == g0);
wu = wdegOf((first listForm q0)#0, w);
S4 = kk[x,y,z,u];
h1 = u - sub(q0, S4); h2 = u^2 + sub(f - g0, S4);
I = ideal(h1, h2); w4 = append(w, wu);
<< "C-IDEAL\ti=" << idx << "\tface=" << toString g0 << "\tq=" << toString q0 << "\tI=" << toString I << "\tweights=" << toString w4
   << "\teliminates to f: " << (sub(eliminate(u, I), R) == ideal f) << endl << flush;
-- does the degenerate face survive?  v = (w + N e_k, wu), k = the variable absent from the face, N large:
-- In_v(I) (minimum convention) computed exactly with a weight order (I is homogeneous for w4, so the
-- lowest v-part is the highest part for  M w4 - v).
kAbs = first select(3, i -> all(listForm g0, pr -> (pr#0)#i == 0));
Nbig = 1000;
v = apply(4, i -> w4#i + (if i == kAbs then Nbig else 0));
Mbig = 1 + max apply(4, i -> ceiling(v#i / w4#i));
vp = apply(4, i -> Mbig * w4#i - v#i);
Sv = kk[x,y,z,u, MonomialOrder => {Weights => vp}];
Iv = sub(I, Sv);
inI = ideal leadTerm(1, gens gb Iv);
tor = saturate(inI, product gens Sv);
singTor = if tor == ideal 1_Sv then false else (saturate(tor + minors(codim tor, jacobian tor), product gens Sv) != ideal 1_Sv);
<< "C-FACE\ti=" << idx << "\tv=" << toString v << "\tIn_v(I)=" << toString inI << "\thas torus points: " << (tor != ideal 1_Sv)
   << "\tsingular on the torus: " << singTor << endl << flush;
use S4;
(rl, cl) = fanWeighted(4, w4);
<< "C-FAN\ti=" << idx << "\tfan=srcWeighted" << toString w4 << "\tnrays=" << #rl << "\tncones=" << #cl << endl << flush;
ckC = chartCheck(I, rl, cl);
reportCheck("C-CHECK", {"i=" | toString idx, "fan=srcWeighted" | toString w4}, ckC);
-- second fan: regular refinement of the dual fan of the product of the Newton polyhedra of the two generators
(rl, cl) = fanNewton {h1, h2};
<< "C-FAN\ti=" << idx << "\tfan=newtonProduct\tnrays=" << #rl << "\tncones=" << #cl << "\thas w4: " << member(w4, rl) << endl << flush;
reportCheck("C-CHECK", {"i=" | toString idx, "fan=newtonProduct"}, chartCheck(I, rl, cl));
<< "DONE\ti=" << idx << endl << flush;
