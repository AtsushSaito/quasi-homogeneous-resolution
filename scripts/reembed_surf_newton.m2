-- T030 (c), second fan only, for the cases where scripts/reembed_surf.m2 hit its time limit:
-- re-embedding I = (u - q, u^2 + (f - q^2)) in A^4 and chartCheck on a regular refinement of the dual
-- fan of the product of the Newton polyhedra of the two generators.
-- usage (from the repository root):  M2 --script scripts/reembed_surf_newton.m2 -- i=4
load(currentFileDirectory | "reembed_lib.m2")
opt = new MutableHashTable from {"i" => 0};
for s in commandLine do if match("=", s) then (k := (separate("=", s))#0; opt#k = value((separate("=", s))#1));
idx = opt#"i";
kk = ZZ/2; R = kk[x,y,z];
L = {(x^6+y^4+x^2*y*z+x*z^2, {2,3,5}), (x*z^18+x*y*z^13+x^10+x^2*y^3*z+y^4, {2,5,1}),
     (x^6+x^2*y*z+z^4+x*y^2, {2,5,3}), (x^10+x^7*z^2+y*z^5+x*y^3*z+y^4, {2,5,3}),
     (x^8+y^6+x*y^4*z+y*z^4, {3,4,5}), (x^8+x^5*y*z+x^3*y^3+z^6+y^4*z, {3,5,4})};
(f, w) = L#idx;
dg = degenerateFaces f;
sq = select(dg, g -> all(listForm g, pr -> all(pr#0, e -> e % 2 == 0)));
g0 = first sq;
q0 = sum apply(listForm g0, pr -> pr#1 * R_(apply(pr#0, e -> e // 2)));
assert(q0^2 == g0);
wu = wdegOf((first listForm q0)#0, w);
S4 = kk[x,y,z,u];
h1 = u - sub(q0, S4); h2 = u^2 + sub(f - g0, S4);
I = ideal(h1, h2); w4 = append(w, wu);
<< "C-IDEAL\ti=" << idx << "\tface=" << toString g0 << "\tq=" << toString q0 << "\tI=" << toString I << "\tweights=" << toString w4 << endl << flush;
(rl, cl) = fanNewton {h1, h2};
<< "C-FAN\ti=" << idx << "\tfan=newtonProduct\tnrays=" << #rl << "\tncones=" << #cl << "\thas w4: " << member(w4, rl) << endl << flush;
reportCheck("C-CHECK", {"i=" | toString idx, "fan=newtonProduct"}, chartCheck(I, rl, cl));
<< "DONE\ti=" << idx << endl << flush;
