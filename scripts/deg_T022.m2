-- T022: for the candidates that stay degenerate under every graded coordinate change over F_2 / F_4,
-- (a) which faces are degenerate: compact (v > 0 in every coordinate, Kouchnirenko's sense) or
--     non-compact (some v_i = 0, i.e. a face lying over a coordinate subspace);
-- (b) route 1 (qhVerify) and route 2 (berghArms) verdicts.
load(currentFileDirectory | "../src/bergh_local.m2")
kk = ZZ/2; R = kk[x,y,z];
L = {(x^6+y^4+x^2*y*z+x*z^2, {2,3,5}), (x*z^18+x*y*z^13+x^10+x^2*y^3*z+y^4, {2,5,1}),
     (x^6+x^2*y*z+z^4+x*y^2, {2,5,3}), (x^10+x^7*z^2+y*z^5+x*y^3*z+y^4, {2,5,3}),
     (x^8+y^6+x*y^4*z+y*z^4, {3,4,5}), (x^8+x^5*y*z+x^3*y^3+z^6+y^4*z, {3,5,4})};
for c in L do (
    (f, w) := c;
    lf := listForm f; es := apply(lf, pr -> pr#0);
    Gp := (convexHull transpose matrix es) + posHull id_(ZZ^3);
    (A, b) := halfspaces Gp;
    nrm := select(entries(-A), v -> all(v, c -> c >= 0));
    compactDeg := {}; noncompactDeg := {};
    for S in subsets nrm do (
        if #S == 0 then continue;
        v := fold(S, (a,c) -> apply(a, c, plus));
        vals := apply(es, e -> sum apply(3, i -> v#i * e#i)); m := min vals;
        g := sum apply(#lf, j -> if vals#j == m then (lf#j)#1 * R_((lf#j)#0) else 0_R);
        IJ := ideal g + ideal apply(3, i -> diff(R_i, g));
        if saturate(IJ, product gens R) != ideal(1_R) then (
            if all(v, c -> c > 0) then compactDeg = append(compactDeg, g) else noncompactDeg = append(noncompactDeg, g)));
    r1 := try (qhVerify(f, w))#"verdict" else "ERROR";
    r2 := try (berghArms(f, w); "OK") else "ERROR";
    << "T022\t" << toString f << "\t" << toString w << "\tcompactDegenerate=" << toString unique compactDeg
       << "\tnoncompactDegenerate=" << toString unique noncompactDeg << "\troute1=" << r1 << "\troute2=" << r2 << endl);
