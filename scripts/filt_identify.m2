-- T027: identify the graded ideals J0 used in scripts/filt_gr.m2 (families V1..V4) with the kernels of
-- monomial maps, in characteristics 2, 3, 5.  One line IDENT per (family, p).
--   V1: cone over the twisted cubic            k[s^3, s^2 t, s t^2, t^3]
--   V2: invariants of mu_5 acting with weights (1,2) on k[s,t]:  k[s^5, s^3 t, s t^2, t^5], degrees (5,4,3,5)
--   V3: cone over the Veronese surface         k[all monomials of degree 2 in a, b, c]
--   V4: cone over the Segre embedding of P^1 x P^2   k[a_i b_j]
-- usage (repo root):  M2 --script scripts/filt_identify.m2
for p in {2,3,5} do (
    kk := ZZ/p;
    R4 := kk[getSymbol "x", getSymbol "y", getSymbol "z", getSymbol "t"];
    R6 := kk[getSymbol "x", getSymbol "y", getSymbol "z", getSymbol "t", getSymbol "v", getSymbol "u"];
    S2 := kk[getSymbol "s", getSymbol "t"]; s := S2_0; t := S2_1;
    S3 := kk[getSymbol "a", getSymbol "b", getSymbol "c"]; a := S3_0; b := S3_1; c := S3_2;
    S5 := kk[getSymbol "a0", getSymbol "a1", getSymbol "b0", getSymbol "b1", getSymbol "b2"];
    L := {
      ("V1", minors(2, matrix{{R4_0,R4_1,R4_2},{R4_1,R4_2,R4_3}}), kernel map(S2, R4, {s^3, s^2*t, s*t^2, t^3})),
      ("V2", minors(2, matrix{{R4_0,R4_1,R4_2^2},{R4_1,R4_2,R4_3}}), kernel map(S2, R4, {s^5, s^3*t, s*t^2, t^5})),
      ("V3", minors(2, matrix{{R6_0,R6_1,R6_2},{R6_1,R6_3,R6_4},{R6_2,R6_4,R6_5}}), kernel map(S3, R6, {a^2, a*b, a*c, b^2, b*c, c^2})),
      ("V4", minors(2, matrix{{R6_0,R6_1,R6_2},{R6_3,R6_4,R6_5}}), kernel map(S5, R6, {S5_0*S5_2, S5_0*S5_3, S5_0*S5_4, S5_1*S5_2, S5_1*S5_3, S5_1*S5_4}))};
    for e in L do << "IDENT\t" << e#0 << "\tp=" << p << "\tJ0==kernel of the monomial map:" << (e#1 == e#2)
        << "\tJ0 prime:" << isPrime(e#1) << endl);
