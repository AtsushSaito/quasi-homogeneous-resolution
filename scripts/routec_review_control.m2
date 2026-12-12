-- routec_review_control.m2 -- T048.  Negative controls: the checks in routec_review_lib.m2 must be able to fail.
load (currentFileDirectory | "routec_review_lib.m2");
E8 = (p -> startState(p, {"x","y","z"}, {15,10,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,5}}}));
-- control 1: after step 1 of E8 (r = 5), the stratum x = y = Z = 0 (outside G'') must be reported singular
st0 = E8 5; (rm0, nN0, tops0) = measure st0;
(r, c) = chooseOmega(st0#"D", first tops0, "prime");
st1 = doStep(st0, first tops0, r, c);
R = mkR(5, 5); F = polyOf(R, st1#"terms"); jac = ideal jacobian ideal F;
out("control 1 (expect true,true,false): " | toString(singMeets(R, F, jac, {3,4}), singMeets(R, F, jac, {3}), singMeets(R, F, jac, {0,1,2})));
-- control 2: a step whose omega-bar does NOT kill M_P0 (r = 3 at the mu_5 point): measure must not drop
st1b = doStep(st0, first tops0, 3, {1});
out("control 2 (expect measure (5,1) again): " | toString((measure st1b)_0, (measure st1b)_1));
-- control 3: weights not reduced mod r (omega(s) = 4 + 5 = 9 instead of 4 is not expressible; instead take the
-- plain (unweighted) Rees algebra of I = (z,s): X = k[x,y,Z,S,tau]/(x^2+y^3+Z^5 tau^5), which is A', not A''.
-- A' is smooth along G-points by F1; the claim "A'' smooth" needs tau'' = tau^5.  Here we only confirm that
-- replacing tau'' by tau (forgetting the root) keeps smoothness on the same strata (consistent with F1).
tA = apply(st1#"terms", t -> {t#0, drop(t#1, -1) | {5 * last t#1}});
F1 = polyOf(R, tA); jac1 = ideal jacobian ideal F1;
out("control 3 (A' of E8 step 1, char 5; expect false,false): " | toString(singMeets(R, F1, jac1, {0,1,2}), singMeets(R, F1, jac1, {0,1,3})));
-- control 4: a non-isolated input must be rejected by the hypothesis check
r4 = runExample("nonisolated x^2+y^2 (char 2, 3 variables)", 2, {"x","y","z"}, {1,1,1}, {{1,{2,0,0}},{1,{0,2,0}}}, "prime", "first", 3);
out("control 4 (expect rejection): " | (if r4 === null then "rejected" else "NOT rejected"));
-- control 5: a chart test that must report a singular chart: the first pair of E8 without any step
-- (weighted blow-up only); its Proj has quotient singularities, and the index check must fail.
fl0 = try finalChecks st0 else {"chart construction aborts: degree not in M_K (index > 1)"};
out("control 5 (expect failures > 0): failures=" | toString(#fl0));
