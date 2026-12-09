-- T018: graded pieces of H^j_m(omega_R) and H^j_m(R) by graded local duality on the weighted polynomial ring.
-- usage (from the repository root): M2 --script scripts/rat_gr.m2 > results/rat/T018_gr.log 2>&1
--
-- S = k[x_1..x_N] with weights w, s = sum w, R = S/I of dimension D, c = N - D.
--   omega_R := Ext^c_S(R, S(-s))                         (graded canonical module)
--   H^j_m(M)_n  is dual to  Ext^{N-j}_S(M, S(-s))_{-n}   (graded local duality; used, not re-derived here)
-- and, for the coherent sheaf M~ on Proj R and i >= 1,  H^i(Proj R, M~(n)) = H^{i+1}_m(M)_n
-- (with O(n) := R(n)~ on the coarse space Proj R; for non-standard weights this is NOT the stacky O(n)).
-- For each j the script prints the dimensions for n = -WIN..WIN and nmax = the largest n with a non-zero piece
-- (exact: nmax = - min degree of a generator of the Ext module), so "no non-zero piece with n >= 1" is nmax <= 0.
-- When the Ext module has finite length, its length is printed next to the sum over the window: if the two agree,
-- all non-zero pieces lie in the window.
-- Lines: GRHEAD (example), GR (one per module M in {omega,R} and j), GRSUM (one per example).
load(currentFileDirectory | "../src/corpus.m2")
WIN = 6;
TL = 300;
runExample = (label, kind, S, I, note) -> (
    N := numgens S; w := flatten degrees S; s := sum w;
    D := dim I; c := N - D;
    R := S^1 / I;
    << "GRHEAD\t" << label << "\t" << kind << "\tchar " << char S << "\tN=" << N << "\tw=" << toString w << "\tdim R=" << D << "\tgens of I: " << toString sort flatten degrees source gens I << "\t" << note << endl;
    t0 := cpuTime();
    ok := true;
    try (
        alarm TL;
        omega := Ext^c(R, S^{-s});
        depthR := D; worstOmega := -infinity; worstOmegaMid := -infinity;
        for M in {("omega", omega), ("R", R)} do for j from 0 to D do (
            E := prune Ext^(N-j)(M#1, S^{-s});
            if E == 0 then (
                << "GR\t" << label << "\t" << M#0 << "\tj=" << j << "\tzero" << endl)
            else (
                nmax := - min flatten degrees E;
                hf := apply(toList(-WIN..WIN), n -> hilbertFunction(-n, E));
                << "GR\t" << label << "\t" << M#0 << "\tj=" << j << "\tnmax=" << nmax << "\tdim Ext=" << dim E
                   << (if dim E == 0 then ("\tlength=" | toString numColumns basis E | " (in window: " | toString sum hf | ")") else "\tlength=infinite")
                   << "\tn=" << -WIN << ".." << WIN << ": " << toString hf << endl;
                if M#0 == "R" and j < depthR then depthR = j;
                if M#0 == "omega" and j >= 2 then worstOmega = max(worstOmega, nmax);
                if M#0 == "omega" and j >= 2 and j < D then worstOmegaMid = max(worstOmegaMid, nmax)));
        alarm 0;
        << "GRSUM\t" << label << "\t" << kind << "\tdepth R=" << depthR << "\tCM=" << (depthR == D)
           << "\tlargest n with H^i(Proj R, omega(n)) != 0 for some i>=1: " << toString worstOmega
           << "\tsame for 1<=i<dim Proj R: " << toString worstOmegaMid
           << "\tvanishing for all n>=1, i>=1: " << (worstOmega <= 0) << "\t" << (cpuTime() - t0) << " s" << endl)
    else (alarm 0; ok = false; << "GRSUM\t" << label << "\t" << kind << "\tnot computed (time limit " << TL << " s or error)" << endl);
    ok);

-- (i) hypersurfaces from the corpus
hyps = {"E8_p2", "D40_p2", "U12_p2", "Q10_p3", "BP237_p7", "BP577_p5", "BP666_p5", "BP2234_p5", "dim3mixed_p3", "dim4mixed_p3", "BP22223_p3", "BP222223_p3"};
for name in hyps do (
    smp := corpusByName#name; p := smp#"p"; n := smp#"n"; w := smp#"w";
    varNames := take({getSymbol "x", getSymbol "y", getSymbol "z", getSymbol "u", getSymbol "v", getSymbol "s", getSymbol "t"}, n);
    S := (ZZ/p)[varNames, Degrees => w];
    use S;
    f := value smp#"f";
    runExample(name, "hypersurface", S, ideal f, "d=" | toString first degree f | " sum w=" | toString sum w | " a=" | toString(first degree f - sum w)));

-- (ii) non-Cohen-Macaulay examples: Segre products (section rings of C x P^1 and of E x E')
-- smoothness of a plane (weighted) curve cone off the vertex: Jacobian criterion
smoothOffVertex = I -> (c := codim I; dim(I + minors(c, jacobian I)) <= 0);
segre = (p, A, IA, B, IB, monosA, monosB, degs) -> (
    -- kernel of S -> (A/IA) tensor (B/IB), generators m_a * m_b for the listed pairs
    T := tensor(A/IA, B/IB);
    imgs := flatten apply(#monosA, k -> flatten apply(monosA#k, a -> apply(monosB#k, b -> sub(a, T) * sub(b, T))));
    dl := flatten apply(#monosA, k -> toList(#(monosA#k) * #(monosB#k) : degs#k));
    S := (ZZ/p)[(getSymbol "m")_1 .. (getSymbol "m")_(#imgs), Degrees => dl];
    (S, trim kernel map(T, S, imgs)));

cubics = new HashTable from {
    2 => {("y^2*z + y*z^2 + x^3", "supersingular"), ("y^2*z + x*y*z + x^3 + z^3", "ordinary")},
    3 => {("y^2*z - x^3 + x*z^2", "supersingular"), ("y^2*z - x^3 - x^2*z - z^3", "ordinary")},
    5 => {("x^3 + y^3 + z^3", "supersingular"), ("y^2*z - x^3 - x*z^2", "ordinary")}};
for p in {2, 3, 5} do for cc in cubics#p do (
    A := (ZZ/p)[getSymbol "x", getSymbol "y", getSymbol "z"]; use A; g := value cc#0;
    smA := smoothOffVertex ideal g;
    B := (ZZ/p)[getSymbol "s", getSymbol "t"];
    (S, I) := segre(p, A, ideal g, B, ideal 0_B, {gens A}, {gens B}, {1});
    sm := smoothOffVertex I;
    runExample("ExP1_p" | p | "_" | cc#1, "cone over E x P^1, O(3)xO(1), E: " | cc#0, S, I,
        "cubic smooth: " | toString smA | "; (A4) by Jacobian minors: " | toString sm));
-- abelian surface E x E (same cubic twice), embedded by O(3) x O(3) in P^8
for p in {2, 3, 5} do (
    cc := first cubics#p;
    A := (ZZ/p)[getSymbol "x", getSymbol "y", getSymbol "z"]; use A; g := value cc#0;
    B := (ZZ/p)[getSymbol "s", getSymbol "t", getSymbol "u"]; use B; h := sub(g, {A_0 => B_0, A_1 => B_1, A_2 => B_2});
    h = (map(B, A, gens B)) g;
    (S, I) := segre(p, A, ideal g, B, ideal h, {gens A}, {gens B}, {1});
    runExample("ExE_p" | p, "cone over the abelian surface E x E, O(3)xO(3), E: " | cc#0, S, I,
        "cubic smooth: " | toString smoothOffVertex ideal g | "; (A4) not computed by Jacobian (cone over a product of smooth curves)"));
-- weighted example: C x P^1, C the genus 2 curve z^2 = x^6 + y^6 in P(1,1,3), p = 5, 7
for p in {5, 7} do (
    A := (ZZ/p)[getSymbol "x", getSymbol "y", getSymbol "z", Degrees => {1,1,3}]; use A; g := A_2^2 - A_0^6 - A_1^6;
    B := (ZZ/p)[getSymbol "s", getSymbol "t"];
    (S, I) := segre(p, A, ideal g, B, ideal 0_B, {{A_0, A_1}, {A_2}}, {gens B, flatten entries basis(3, B)}, {1, 3});
    runExample("C2xP1_p" | p, "section ring of C x P^1 (C: z^2 = x^6 + y^6 in P(1,1,3), genus 2), sum of O(n)xO(n)", S, I,
        "curve smooth: " | toString smoothOffVertex ideal g | "; (A4) not computed by Jacobian (G_m acts freely on the product of punctured cones; argument in the note)"));
