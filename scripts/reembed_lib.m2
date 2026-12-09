-- reembed_lib.m2 -- helpers for T030 (toric resolution in given coordinates / after a coordinate
-- change / after re-embedding).  Loaded by scripts/reembed_*.m2 and scripts/twostep_*.m2.
-- Nothing here changes src/ or package/.
--
-- chartCheck(I, rayList, coneList): for a regular fan refining the orthant (rays = rows, cones = lists
-- of ray indices) and an ideal I of k[x_1..x_n]:
--   in the chart of each maximal cone, total transform -> strict transform St = closure of the part on
--   the torus (saturation by the product of ALL chart coordinates), then for every subset tau of the
--   chart coordinates the scheme  V(St) cap {y_j = 0, j in tau}  must be empty or smooth of
--   codimension codim(St) inside the affine space {y_j = 0, j in tau}  (Jacobian criterion with
--   minors of size codim(St); the base fields used are perfect).
--     tau = {}                      : smoothness of the strict transform
--     tau inside exceptional rays   : transversality to the exceptional divisors
--     any tau                       : transversality to the whole toric boundary (including the strict
--                                     transforms of the coordinate hyperplanes)
--   A ray is called exceptional if it is not a standard basis vector.
-- Returns a HashTable; prints nothing.
load(currentFileDirectory | "../src/qh.m2")

-- primitive integer vector on the ray of a rational vector
primZ = v -> (
    d := lcm apply(v, c -> denominator(c/1));
    z := apply(v, c -> lift(c*d, ZZ));
    g := gcd z;
    apply(z, c -> c // g));

isBasisVec = v -> (#select(v, c -> c != 0) == 1 and sum v == 1);

chartCheck = (I, rayList, coneList) -> (
    R := ring I; kk := coefficientRing R; n := numgens R;
    Yr := kk[apply(n, j -> (getSymbol "yy")_j)];
    c0 := codim I;
    stripMono := g -> (ex := exponents g; g // product(n, j -> Yr_j^(min apply(ex, e -> e#j))));
    badSmooth := {}; badExc := {}; badAll := {}; meets := new MutableHashTable; nonempty := 0;
    for sigma in coneList do (
        V := rayList_sigma;
        It := sub(I, matrix{ apply(n, i -> product(n, j -> Yr_j^(V#j#i))) });
        -- strict transform: remove the monomial factor of each generator first (cheap), then saturate
        -- by each chart coordinate in turn; same ideal as saturate(It, product of the coordinates).
        St := ideal apply(select(flatten entries gens It, g -> g != 0), stripMono);
        for j from 0 to n-1 do St = saturate(St, Yr_j);
        if St == ideal 1_Yr then continue;
        nonempty = nonempty + 1;
        for tau in subsets toList(0..n-1) do (
            Z := St + ideal apply(tau, j -> Yr_j);
            if Z == ideal 1_Yr then continue;
            if #tau == 1 then meets#(sigma#(tau#0)) = (dim Z, degree Z);
            -- restrict to the stratum closure {y_j = 0, j in tau} (an affine space) and apply the Jacobian
            -- criterion there: Zr must be smooth of codimension c0 in it.
            Zr := trim (map(Yr, Yr, apply(n, j -> if member(j, tau) then 0_Yr else Yr_j))) St;
            S := if Zr == 0 then ideal apply(tau, j -> Yr_j)            -- the whole stratum lies in the strict transform
                 else Zr + minors(c0, jacobian Zr) + ideal apply(tau, j -> Yr_j);
            if S != ideal 1_Yr then (
                isExcTau := all(tau, j -> not isBasisVec V#j);
                rec := (sigma, apply(tau, j -> V#j));
                if #tau == 0 then badSmooth = append(badSmooth, rec)
                else if isExcTau then badExc = append(badExc, rec)
                else badAll = append(badAll, rec))));
    new HashTable from {"charts" => #coneList, "chartsNonempty" => nonempty,
        "smooth" => (#badSmooth == 0), "transverseExc" => (#badSmooth == 0 and #badExc == 0),
        "transverseAll" => (#badSmooth == 0 and #badExc == 0 and #badAll == 0),
        "badSmooth" => badSmooth, "badExc" => badExc, "badAll" => badAll,
        "meets" => apply(sort keys meets, j -> rayList#j),
        -- (ray, dim, degree) of  strict transform cap D_ray  as seen in the last chart containing the ray
        "meetInfo" => apply(sort keys meets, j -> (rayList#j, meets#j))});

-- one log line
reportCheck = (tag, fields, res) -> (
    << tag;
    for s in fields do << "\t" << s;
    << "\tcharts=" << res#"charts" << "\tchartsNonempty=" << res#"chartsNonempty"
       << "\tsmooth=" << res#"smooth" << "\ttransverseExc=" << res#"transverseExc" << "\ttransverseAll=" << res#"transverseAll"
       << "\tmeets(ray,(dim,degree))=" << toString(res#"meetInfo") << endl;
    if #(res#"badSmooth") > 0 then << "  singular in charts (rays of the cone): " << toString unique apply(res#"badSmooth", b -> b#0) << endl;
    if #(res#"badExc") > 0 then << "  not transverse to exceptional strata (rays): " << toString unique apply(res#"badExc", b -> b#1) << endl;
    if #(res#"badAll") > 0 then << "  not transverse to boundary strata involving a coordinate hyperplane (rays): " << toString unique apply(res#"badAll", b -> b#1) << endl;
    stdio << flush);

-- the fan used by toricResolve / toricResolveIdeal of src/qh.m2
fanWeighted = (n, w) -> (
    X := makeSmooth toricBlowup(toList(0..n-1), affineSpace n, w);
    (rays X, max X));

-- regular refinement of the dual fan of the Newton polyhedron  Gamma_+(g) = conv(supp g) + orthant
-- (g = product of the given polynomials: the dual fan of a Minkowski sum is the common refinement).
fanNewton = polys -> (
    g := product polys; R := ring g; n := numgens R;
    es := apply(listForm g, pr -> pr#0);
    P := (convexHull transpose matrix es) + posHull id_(ZZ^n);
    (A, b) := halfspaces P;                       -- A x <= b ; inner normals are the rows of -A
    nrmQ := entries(-A); bb := flatten entries(-b);
    vs := entries transpose vertices P;
    cones := apply(vs, v -> select(toList(0..#nrmQ-1), j -> sum apply(n, i -> nrmQ#j#i * v#i) == bb#j));
    nrm := apply(nrmQ, primZ);
    -- maximal cones only (vertices of the polyhedron <-> maximal cones of the dual fan)
    X := normalToricVariety(nrm, cones);
    X = makeSmooth makeSimplicial X;
    (rays X, max X));

-- regular fan in the plane from a list of primitive vectors in the closed quadrant (sorted by slope),
-- refined by hand: between u and v with det = d > 1 insert (u + k v)/d for the k in 1..d-1 making it
-- integral, and recurse.  Returns (rays, cones).
fan2D = vecs -> (
    L := unique({{1,0}} | vecs | {{0,1}});
    L = sort(L, v -> if v#0 == 0 then infinity else v#1/v#0);
    refine := (u, v) -> (
        d := u#0*v#1 - u#1*v#0;
        if d == 1 then return {};
        k := first select(toList(1..d-1), k -> all(2, i -> (u#i + k*v#i) % d == 0));
        m := apply(2, i -> (u#i + k*v#i) // d);
        g := gcd(m#0, m#1); m = apply(m, c -> c // g);
        refine(u, m) | {m} | refine(m, v));
    out := {L#0};
    for i from 1 to #L-1 do out = out | refine(L#(i-1), L#i) | {L#i};
    (out, apply(#out - 1, i -> {i, i+1})));

-- inner normals of the compact edges of the Newton polygon of a polynomial in two variables
newtonNormals2D = f -> (
    es := apply(listForm f, pr -> pr#0);
    P := (convexHull transpose matrix es) + posHull id_(ZZ^2);
    (A, b) := halfspaces P;
    apply(select(entries(-A), v -> all(v, c -> c > 0)), primZ));

-- Newton degeneracy, same test as qhReport (closed orthant, Jacobian on the torus)
degenerateFaces = f -> (
    R := ring f; n := numgens R;
    select(initialForms f, g -> (
        IJ := ideal g + ideal apply(n, i -> diff(R_i, g));
        saturate(IJ, product gens R) != ideal(1_R))));

-- length of the part of a 0-dimensional (or empty) ideal J supported at the origin
lengthAtOrigin = J -> (
    R := ring J; m := ideal gens R;
    if J == ideal 1_R then return 0;
    Jrest := saturate(J, m);
    degree J - (if Jrest == ideal 1_R then 0 else degree Jrest));
