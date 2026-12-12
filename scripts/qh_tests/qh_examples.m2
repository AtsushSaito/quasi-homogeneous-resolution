-- qh_examples.m2 -- catalogue of test rings.  exs#name = function p -> (variable names, weights, generators as strings)
-- Variable names "s" and "t1","t2",.. are reserved by the route C library.
-- A ring that is not an isolated singularity in the given characteristic is REJECTED by the harness
-- (recorded, not silently dropped).
hyp = (v, w, f) -> (p -> (v, w, {f}));
ci  = (v, w, L) -> (p -> (v, w, L));
xyz = {"x","y","z"}; xyzw = {"x","y","z","w"}; x5 = {"x","y","z","u","v"}; x6 = {"x","y","z","u","v","w"};

-- kernel of a ring map P = k[names] -> T given by images (strings in the variables of T); T may be a quotient
kerOf = (p, names, wts, tnames, trel, imgs) -> (
    T0 := (kkOf p)[apply(tnames, getSymbol)];
    use T0;
    T := if #trel == 0 then T0 else T0/ideal apply(trel, value);
    use T;
    im := apply(imgs, m -> promote(value m, T));
    P := (kkOf p)[apply(names, getSymbol), Degrees => wts];
    I := trim kernel map(T, P, im);
    (names, wts, apply(flatten entries gens I, toString)));
segre = (trelA, na, nb) -> (p -> (
    an := take({"aa","bb","cc","dd"}, na); bn := take({"ee","ff","gg","hh"}, nb);
    names := take({"x","y","z","u","v","w","xx","yy","zz","uu","vv","ww"}, na*nb);
    kerOf(p, names, toList(na*nb:1), an | bn, trelA, flatten apply(an, a -> apply(bn, b -> a | "*" | b)))));
veronese = (nv, d) -> (p -> (
    an := take({"aa","bb","cc","dd"}, nv);
    T := QQ[apply(an, getSymbol)];
    mons := apply(flatten entries basis(d, T), toString);
    names := apply(#mons, i -> "x" | toString i);
    kerOf(p, names, toList(#mons:1), an, {}, mons)));
-- ring of constants of the additive vector field  delta = b^p d/da + c^p d/db + a^p d/dc  on k[a,b,c] (char p > 0):
-- an alpha_p-quotient; delta has an isolated zero, so R is a normal isolated singularity of dimension 3.
alphaP = dmax -> (p -> (
    if p == 0 then error "alphaP needs p > 0";
    kk := ZZ/p; V := kk[getSymbol "aa", getSymbol "bb", getSymbol "cc"];
    a := V_0; b := V_1; c := V_2;
    del := f -> b^p*diff(a,f) + c^p*diff(b,f) + a^p*diff(c,f);
    gl := {};
    for d from 1 to dmax do (
        B := basis(d, V);
        K := gens kernel sub(last coefficients(matrix {apply(flatten entries B, del)}), kk);
        els := flatten entries (B * K);
        old := if #gl == 0 then {} else (
            T := kk[(getSymbol "tt")_1..(getSymbol "tt")_(#gl), Degrees => apply(gl, g -> first degree g)];
            flatten entries (map(V, T, gl)) basis(d, T));
        sp := if #old == 0 then map(kk^(numColumns B), kk^0, 0) else sub(last coefficients(matrix {old}, Monomials => B), kk);
        for e in els do (
            cc := sub(last coefficients(matrix {{e}}, Monomials => B), kk);
            if rank(sp | cc) > rank sp then (gl = append(gl, e); sp = sp | cc)));
    names := apply(#gl, i -> "x" | toString i);
    kerOf(p, names, apply(gl, g -> first degree g), {"aa","bb","cc"}, {}, apply(gl, toString))));

exs = new MutableHashTable;
---------------------------------------------------------------- surfaces (D = 2)
exs#"A1"      = hyp(xyz, {1,1,1}, "x*y+z^2");
exs#"A2"      = hyp(xyz, {1,2,1}, "x*y+z^3");
exs#"A2b"     = hyp(xyz, {3,3,2}, "x*y+z^3");                 -- same ring, non-free grading
exs#"A3"      = hyp(xyz, {1,3,1}, "x*y+z^4");
exs#"A4"      = hyp(xyz, {2,3,1}, "x*y+z^5");
exs#"A4b"     = hyp(xyz, {5,5,2}, "x*y+z^5");
exs#"A6"      = hyp(xyz, {7,7,2}, "x*y+z^7");
exs#"D4"      = hyp(xyz, {3,2,2}, "x^2+y^2*z+z^3");           -- p odd
exs#"D5"      = hyp(xyz, {4,3,2}, "x^2+y^2*z+z^4");
exs#"D6"      = hyp(xyz, {5,4,2}, "x^2+y^2*z+z^5");
exs#"D7"      = hyp(xyz, {6,5,2}, "x^2+y^2*z+z^6");
exs#"D4c2"    = hyp(xyz, {2,2,3}, "z^2+x^2*y+x*y^2");         -- Artin's D_4^0 (char 2 form), m = 2
exs#"D5c2"    = hyp(xyz, {3,2,4}, "z^2+x^2*y+y^2*z");         -- D_5^0
exs#"D6c2"    = hyp(xyz, {4,2,5}, "z^2+x^2*y+x*y^3");         -- D_6^0
exs#"D7c2"    = hyp(xyz, {5,2,6}, "z^2+x^2*y+y^3*z");         -- D_7^0
exs#"E6"      = hyp(xyz, {4,3,6}, "x^3+y^4+z^2");
exs#"E6c2"    = hyp(xyz, {4,3,6}, "z^2+x^3+y^2*z");           -- E_6^0 in char 2
exs#"E7"      = hyp(xyz, {6,4,9}, "z^2+x^3+x*y^3");
exs#"E8"      = hyp(xyz, {10,6,15}, "z^2+x^3+y^5");
exs#"cubic"   = hyp(xyz, {1,1,1}, "x^3+y^3+z^3");             -- simple elliptic, a = 0
exs#"cubicW"  = hyp(xyz, {1,1,1}, "y^2*z-x^3+x*z^2");         -- smooth cubic also in char 3
exs#"Et7"     = hyp(xyz, {1,1,2}, "x^4+y^4+z^2");             -- simple elliptic E~7
exs#"Et8"     = hyp(xyz, {1,2,3}, "x^6+y^3+z^2");             -- simple elliptic E~8
exs#"x2y3z7"  = hyp(xyz, {21,14,6}, "x^2+y^3+z^7");           -- a = 1
exs#"quartic" = hyp(xyz, {1,1,1}, "x^4+y^4+z^4");             -- a = 1
exs#"klein"   = hyp(xyz, {1,1,1}, "x^3*y+y^3*z+z^3*x");       -- smooth quartic in char 2
exs#"quintic" = hyp(xyz, {1,1,1}, "x^5+y^5+z^5+x*y*z^3");     -- a = 2
exs#"x2y5z5"  = hyp(xyz, {5,2,2}, "x^2+y^5+z^5");             -- a = 1
exs#"x2y3z11" = hyp(xyz, {33,22,6}, "x^2+y^3+z^11");
exs#"x3y4z5"  = hyp(xyz, {20,15,12}, "x^3+y^4+z^5");          -- a = 13
exs#"x3y3z4"  = hyp(xyz, {4,4,3}, "x^3+y^3+z^4");             -- a = 1
exs#"x2y4z5"  = hyp(xyz, {10,5,4}, "x^2+y^4+z^5");            -- a = 1
exs#"x2y3z9m" = hyp(xyz, {9,6,2}, "x^2+y^3+z^9+y*z^6");
exs#"x3y3z6"  = hyp(xyz, {2,2,1}, "x^3+y^3+z^6");
exs#"x4y4z8"  = hyp(xyz, {2,2,1}, "x^4+y^4+z^8");
exs#"w469"    = hyp(xyz, {4,6,9}, "x^9+y^6+z^4");
exs#"chain235"= hyp(xyz, {7,5,3}, "x^2*y+y^3*z+z^5+x*z^4");   -- chain-type, weights pairwise coprime, d = 19 ... (checked by the harness)
---------------------------------------------------------------- threefolds (D = 3)
exs#"3A1"     = hyp(xyzw, {1,1,1,1}, "x*y+z*w");
exs#"3cubic"  = hyp(xyzw, {1,1,1,1}, "x^3+y^3+z^3+w^3");      -- d = 3 < 4
exs#"3cubicB" = hyp(xyzw, {1,1,1,1}, "x^2*y+y^2*z+z^2*w+w^2*x"); -- for char 3
exs#"3quartic"= hyp(xyzw, {1,1,1,1}, "x^4+y^4+z^4+w^4");      -- d = 4 = sum w
exs#"3quarticB"=hyp(xyzw, {1,1,1,1}, "x^3*y+y^3*z+z^3*w+w^3*x"); -- for char 2
exs#"3quintic"= hyp(xyzw, {1,1,1,1}, "x^5+y^5+z^5+w^5");      -- d = 5 > 4
exs#"3quinticB"=hyp(xyzw, {1,1,1,1}, "x^4*y+y^4*z+z^4*w+w^4*x");
exs#"3fold223"= hyp(xyzw, {3,3,3,2}, "x^2+y^2+z^2+w^3");
exs#"3f2223c2"= hyp(xyzw, {3,3,3,2}, "x*y+z^2+w^3");
exs#"3f3_6"   = hyp(xyzw, {2,2,2,1}, "x^3+y^3+z^3+w^6");      -- a = -1
exs#"3f4_8"   = hyp(xyzw, {2,2,2,1}, "x^4+y^4+z^4+w^8");      -- a = 1
exs#"3f5_10"  = hyp(xyzw, {2,2,2,1}, "x^5+y^5+z^5+w^10");     -- a = 3
exs#"3f2336"  = hyp(xyzw, {3,2,2,1}, "x^2+y^3+z^3+w^6");      -- d = 6 < 8
exs#"3f2366"  = hyp(xyzw, {3,2,1,1}, "x^2+y^3+z^6+w^6");      -- d = 6 < 7
exs#"3f2377"  = hyp(xyzw, {21,14,6,6}, "x^2+y^3+z^7+w^7");    -- d = 42 < 47
exs#"3f23742" = hyp(xyzw, {21,14,6,1}, "x^2+y^3+z^7+w^42");   -- d = 42 = sum w
exs#"3f2345"  = hyp(xyzw, {30,20,15,12}, "x^2+y^3+z^4+w^5");  -- d = 60 < 77
exs#"3f3334"  = hyp(xyzw, {4,4,4,3}, "x^3+y^3+z^3+w^4");      -- d = 12 < 15
exs#"3f3444"  = hyp(xyzw, {4,3,3,3}, "x^3+y^4+z^4+w^4");      -- d = 12 < 13
exs#"3f4445"  = hyp(xyzw, {5,5,5,4}, "x^4+y^4+z^4+w^5");      -- d = 20 > 19
exs#"3f2555"  = hyp(xyzw, {5,2,2,2}, "x^2+y^5+z^5+w^5+y*z*w^3"); -- d = 10 < 11
exs#"3f2666"  = hyp(xyzw, {3,1,1,1}, "x^2+y^6+z^6+w^6");      -- d = 6 = sum w
exs#"3f2777"  = hyp(xyzw, {7,2,2,2}, "x^2+y^7+z^7+w^7");      -- d = 14 > 13
---------------------------------------------------------------- fourfolds (D = 4)
exs#"4A1"     = hyp(x5, {1,1,1,1,1}, "x*y+z*u+v^2");
exs#"4cubic"  = hyp(x5, {1,1,1,1,1}, "x^3+y^3+z^3+u^3+v^3");  -- d = 3 < 5
exs#"4cubicB" = hyp(x5, {1,1,1,1,1}, "x^2*y+y^2*z+z^2*u+u^2*v+v^2*x");
exs#"4quartic"= hyp(x5, {1,1,1,1,1}, "x^4+y^4+z^4+u^4+v^4");  -- d = 4 < 5
exs#"4quintic"= hyp(x5, {1,1,1,1,1}, "x^5+y^5+z^5+u^5+v^5");  -- d = 5 = sum w
exs#"4quinticB"=hyp(x5, {1,1,1,1,1}, "x^4*y+y^4*z+z^4*u+u^4*v+v^4*x");
exs#"4sextic" = hyp(x5, {1,1,1,1,1}, "x^6+y^6+z^6+u^6+v^6");  -- d = 6 > 5
exs#"4sexticB"= hyp(x5, {1,1,1,1,1}, "x^5*y+y^5*z+z^5*u+u^5*v+v^5*x");
exs#"4f22223" = hyp(x5, {3,3,3,3,2}, "x*y+z*u+v^3");          -- d = 6 < 14
exs#"4f33336" = hyp(x5, {2,2,2,2,1}, "x^3+y^3+z^3+u^3+v^6");  -- d = 6 < 9
exs#"4f5_10"  = hyp(x5, {2,2,2,2,1}, "x^5+y^5+z^5+u^5+v^10"); -- d = 10 > 9
exs#"4f22246" = hyp(x5, {6,6,6,3,2}, "x*y+z^2+u^4+v^6");      -- d = 12 < 23
---------------------------------------------------------------- complete intersections
exs#"ci22P3"  = ci(xyzw, {1,1,1,1}, {"x^2+y^2+z^2+w^2", "x^2+2*y^2+3*z^2+4*w^2"});                 -- elliptic quartic, D = 2, a = 0
exs#"ci22P3c2"= ci(xyzw, {1,1,1,1}, {"x*y+z*w", "x^2+y^2+x*z+y*w+z^2+z*w"});                        -- char 2 candidate
exs#"ci23P3"  = ci(xyzw, {1,1,1,1}, {"x*y+z*w", "x^3+y^3+z^3+w^3+x*z^2"});                         -- canonical genus 4, D = 2, a = 1
exs#"ci22P4"  = ci(x5, {1,1,1,1,1}, {"x^2+y^2+z^2+u^2+v^2", "x^2+2*y^2+3*z^2+4*u^2+5*v^2"});        -- del Pezzo 4, D = 3, a = -1
exs#"ci22P4c2"= ci(x5, {1,1,1,1,1}, {"x*y+z*u+v^2", "x*z+y*u+x^2+u*v+y^2"});
exs#"ci23P4"  = ci(x5, {1,1,1,1,1}, {"x*y+z*u+v^2", "x^3+y^3+z^3+u^3+v^3"});                       -- K3, D = 3, a = 0
exs#"ci33P4"  = ci(x5, {1,1,1,1,1}, {"x^3+y^3+z^3+u^3+v^3", "x^2*y+y^2*z+z^2*u+u^2*v+v^2*x"});      -- D = 3, a = 1
exs#"ci22P5"  = ci(x6, {1,1,1,1,1,1}, {"x*y+z*u+v*w", "x^2+y^2+z^2+u^2+v^2+w^2+x*z+u*w"});         -- D = 4, a = -2
exs#"ci33P5"  = ci(x6, {1,1,1,1,1,1}, {"x^3+y^3+z^3+u^3+v^3+w^3", "x^2*y+y^2*z+z^2*u+u^2*v+v^2*w+w^2*x"}); -- CY3, D = 4, a = 0
exs#"wci2345a"= ci({"x","y","z","u"}, {2,3,4,5}, {"y*u + z^2 + x^4", "z*u + y^3 + x^3*y"});         -- D = 2, weighted
exs#"wci2345b"= ci({"x","y","z","u"}, {2,3,4,5}, {"x^4 + x^2*z + z^2 + y*u", "x^3*y + y^3 + z*u"});
exs#"wci1123" = ci({"x","y","z","u","v"}, {1,1,1,2,3}, {"u^2+x^4+y^4+z^4", "v^2+x^6+y^6+z^6+u^3"}); -- D = 3, d = (4,6), a = 2
exs#"wci1122" = ci({"x","y","z","u","v"}, {1,1,1,2,2}, {"u^2+v^2+x^4+y^4+z^4", "u*v+x^4+2*y^4+3*z^4"}); -- D = 3, a = 1
---------------------------------------------------------------- not Cohen-Macaulay / quotients / non-normal
exs#"segExP1" = segre({"aa^3+bb^3+cc^3"}, 3, 2);              -- cone over E x P^1 (ruled, irregular), D = 3
exs#"segEWxP1"= segre({"bb^2*cc-aa^3+aa*cc^2"}, 3, 2);        -- same with a cubic smooth in char 3
exs#"segC3xP1"= segre({"aa^4+bb^4+cc^4"}, 3, 2);              -- cone over (genus 3) x P^1, D = 3
exs#"segKlxP1"= segre({"aa^3*bb+bb^3*cc+cc^3*aa"}, 3, 2);     -- same with the Klein quartic
exs#"segExP2" = segre({"aa^3+bb^3+cc^3"}, 3, 3);              -- cone over E x P^2, D = 4
exs#"segP1P1" = segre({}, 2, 2);                              -- CM control: cone over P^1 x P^1 (= 3A1)
exs#"segP1P2" = segre({}, 2, 3);                              -- CM control, D = 4, determinantal
exs#"segExE"  = (p -> kerOf(p, {"x","y","z","u","v","w","xx","yy","zz"}, toList(9:1), {"aa","bb","cc","ee","ff","gg"},
                  {"aa^3+bb^3+cc^3", "ee^3+ff^3+gg^3"}, flatten apply({"aa","bb","cc"}, a -> apply({"ee","ff","gg"}, b -> a | "*" | b))));  -- cone over the abelian surface E x E
exs#"segEWxEW"= (p -> kerOf(p, {"x","y","z","u","v","w","xx","yy","zz"}, toList(9:1), {"aa","bb","cc","ee","ff","gg"},
                  {"bb^2*cc-aa^3+aa*cc^2", "ff^2*gg-ee^3+ee*gg^2"}, flatten apply({"aa","bb","cc"}, a -> apply({"ee","ff","gg"}, b -> a | "*" | b))));
exs#"ver2_3"  = veronese(2, 3);                               -- 1/3(1,1), twisted cubic cone
exs#"ver2_4"  = veronese(2, 4);                               -- 1/4(1,1)
exs#"ver3_2"  = veronese(3, 2);                               -- 1/2(1,1,1)
exs#"ver3_3"  = veronese(3, 3);                               -- 1/3(1,1,1)
exs#"ver4_2"  = veronese(4, 2);                               -- 1/2(1,1,1,1), D = 4
exs#"cyc5_12" = (p -> kerOf(p, {"x","y","z","u"}, {5,6,7,15}, {"aa","bb"}, {}, {"aa^5","aa^3*bb","aa*bb^2","bb^5"}));   -- 1/5(1,2), deg a = 1, deg b = 3
exs#"cyc3_111w"= (p -> kerOf(p, {"x0","x1","x2","x3","x4","x5","x6"}, {2,2,3,3,3,3,3}, {"aa","bb","cc"}, {},
                  {"aa*cc","bb*cc","aa^3","aa^2*bb","aa*bb^2","bb^3","cc^3"}));   -- k[a,b,c]^{mu_3}, weights 1/3(1,1,2), graded by deg a = deg b = deg c = 1: gens of degree 2 and 3
exs#"nonnormal"= (p -> kerOf(p, {"x","y","z","u"}, {2,2,3,3}, {"aa","bb"}, {}, {"bb","aa^2","aa*bb","aa^3"}));      -- deg a = 1, deg b = 2; plane with a non-normal point
exs#"ratquartic"=(p -> kerOf(p, {"x","y","z","u"}, {1,1,1,1}, {"aa","bb"}, {}, {"aa^4","aa^3*bb","aa*bb^3","bb^4"}));  -- not projectively normal, D = 2
exs#"projVer" = (p -> kerOf(p, {"x","y","z","u","v"}, {1,1,1,1,1}, {"aa","bb","cc"}, {},
                  {"aa^2+bb*cc","bb^2+aa*cc","cc^2+aa*bb","aa*bb+bb*cc","aa*cc+2*bb*cc"}));   -- a projection of the Veronese surface to P^4 (checked by the harness)
exs#"alphaP"  = alphaP(9);                                    -- k[a,b,c]^delta: predicted failure of (omega)-vanishing (H^2_m in negative degree)
exs#"alphaP2d"= (p -> (if p == 0 then error "needs p > 0";
                  kerOf(p, {"x","y","z"}, {p, p, p+1}, {"aa","bb"}, {}, {"aa^" | toString p, "bb^" | toString p, "aa^" | toString(p+1) | "-bb^" | toString(p+1)})));  -- k[a,b]^(b^p d/da + a^p d/db), D = 2 (candidate; see log)
exs#"ci33P5f" = ci(x6, {1,1,1,1,1,1}, {"x^3+y^3+z^3+u^3+v^3+w^3", "y^3+2*z^3+3*u^3+4*v^3+5*w^3"});   -- CY3, D = 4, a = 0 (p >= 7 or 0)
exs#"ci24P5f" = ci(x6, {1,1,1,1,1,1}, {"x^2+y^2+z^2+u^2+v^2+w^2", "y^4+2*z^4+3*u^4+4*v^4+5*w^4"});   -- D = 4, a = 0
exs#"ci22P5f" = ci(x6, {1,1,1,1,1,1}, {"x^2+y^2+z^2+u^2+v^2+w^2", "y^2+2*z^2+3*u^2+4*v^2+5*w^2"});   -- D = 4, a = -2
exs#"ci23P5f" = ci(x6, {1,1,1,1,1,1}, {"x*y+z*u+v*w", "x^3+y^3+z^3+u^3+v^3+w^3"});                    -- D = 4, a = -1 (boundary - 1)
exs#"wci1122f"= ci({"x","y","z","u","v"}, {1,1,1,2,2}, {"u^2+v^2+x^4+y^4+z^4", "u^2+2*v^2+3*x^4+4*y^4+5*z^4"}); -- D = 3, d = (4,4), a = 1
exs#"wci1112f"= ci({"x","y","z","u","v"}, {1,1,1,1,2}, {"v^2+x^4+y^4+z^4+u^4", "x^2+2*y^2+3*z^2+4*u^2"});       -- D = 3, d = (4,2), a = 0

-- examples whose isolatedness is NOT machine-checked (the Jacobian criterion is too expensive in this codimension)
trusted = new MutableHashTable;
trusted#"segExE"   = "product of two smooth plane cubics in the Segre embedding";
trusted#"segEWxEW" = "product of two smooth plane cubics in the Segre embedding";
trusted#"segExP2"  = "product of a smooth plane cubic and P^2 in the Segre embedding";
trusted#"ver3_3"   = "Veronese subring of a polynomial ring (cone over a Veronese embedding of P^2)";
trusted#"ver4_2"   = "Veronese subring of a polynomial ring (cone over a Veronese embedding of P^3)";
