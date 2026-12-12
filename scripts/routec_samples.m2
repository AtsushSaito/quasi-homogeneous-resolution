-- routec_samples.m2 -- samples for task T049.  Names of the hypersurface samples follow src/corpus.m2
-- (same equation and weights), so that results/summary.tsv can be compared.
smpH = (name, p, f, w) -> new HashTable from {"name" => name, "p" => p, "vars" => take({"x","y","z","u","v"}, #w), "w" => w, "gens" => {f}};
routecSamples = {
    -- the plan's hand example (§3.6): k[x,y], weights (1,2)
    new HashTable from {"name" => "plane12_p2", "p" => 2, "vars" => {"x","y"}, "w" => {1,2}, "gens" => {}},
    new HashTable from {"name" => "plane12_p3", "p" => 3, "vars" => {"x","y"}, "w" => {1,2}, "gens" => {}},
    new HashTable from {"name" => "plane23_p3", "p" => 3, "vars" => {"x","y"}, "w" => {2,3}, "gens" => {}},
    -- A_n
    smpH("A2_p2_w1n1", 2, "x*y + z^3", {1,2,1}),
    smpH("A4_p2_w1n1", 2, "x*y + z^5", {1,4,1}),
    smpH("A3_p2_whh1", 2, "x*y + z^4", {2,2,1}),
    smpH("A3_p3_w1n1", 3, "x*y + z^4", {1,3,1}),
    smpH("A5_p3_whh1", 3, "x*y + z^6", {3,3,1}),
    smpH("A5_p5_w1n1", 5, "x*y + z^6", {1,5,1}),
    -- D_n
    smpH("D40_p2", 2, "z^2 + x^2*y + x*y^2", {2,2,3}),
    smpH("D50_p2", 2, "z^2 + x^2*y + y^2*z", {3,2,4}),
    smpH("D4_p3", 3, "z^2 + x^2*y + y^3", {2,2,3}),
    smpH("D6_p5", 5, "z^2 + x^2*y + y^5", {4,2,5}),
    -- E_n
    smpH("E60_p2", 2, "z^2 + x^3 + y^2*z", {4,3,6}),
    smpH("E6_p3", 3, "z^2 + x^3 + y^4", {4,3,6}),
    smpH("E7_p2", 2, "z^2 + x^3 + x*y^3", {6,4,9}),
    smpH("E7_p3", 3, "z^2 + x^3 + x*y^3", {6,4,9}),
    smpH("E8_p2", 2, "z^2 + x^3 + y^5", {10,6,15}),
    smpH("E8_p3", 3, "z^2 + x^3 + y^5", {10,6,15}),
    smpH("E8_p5", 5, "z^2 + x^3 + y^5", {10,6,15}),
    -- not rational double points
    smpH("BP237_p7", 7, "x^2 + y^3 + z^7", {21,14,6}),
    smpH("Et8_p5", 5, "x^6 + y^3 + z^2", {1,2,3}),
    -- Et8_p2 is NOT an isolated singularity (x^6 + z^2 is a square in characteristic 2): second negative control
    smpH("ctrl_Et8_p2", 2, "x^6 + y^3 + z^2", {1,2,3}),
    -- dimension 3
    smpH("BP2223_p3", 3, "x^2 + y^2 + z^2 + u^3", {3,3,3,2}),
    smpH("nwf2221_p2", 2, "x*y + z^2 + z*u^2 + u^4", {2,2,2,1}),
    smpH("curvemu3_p3", 3, "x^2 + y^2 + z^2 + u^6", {3,3,3,1}),
    smpH("dim3mixed_p3", 3, "x^2 + y^2 + z^3 + z*u^4 + u^6", {3,3,2,1}),
    smpH("BP2235_p5", 5, "x^2 + y^2 + z^3 + u^5", {15,15,10,6}),
    -- non-hypersurfaces
    -- cone over the twisted cubic, standard grading (no stabilisers: 0 steps expected)
    new HashTable from {"name" => "twcubic_p2", "p" => 2, "vars" => {"x","y","z","u"}, "w" => {1,1,1,1},
        "gens" => {"x*z - y^2", "y*u - z^2", "x*u - y*z"}},
    -- k[a,b]^{mu_5}, weights (1,2), generators a^5, a^3 b, a b^2, b^5 graded by deg a = 1, deg b = 3
    new HashTable from {"name" => "cyc5_12_p5", "p" => 5, "vars" => {"x","y","z","u"}, "w" => {5,6,7,15},
        "gens" => {"y^2 - x*z", "z^3 - y*u", "y*z^2 - x*u"}},
    new HashTable from {"name" => "cyc5_12_p3", "p" => 3, "vars" => {"x","y","z","u"}, "w" => {5,6,7,15},
        "gens" => {"y^2 - x*z", "z^3 - y*u", "y*z^2 - x*u"}},
    -- weighted complete intersections of degrees 8, 9 in weights (2,3,4,5).  (The singular locus of the first
    -- is the origin for p = 3, 5 and a curve for p = 2; of the second: the origin for p = 2, 5.)
    new HashTable from {"name" => "wci2345a_p3", "p" => 3, "vars" => {"x","y","z","u"}, "w" => {2,3,4,5},
        "gens" => {"y*u + z^2 + x^4", "z*u + y^3 + x^3*y"}},
    new HashTable from {"name" => "wci2345a_p5", "p" => 5, "vars" => {"x","y","z","u"}, "w" => {2,3,4,5},
        "gens" => {"y*u + z^2 + x^4", "z*u + y^3 + x^3*y"}},
    new HashTable from {"name" => "wci2345b_p2", "p" => 2, "vars" => {"x","y","z","u"}, "w" => {2,3,4,5},
        "gens" => {"x^4 + x^2*z + z^2 + y*u", "x^3*y + y^3 + z*u"}},
    -- NEGATIVE CONTROL (not an isolated singularity: singular along the z-axis; hypothesis (A4) fails).
    -- The smoothness tests are expected to report a failure here.
    smpH("ctrl_nonisolated_p5", 5, "x^2 + y^3", {3,2,1})
    };
routecByName = new HashTable from apply(routecSamples, s -> s#"name" => s);
