-- routec_toy_mu3.m2 -- task T049: the second hand example of lean/PLAN-scheme-M.md §3.6:
-- A = k[x1, x2, u, u^-1], degrees 1, 2, 3 (mu_3 with characters (1,2) inside a torus), every prime good.
-- Prints the stabiliser indices of all nonempty strata after each step.  usage: M2 --script scripts/routec_toy_mu3.m2 -- p=3
load (currentFileDirectory | "routec_lib.m2");
p = 3; for a in scriptCommandLine do (m := regex("^p=(.*)$", a); if m =!= null then p = value substring(m#1, a));
R = mkRing(p, {"x1", "x2", "u", "ui"});
st = new MutableHashTable from {"R" => R, "I" => ideal(R_2 * R_3 - 1), "names" => {"x1", "x2", "u", "ui"},
    "degs" => {{1}, {2}, {3}, {-3}}, "G" => {{}}, "chi" => {0}, "Lambda" => {}, "track" => {}, "dim" => 3, "step" => 0, "q" => 0};
while true do (
    strata = goodStrata st;
    idx = apply(strata, sig -> latIndex(st#"degs", sig));
    out tab {"TOY", "p=" | toString p, "step=" | toString(st#"step"), "degs=" | toString(st#"degs"), "ideal=" | toString(st#"I"),
        "G=" | fmtG st, "singOnGood=" | toString(#singOnGood st)};
    for i from 0 to #strata - 1 do out tab {"TOYSTRATUM", "step=" | toString(st#"step"), fmtSig(st, strata#i), "index=" | toString(idx#i)};
    rmax = max idx;
    if rmax == 1 or st#"step" >= 6 then break;
    sig0 = strata#(first select(#strata, i -> idx#i == rmax));
    (r, om) = charFor(st#"degs", sig0, "max", 1);
    out tab {"TOYSTEP", "P0=" | fmtSig(st, sig0), "index=" | toString rmax, "r=" | toString r, "omega=" | toString om};
    st = stepState(st, r, om));
out tab {"TOYEND", "steps=" | toString(st#"step"), "free=" | toString(rmax == 1)};
