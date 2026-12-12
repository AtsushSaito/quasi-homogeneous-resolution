-- routec_review_batch.m2 -- T048.  Many small runs with random choices of P0 and omega-bar (any r, any surjection).
-- RC_KIND=toric2|toric3|hyp  RC_SEED=<n>
load (currentFileDirectory | "routec_review_lib.m2");
kind = getenv "RC_KIND"; setRandomSeed value getenv "RC_SEED";

out = line -> (if match("^(RESULT|   FAIL)", line) then (stdio << line << endl << flush));
hyps = {
  ({"x","y","z"}, {4,3,6}, {{1,{3,0,0}},{1,{0,2,1}},{1,{0,0,2}}}, {2,3,5}),          -- E6 (char 2 form; isolated in every char)
  ({"x","y","z"}, {2,2,3}, {{1,{2,1,0}},{1,{1,2,0}},{1,{0,0,2}}}, {2,3,5}),          -- D4 (char 2 form)
  ({"x","y","z"}, {6,4,9}, {{1,{3,0,0}},{1,{1,3,0}},{1,{0,0,2}}}, {2,5}),            -- E7
  ({"x","y","z","w"}, {3,3,3,2}, {{1,{1,1,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}, {2,3,5}),
  ({"x","y","z"}, {10,15,6}, {{1,{3,0,0}},{1,{0,2,0}},{1,{0,0,5}}}, {7}),            -- E8 again, other names
  ({"x","y","z"}, {9,6,2}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,9}}}, {5,2}),            -- x^2+y^3+z^9
  ({"x","y","z"}, {3,4,4}, {{1,{4,0,0}},{1,{0,3,0}},{1,{0,0,3}}}, {5,2})             -- x^4+y^3+z^3 (elliptic cone type)
  };
for trial from 1 to (if kind == "hyp" then 16 else 25) do (
    mode := if trial % 3 == 0 then "max" else "rand";
    (
        if kind == "toric2" then (
            w := {random(1,9), random(1,9)};
            runExample("toric2", (random 2) * 2 + (random 2) * 3, {"x","y"}, w, {}, mode, "rand", 9))
        else if kind == "toric3" then (
            w = {random(1,6), random(1,6), random(1,6)};
            runExample("toric3", 0, {"x","y","z"}, w, {}, mode, "rand", 7))
        else (
            h := hyps#(random(#hyps)); p := (h#3)#(random(#(h#3)));
            runExample("hyp", p, h#0, h#1, h#2, mode, "rand", 9))
    ));
