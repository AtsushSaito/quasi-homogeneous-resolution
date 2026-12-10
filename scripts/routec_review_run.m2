-- routec_review_run.m2 -- T048.  Usage:
--   RC_EX=<name> RC_P=<char> RC_MODE=prime|max|rand RC_PICK=first|last|rand RC_SEED=<n> M2 --script scripts/routec_review_run.m2
load (currentFileDirectory | "routec_review_lib.m2");
exs = new HashTable from {
    -- name => (vars, weights, terms {coef, exponents})
    "x2y3z7"   => ({"x","y","z"}, {21,14,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,7}}}),
    "E8"       => ({"x","y","z"}, {15,10,6}, {{1,{2,0,0}},{1,{0,3,0}},{1,{0,0,5}}}),
    "E6"       => ({"x","y","z"}, {4,3,6},   {{1,{3,0,0}},{1,{0,4,0}},{1,{0,0,2}}}),      -- x^3+y^4+z^2 (char != 2)
    "E6c2"     => ({"x","y","z"}, {4,3,6},   {{1,{3,0,0}},{1,{0,2,1}},{1,{0,0,2}}}),      -- x^3+y^2z+z^2 (char 2 form)
    "E7c2"     => ({"x","y","z"}, {6,4,9},   {{1,{3,0,0}},{1,{1,3,0}},{1,{0,0,2}}}),      -- x^3+xy^3+z^2
    "D4c2"     => ({"x","y","z"}, {2,2,3},   {{1,{2,1,0}},{1,{1,2,0}},{1,{0,0,2}}}),      -- x^2y+xy^2+z^2
    "D5"       => ({"x","y","z"}, {4,3,2},   {{1,{2,0,0}},{1,{0,2,1}},{1,{0,0,4}}}),      -- x^2+y^2z+z^4
    "3fold"    => ({"x","y","z","w"}, {3,3,3,2}, {{1,{2,0,0,0}},{1,{0,2,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}),
    "3foldc2"  => ({"x","y","z","w"}, {3,3,3,2}, {{1,{1,1,0,0}},{1,{0,0,2,0}},{1,{0,0,0,3}}}),  -- xy+z^2+w^3
    "w469"     => ({"x","y","z"}, {4,6,9},   {{1,{9,0,0}},{1,{0,6,0}},{1,{0,0,4}}}),      -- x^9+y^6+z^4
    "A2w6_10_15" => ({"x","y","z"}, {6,10,15}, {}),
    "A2w4_6_9"   => ({"x","y","z"}, {4,6,9}, {}),
    "A2w2_3_6"   => ({"x","y","z"}, {2,3,6}, {}),
    "A1w2_3"     => ({"x","y"}, {2,3}, {}),
    "A1w1_2"     => ({"x","y"}, {1,2}, {}),
    "A1w4_6"     => ({"x","y"}, {4,6}, {}),
    "cusp23"   => ({"x","y"}, {3,2}, {{1,{2,0}},{-1,{0,3}}})                             -- non-normal R = k[t^2,t^3]
    };
ex = getenv "RC_EX"; p = value getenv "RC_P";
mode = if getenv "RC_MODE" == "" then "prime" else getenv "RC_MODE";
pick = if getenv "RC_PICK" == "" then "first" else getenv "RC_PICK";
if getenv "RC_SEED" != "" then setRandomSeed value getenv "RC_SEED";
maxSteps = if getenv "RC_MAX" == "" then 40 else value getenv "RC_MAX";
e = exs#ex;
t0 = cpuTime();
runExample(ex, p, e#0, e#1, e#2, mode, pick, maxSteps);
out("cpu " | toString(cpuTime() - t0));
