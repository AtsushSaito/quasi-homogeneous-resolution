-- Run route 1 (qhVerify, i.e. toricResolve + prediction) on the DEGCAND lines of a deg_search log.
-- usage: M2 --script scripts/deg_verify.m2 -- file=results/deg/T020_p2.log skip=40
-- Output: L2RESULT <tab> p <tab> f <tab> w <tab> verdict <tab> notes
load(currentFileDirectory | "../src/qh.m2")
opt = new MutableHashTable from {"file" => "", "skip" => 0};
for a in commandLine do if match("=", a) then (k := (separate("=", a))#0; v := (separate("=", a))#1; opt#k = if k == "file" then v else value v);
L = select(lines get opt#"file", l -> match("^DEGCAND\t", l));
L = drop(L, opt#"skip");
for l in L do (
    t := separate("\t", l);
    p := value t#1;
    kk := ZZ/p; R := kk[x,y,z]; use R;
    f := value t#3; w := value t#4;
    r := try qhVerify(f, w) else null;
    << "L2RESULT\t" << p << "\t" << toString f << "\t" << toString w << "\t"
       << (if r === null then "ERROR" else r#"verdict") << "\t"
       << (if r === null then "" else concatenate between("; ", r#"notes")) << endl);
