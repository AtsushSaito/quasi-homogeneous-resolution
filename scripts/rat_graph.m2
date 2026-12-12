-- T015: recompute the resolution graph of one surface sample and print it in machine-readable form.
-- usage (from the repository root): M2 --script scripts/rat_graph.m2 -- <name>
-- Output lines (tab separated):
--   GRAPH  name p d w a sumw verdict genusPred bPred armsPred(deg,chain) N centreIndex centreSelf centrePa matrix armsObs
-- The human-readable lines of qhVerify ("C_k: ... p_a .. closureSmooth .. self ..") are printed before it and
-- are parsed by scripts/rat_artin.py for the per-curve p_a.
load(currentFileDirectory | "../src/corpus.m2")
load(currentFileDirectory | "../src/qh.m2")
name = last commandLine;
smp = corpusByName#name;
p = smp#"p"; n = smp#"n";
if n != 3 then (<< "GRAPHSKIP\t" << name << "\tnot a surface" << endl; exit 0);
kk = ZZ/p;
R = kk[getSymbol "x", getSymbol "y", getSymbol "z"];
use R;
f = value smp#"f";
w = smp#"w";
alarm 900;
result0 = qhVerify(f, w);
alarm 0;
v = result0#"verdict";
if v == "SKIP" then (<< "GRAPHSKIP\t" << name << "\tA4 fails" << endl; exit 0);
rep = result0#"report"; pr = result0#"predict"; r2 = result0#"L2";
d = rep#"d";
M = r2#"matrix";
<< "GRAPH\t" << name << "\t" << p << "\t" << d << "\t" << toString w << "\t" << d - sum w << "\t" << sum w << "\t" << v
   << "\t" << pr#"genusY" << "\t" << toString pr#"b" << "\t" << toString pr#"arms"
   << "\t" << r2#"N" << "\t" << toString r2#"centre" << "\t" << toString r2#"centreSelf" << "\t" << toString r2#"centrePa"
   << "\t" << toString entries M << "\t" << toString r2#"arms" << endl;
