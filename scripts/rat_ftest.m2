-- T019: F-purity / F-regularity / F-rationality tests for one corpus sample R = (ZZ/p)[x..]/(f).
-- usage (from the repository root): M2 --script scripts/rat_ftest.m2 -- <name>
-- Tests (each wrapped in a time limit; "nc" = not computed):
--  (1) Fedder:       R is F-pure at the origin  <=>  f^(p-1) not in m^[p]            (own code)
--  (2) Glassbrenner: R strongly F-regular       <=>  exists e: c*f^(p^e-1) not in m^[p^e], for c with R_c regular.
--                    Here c = a variable x_i not dividing f (R_c is regular because the singular locus is the origin).
--                    Only a positive answer (some e <= EMAX found) is conclusive; "none<=e" is not a negative answer.
--  (3) TestIdeals (package version printed): isFRegular R, isFRational R, isFPure R, testIdeal R, default options.
-- Output: one tab-separated line starting with FTEST.
needsPackage "TestIdeals";
load(currentFileDirectory | "../src/corpus.m2")
name = last commandLine;
smp = corpusByName#name;
p = smp#"p"; n = smp#"n";
kk = ZZ/p;
varNames = take({getSymbol "x", getSymbol "y", getSymbol "z", getSymbol "u", getSymbol "v", getSymbol "s", getSymbol "t"}, n);
S = kk[varNames];
use S;
f = value smp#"f";
w = smp#"w";
d = sum apply(n, i -> (first exponents f)#i * w#i);
t0 = cpuTime();
TL = 240;   -- seconds per test
timed = (F) -> (r := "nc"; try (alarm TL; r = F(); alarm 0) else (alarm 0; r = "nc"); r);
-- (1) Fedder
fed = timed(() -> (Q := S / ideal apply(gens S, v -> v^p); toString((sub(f, Q))^(p-1) != 0)));
-- (2) Glassbrenner, e = 1.. while p^e <= QMAX
QMAX = if n == 3 then 130 else if n == 4 then 50 else 30;
glassE = "none"; glassVar = "-"; eDone = 0;
cands = select(gens S, v -> f % v != 0);
e = 1;
while p^e <= QMAX and glassE === "none" do (
    q := p^e;
    r := timed(() -> (
        Q := S / ideal apply(gens S, v -> v^q);
        g := (sub(f, Q))^(p-1); h := 1_Q;
        for i from 0 to e-1 do h = h * g^(p^i);          -- f^(q-1) = prod_i (f^(p-1))^(p^i)
        hit := select(cands, c -> sub(c, Q) * h != 0);
        if #hit > 0 then toString first hit else "-"));
    if r === "nc" then break;
    eDone = e;
    if r =!= "-" then (glassE = toString e; glassVar = r);
    e = e + 1);
if glassE === "none" then glassE = "none<=" | toString eDone;
-- (3) TestIdeals
R = S / ideal f;
tiReg = timed(() -> toString isFRegular R);
tiRat = timed(() -> toString isFRational R);
tiPure = timed(() -> toString isFPure R);
tau = timed(() -> toString trim testIdeal R);
<< "FTEST\t" << name << "\t" << smp#"family" << "\t" << p << "\t" << n << "\t" << d << "\t" << sum w << "\t" << d - sum w
   << "\t" << fed << "\t" << glassE << "\t" << glassVar << "\t" << tiReg << "\t" << tiRat << "\t" << tiPure << "\t" << tau
   << "\t" << (cpuTime() - t0) << "\tTestIdeals " << TestIdeals.Options.Version << endl;
