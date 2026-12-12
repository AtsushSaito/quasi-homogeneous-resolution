-- qh_cone.m2 -- SECOND METHOD for standard graded rings (all weights 1), independent of route C and of the Cox-type ring.
-- For a cone the route C construction makes no step and X' = blow-up of the vertex = total space of O_Y(-1), Y = Proj R.  Then
--   H^i(X', O)     = (+)_{n >= 0} H^i(Y, O_Y(n)),        H^i(X', omega) = (+)_{n >= 1} H^i(Y, omega_Y(n)),
-- with omega_Y = top exterior power of the cotangent sheaf of Y (M2: cotangentSheaf), computed by sheaf cohomology on Y.
-- usage: QH_EX=<name> QH_P=<p> [QH_NMAX=8] M2 --script scripts/qh_tests/qh_cone.m2
load (currentFileDirectory | "qh_lib.m2");
load (currentFileDirectory | "qh_examples.m2");
ex = getenv "QH_EX"; p = value getenv "QH_P"; nmax = if getenv "QH_NMAX" == "" then 8 else value getenv "QH_NMAX";
(vnames, wts, gstr) = (exs#ex) p;
if any(wts, w -> w != 1) then (out "CONE not standard graded: skipped"; exit 0);
PR = (kkOf p)[apply(vnames, getSymbol)];
use PR; IR = ideal apply(gstr, g -> value g);
Y = Proj(PR/IR); dY = dim Y;
omY = cotangentSheaf(dY, Y);
out("CONE " | ex | " p=" | toString p | " dim Y = " | toString dY | "; omega_Y = cotangentSheaf(" | toString dY | ", Y), rank " | toString rank omY);
cO = apply(toList(1..dY), i -> apply(toList(0..nmax), n -> rank HH^i(OO_Y(n))));
cW = apply(toList(1..dY), i -> apply(toList(1..nmax), n -> rank HH^i(omY(n))));
for i from 1 to dY do out("CONE O     i=" | toString i | " n=0.." | toString nmax | ": " | toString(cO#(i-1)) | " total " | toString sum(cO#(i-1)));
for i from 1 to dY do out("CONE omega i=" | toString i | " n=1.." | toString nmax | ": " | toString(cW#(i-1)) | " total " | toString sum(cW#(i-1)));
out("CONETOT " | ex | " " | toString p | " O " | lst apply(cO, sum) | " W " | lst apply(cW, sum));
