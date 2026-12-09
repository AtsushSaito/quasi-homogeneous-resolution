#!/usr/bin/env python3
"""T019: tabulate F-regularity / F-rationality against d < sum w.

Input : results/rat/T019_ftest.log (scripts/rat_ftest_all.sh), results/rat/T015_rationality.tsv (optional, surfaces)
Output: results/rat/T019_frational.tsv, results/rat/T019_summary.txt
Standard library only.
"""
import os, sys
from collections import Counter, defaultdict

LOG = "results/rat/T019_ftest.log"
T15 = "results/rat/T015_rationality.tsv"
OUT = "results/rat/T019_frational.tsv"
SUM = "results/rat/T019_summary.txt"

def main():
    artin = {}
    if os.path.exists(T15):
        with open(T15) as f:
            hdr = f.readline().rstrip("\n").split("\t")
            ia = hdr.index("rational(Artin)")
            for l in f:
                c = l.rstrip("\n").split("\t"); artin[c[0]] = c[ia]
    rows = []; fails = []
    for l in open(LOG):
        c = l.rstrip("\n").split("\t")
        if c[0] != "FTEST":
            fails.append(l.strip()); continue
        (_, name, fam, p, n, d, sw, a, fed, gE, gV, tReg, tRat, tPure, tau, secs, ver) = c
        rows.append(dict(name=name, family=fam, p=int(p), n=int(n), d=int(d), sumw=int(sw), a=int(a), crit=int(d) < int(sw),
                         fedder=fed, glassE=gE, glassVar=gV, tiFRegular=tReg, tiFRational=tRat, tiFPure=tPure, tau=tau,
                         artin=artin.get(name, "-"), ver=ver))
    cols = ["name", "family", "p", "n", "d", "sumw", "a", "crit", "artin", "fedder", "glassE", "glassVar", "tiFRegular", "tiFRational", "tiFPure", "tau"]
    hdr = ["name", "family", "p", "n", "d", "sum_w", "a", "d<sum_w", "rational(Artin,T015;surfaces only)", "Fpure(Fedder)", "Glassbrenner_e", "Glassbrenner_c",
           "isFRegular", "isFRational", "isFPure", "testIdeal"]
    with open(OUT, "w") as o:
        o.write("\t".join(hdr) + "\n")
        for r in rows:
            o.write("\t".join(str(r[c]).lower() if isinstance(r[c], bool) else str(r[c]) for c in cols) + "\n")
    with open(SUM, "w") as s:
        def P(*x):
            print(*x); print(*x, file=s)
        P("T019 summary (from %s); %s" % (LOG, rows[0]["ver"] if rows else ""))
        P("rows: %d   failed runs: %d" % (len(rows), len(fails)))
        for f in fails: P("  FAIL", f)
        P("not computed (nc) per column:", {c: sum(r[c] == "nc" for r in rows) for c in ["fedder", "tiFRegular", "tiFRational", "tiFPure", "tau"]})
        P("Glassbrenner search ended without a certificate (not a negative answer): %d" % sum(r["glassE"].startswith("none") for r in rows))
        # consistency of the tests
        inc = []
        for r in rows:
            if r["tiFRegular"] != r["tiFRational"] and "nc" not in (r["tiFRegular"], r["tiFRational"]): inc.append((r["name"], "isFRegular != isFRational"))
            if r["fedder"] != r["tiFPure"] and "nc" not in (r["fedder"], r["tiFPure"]): inc.append((r["name"], "Fedder != isFPure"))
            if r["fedder"] == "false" and r["tiFRegular"] == "true": inc.append((r["name"], "not F-pure but isFRegular"))
            if not r["glassE"].startswith("none") and r["tiFRegular"] == "false": inc.append((r["name"], "Glassbrenner certificate but isFRegular false"))
            if r["glassE"].startswith("none") and r["tiFRegular"] == "true": inc.append((r["name"], "isFRegular true but no Glassbrenner certificate up to the bound " + r["glassE"]))
            if (r["tau"] == "ideal 1") != (r["tiFRegular"] == "true") and "nc" not in (r["tau"], r["tiFRegular"]): inc.append((r["name"], "testIdeal vs isFRegular"))
        P("inconsistencies between the tests: %d" % len(inc))
        for i in inc: P("  INCONSISTENT", *i)
        P("")
        P("rows with d < sum_w: %d ; with d >= sum_w: %d" % (sum(r["crit"] for r in rows), sum(not r["crit"] for r in rows)))
        P("d >= sum_w rows that are F-rational (expected none): %d" % sum((not r["crit"]) and r["tiFRational"] == "true" for r in rows))
        P("d >= sum_w rows, isFPure:", dict(Counter(r["tiFPure"] for r in rows if not r["crit"])))
        P("")
        P("d < sum_w rows, by characteristic:  p : total, F-rational (isFRational true), not F-rational, nc")
        for p in sorted(set(r["p"] for r in rows)):
            R = [r for r in rows if r["crit"] and r["p"] == p]
            P("  p=%d : %d, %d, %d, %d" % (p, len(R), sum(r["tiFRational"] == "true" for r in R), sum(r["tiFRational"] == "false" for r in R), sum(r["tiFRational"] == "nc" for r in R)))
        P("d < sum_w rows, by characteristic and number of variables n:  (p, n) : total, F-rational, not F-rational")
        for k in sorted(set((r["p"], r["n"]) for r in rows if r["crit"])):
            R = [r for r in rows if r["crit"] and (r["p"], r["n"]) == k]
            P("  ", k, ":", len(R), sum(r["tiFRational"] == "true" for r in R), sum(r["tiFRational"] == "false" for r in R))
        P("")
        P("d < sum_w and NOT F-rational (the rows where 'rational' and 'F-rational' differ):")
        for r in rows:
            if r["crit"] and r["tiFRational"] == "false":
                P("  DIFF\t%s\tp=%d\tn=%d\td=%d\tsum_w=%d\tArtin=%s\tFpure(Fedder)=%s\ttestIdeal=%s" % (r["name"], r["p"], r["n"], r["d"], r["sumw"], r["artin"], r["fedder"], r["tau"]))
        P("of these, F-pure (Fedder true): %d" % sum(r["crit"] and r["tiFRational"] == "false" and r["fedder"] == "true" for r in rows))
        P("surfaces with d < sum_w: Artin verdicts in T015:", dict(Counter(r["artin"] for r in rows if r["crit"] and r["n"] == 3)))
        P("F-rational rows with a Glassbrenner certificate: %d of %d ; e values: %s" % (
            sum(r["tiFRational"] == "true" and not r["glassE"].startswith("none") for r in rows), sum(r["tiFRational"] == "true" for r in rows),
            dict(sorted(Counter(r["glassE"] for r in rows if r["tiFRational"] == "true").items()))))
    return 0

if __name__ == "__main__":
    sys.exit(main())
