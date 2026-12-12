#!/usr/bin/env python3
"""qh_summary.py -- collects the ROW lines of results/qh_tests/*.log (and CONETOT lines of *.cone) into summary.tsv / summary.md"""
import glob, os, re
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "results", "qh_tests")
order = [l.split()[:2] for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "qh_list.txt")) if l.strip() and not l.startswith("#")]
cone = {}
for f in glob.glob(os.path.join(d, "*.cone")):
    for l in open(f, errors="replace"):
        if l.startswith("CONETOT "):
            _, ex, p, _, o, _, w = l.split()
            cone[(ex, p)] = (o, w)
rows = {}
for f in glob.glob(os.path.join(d, "*.log")):
    r = [l.rstrip("\n").split("\t")[1:] for l in open(f, errors="replace") if l.startswith("ROW\t")]
    if r: rows[(r[-1][0], r[-1][1])] = r[-1]
keys = [tuple(k) for k in order if tuple(k) in rows] + sorted(k for k in rows if list(k) not in order)
hdr = ["example", "char", "D", "route C steps (r)", "RHS O: sum_{n>=0} dim H^{i+1}_m(R)_n, i=1..D", "LHS dim H^i(X',O), i=1..D",
       "RHS omega: sum_{n<0} dim H^{D-i}_m(R)_n, i=1..D", "LHS dim H^i(X',omega), i=1..D", "verdict", "notes", "cone 2nd method (O | omega), i=1..D-1"]
with open(os.path.join(d, "summary.tsv"), "w") as t, open(os.path.join(d, "summary.md"), "w") as m:
    t.write("\t".join(hdr) + "\n"); m.write("| " + " | ".join(hdr) + " |\n|" + "---|" * len(hdr) + "\n")
    cnt = {}
    for k in keys:
        r = rows[k] + [""] * (10 - len(rows[k]))
        c = cone.get(k); cs = f"{c[0]} | {c[1]}" if c else ""
        if c and r[8].startswith("PASS"):
            lo = r[5].replace(" ", ""); lw = r[7].split(" K")[0].replace(" ", "")
            okc = lo.startswith(c[0][:-1]) and lw.startswith(c[1][:-1])
            cs += " agrees" if okc else " DIFFERS"
        t.write("\t".join(r + [cs]) + "\n"); m.write("| " + " | ".join((r + [cs])).replace("|", "\\|") .replace(" \\| ", " | ") + " |\n")
        cnt[r[8].split()[0]] = cnt.get(r[8].split()[0], 0) + 1
    print("verdict counts:", cnt, " total", len(keys))
