#!/usr/bin/env python3
"""T015: Artin's rationality criterion on the recomputed resolution graphs.

Input : results/rat/T015_graphs.log   (written by scripts/rat_graph_all.sh)
Output: results/rat/T015_rationality.tsv, results/rat/T015_summary.txt

For each sample: intersection matrix M of the exceptional curves (from toricResolve, over a field where all
stratum points are rational), genera g_i, fundamental cycle Z by Laufer's algorithm (start with the sum of all
curves; while some E_i has Z.E_i > 0, add E_i), p_a(Z) = 1 + (Z.Z + K.Z)/2 with K.E_i = 2 g_i - 2 - E_i.E_i.
Artin: the singularity is rational iff p_a(Z) = 0.

Genera used.
  non-central curves: torus-invariant curves V(u,u') are P^1, genus 0.  Torus-visible curves: the p_a printed by
    toricResolve is that of a plane closure and equals the genus only when that closure is smooth.  When it is singular,
    Baker's bound is used (genus <= number of interior lattice points of the Newton polygon; results/rat/T015_newton.log,
    scripts/rat_newton.m2): bound 0 gives genus 0.  If neither settles the genus the row is flagged UNDETERMINED.
  central curve: genusPred = dim R_{d - sum w} of qhPredict (= h^1(O) of Proj R by graded duality).  NOTE: this is the
    n = 0 piece of the criterion being tested, so the test is independent of the criterion only in its combinatorial
    part.  Two partial independent checks are recorded: the observed p_a when the plane closure is smooth, and
    Baker's bound for the central curve.
The "naive" column repeats the computation with the printed plane p_a for every non-central curve (no correction).
Standard library only.
"""
import re, sys, os, ast
from collections import Counter

LOG = "results/rat/T015_graphs.log"
NEW = "results/rat/T015_newton.log"
OUT = "results/rat/T015_rationality.tsv"
SUM = "results/rat/T015_summary.txt"

def m2list(s):
    return ast.literal_eval(s.replace("{", "[").replace("}", "]").replace("true", "True").replace("false", "False"))

def laufer(M, g):
    n = len(M)
    Z = [1] * n
    steps = 0; maxdot = 0
    while True:
        for i in range(n):
            dot = sum(Z[j] * M[i][j] for j in range(n))
            if dot > 0:
                maxdot = max(maxdot, dot)
                Z[i] += 1; steps += 1
                break
        else:
            break
        if steps > 10**6:
            raise RuntimeError("Laufer does not terminate (matrix not negative definite?)")
    ZZ_ = sum(Z[i] * Z[j] * M[i][j] for i in range(n) for j in range(n))
    KZ = sum(Z[i] * (2 * g[i] - 2 - M[i][i]) for i in range(n))
    assert (ZZ_ + KZ) % 2 == 0
    return Z, 1 + (ZZ_ + KZ) // 2, ZZ_, steps

def connected(M):
    n = len(M); seen = {0}; todo = [0]
    while todo:
        a = todo.pop()
        for b in range(n):
            if b not in seen and M[a][b] != 0:
                seen.add(b); todo.append(b)
    return len(seen) == n

def main():
    blocks = {}; order = []; cur = None
    for line in open(LOG):
        line = line.rstrip("\n")
        if line.startswith("#### "):
            cur = line[5:]; blocks[cur] = []; order.append(cur)
        elif cur is not None:
            blocks[cur].append(line)
    newton = {}
    if os.path.exists(NEW):
        for line in open(NEW):
            c = line.rstrip("\n").split("\t")
            if c[0] == "NEWTON":
                newton.setdefault(c[1], []).append(dict(ray=c[2].replace(" ", ""), central=(c[3] == "true"), pa=int(c[4]), smooth=(c[5] == "true"), interior=int(c[6])))
    rows = []; problems = []
    for name in order:
        L = blocks[name]
        G = [l for l in L if l.startswith("GRAPH\t")]
        if len(G) != 1:
            problems.append((name, "no GRAPH line")); continue
        (_, nm, p, d, w, a, sumw, verdict, gPred, bPred, armsPred, N, cIdx, cSelf, cPa, mat, armsObs) = G[0].split("\t")
        p, d, a, sumw, gPred, N, cIdx = int(p), int(d), int(a), int(sumw), int(gPred), int(N), int(cIdx)
        M = m2list(mat)
        curves = []
        for l in L:
            m = re.match(r"\s+C_(\d+): (.*?)\s+mult .*p_a (\d+)\s+closureSmooth (true|false)\s+self (-?\d+)", l)
            if m:
                curves.append((int(m.group(1)), m.group(2), int(m.group(3)), m.group(4) == "true", int(m.group(5))))
        if len(curves) != N or len(M) != N:
            problems.append((name, "curve list does not match the matrix")); continue
        ci = [k for k, c in enumerate(curves) if c[0] == cIdx]
        if len(ci) != 1 or "(central Y)" not in curves[ci[0]][1]:
            problems.append((name, "central curve not identified")); continue
        ci = ci[0]
        g = []; gnaive = []; flags = []; nbaker = 0
        nw = newton.get(name, [])
        for k, c in enumerate(curves):
            assert c[4] == M[k][k]
            if k == ci:
                g.append(gPred); gnaive.append(gPred)
            else:
                gnaive.append(c[2])
                if c[2] == 0 or c[3]:
                    g.append(c[2])
                    if c[2] != 0: flags.append("non-central curve of genus %d (smooth plane closure)" % c[2])
                else:
                    mray = re.match(r"in D_(\{.*?\})", c[1])
                    cand = [x for x in nw if mray and x["ray"] == mray.group(1).replace(" ", "") and x["pa"] == c[2] and not x["central"]]
                    if cand and max(x["interior"] for x in cand) == 0:
                        g.append(0); nbaker += 1
                    else:
                        g.append(c[2]); flags.append("UNDETERMINED genus of a non-central curve (plane p_a=%d, closure singular, Baker bound %s)" % (c[2], max(x["interior"] for x in cand) if cand else "missing"))
        cb = [x["interior"] for x in nw if x["central"]]
        bakerC = cb[0] if len(cb) == 1 else None
        if not connected(M): flags.append("graph not connected")
        if any(M[i][j] not in (0, 1) for i in range(N) for j in range(N) if i != j): flags.append("an off-diagonal entry is not 0/1")
        Z, pa, Z2, steps = laufer(M, g)
        paNaive = laufer(M, gnaive)[1]
        g0 = list(g); g0[ci] = 0
        paG0 = laufer(M, g0)[1]
        artin = (pa == 0)
        crit = (d < sumw)
        cPaObs = int(cPa); cSmooth = curves[ci][3]
        indep = ("same" if cPaObs == gPred else "DIFFER") if cSmooth else "closure singular"
        arms = sorted(tuple(x[1]) for x in m2list(armsObs))
        rows.append(dict(name=name, p=p, d=d, w=w.replace(" ", ""), sumw=sumw, a=a, crit=crit, verdict=verdict, N=N, centreSelf=M[ci][ci],
                         g=gPred, cPaObs=cPaObs, cSmooth=cSmooth, indep=indep, arms=";".join(",".join(map(str, c)) for c in arms),
                         Zc=Z[ci], Zmax=max(Z), Z2=Z2, pa=pa, artin=artin, agree=(artin == crit), flags="; ".join(flags),
                         nbaker=nbaker, paG0=paG0, paNaive=paNaive, naiveAgree=((paNaive == 0) == crit),
                         bakerC=("-" if bakerC is None else bakerC), bakerRel=("-" if bakerC is None else ("equal" if bakerC == gPred else ("bound>genusPred" if bakerC > gPred else "CONTRADICTION bound<genusPred")))))
    with open(OUT, "w") as o:
        cols = ["name", "p", "d", "w", "sumw", "a", "crit", "N", "centreSelf", "g", "cPaObs", "cSmooth", "indep", "arms", "Zc", "Zmax", "Z2", "pa", "artin", "agree", "bakerC", "bakerRel", "nbaker", "paNaive", "naiveAgree", "flags"]
        hdr = ["name", "p", "d", "w", "sum_w", "a=d-sum_w", "d<sum_w", "nCurves", "centreSelf", "genusCentre(used=genusPred)", "centrePaObs(plane closure)",
               "closureSmooth", "genusPred_vs_obs", "arms(-self;...)", "Z_centre", "Z_max", "Z.Z", "p_a(Z)", "rational(Artin)", "agree",
               "BakerBound(centre)", "Baker_vs_genusPred", "nNonCentralGenusByBaker", "p_a(Z)_naive", "agree_naive", "flags"]
        o.write("\t".join(hdr) + "\n")
        for r in rows:
            o.write("\t".join(str(r[c]).lower() if isinstance(r[c], bool) else str(r[c]) for c in cols) + "\n")
    with open(SUM, "w") as s:
        def P(*x):
            print(*x); print(*x, file=s)
        P("T015 summary (from %s)" % LOG)
        P("samples in log: %d   parsed: %d   problems: %d" % (len(order), len(rows), len(problems)))
        for pr in problems: P("  PROBLEM", *pr)
        P("verdict (recomputed):", dict(Counter(r["verdict"] for r in rows)))
        P("agree (d<sum_w  ==  p_a(Z)=0): %d    disagree: %d" % (sum(r["agree"] for r in rows), sum(not r["agree"] for r in rows)))
        for r in rows:
            if not r["agree"]: P("  DISAGREE", r)
        P("cross table  (d<sum_w, rational by Artin): count")
        for k, v in sorted(Counter((r["crit"], r["artin"]) for r in rows).items()): P("  ", k, v)
        P("by characteristic (p, d<sum_w, Artin rational): count")
        for k, v in sorted(Counter((r["p"], r["crit"], r["artin"]) for r in rows).items()): P("  ", k, v)
        P("central genus used (genusPred): ", dict(sorted(Counter(r["g"] for r in rows).items())))
        P("rows with d>=sum_w and genusPred = 0 (non-rationality seen by the graph alone): %d" % sum((not r["crit"]) and r["g"] == 0 for r in rows))
        P("rows with d>=sum_w and genusPred > 0: %d" % sum((not r["crit"]) and r["g"] > 0 for r in rows))
        P("rows with d<sum_w and genusPred = 0: %d ; with genusPred > 0: %d" % (sum(r["crit"] and r["g"] == 0 for r in rows), sum(r["crit"] and r["g"] > 0 for r in rows)))
        P("p_a(Z) values:", dict(sorted(Counter(r["pa"] for r in rows).items())))
        P("genusPred vs observed p_a of the plane closure of the central curve:", dict(Counter(r["indep"] for r in rows)))
        for r in rows:
            if r["indep"] == "DIFFER": P("  GENUS DIFFER", r["name"], r["g"], r["cPaObs"])
        P("rows with flags: %d" % sum(bool(r["flags"]) for r in rows))
        for r in rows:
            if r["flags"]: P("  FLAG", r["name"], r["flags"])
        # re-run with the observed genus where the closure is smooth: does the Artin verdict change?
        P("Baker bound for the central curve vs genusPred:", dict(Counter(r["bakerRel"] for r in rows)))
        for r in rows:
            if r["bakerRel"].startswith("CONTRA"): P("  BAKER CONTRADICTION", r["name"], r["g"], r["bakerC"])
        P("central genus independently pinned (smooth plane closure with p_a = genusPred, or Baker bound 0 = genusPred): %d of %d" % (
            sum(r["indep"] == "same" or (r["bakerC"] == 0 and r["g"] == 0) for r in rows), len(rows)))
        unp = [r for r in rows if not (r["indep"] == "same" or (r["bakerC"] == 0 and r["g"] == 0))]
        P("  the other %d rows (central genus rests on genusPred; Baker gives only genus <= genusPred): d<sum_w in %d of them; names: %s" % (
            len(unp), sum(r["crit"] for r in unp), " ".join(r["name"] for r in unp)))
        P("  for these, p_a(Z) recomputed with central genus 0 (the smallest possible value) is still > 0 in %d of %d" % (sum(r["paG0"] > 0 for r in unp), len(unp)))
        P("all rows: p_a(Z) with central genus forced to 0 is > 0 in %d of the %d rows with d >= sum_w" % (sum(r["paG0"] > 0 for r in rows if not r["crit"]), sum(not r["crit"] for r in rows)))
        P("rational rows (Artin): Z.Z values:", dict(Counter(r["Z2"] for r in rows if r["artin"])))
        P("rows where some non-central genus was set to 0 by Baker's bound: %d" % sum(r["nbaker"] > 0 for r in rows))
        P("rows with UNDETERMINED non-central genus: %d" % sum("UNDETERMINED" in r["flags"] for r in rows))
        P("naive variant (printed plane p_a for every non-central curve): agree %d, disagree %d" % (sum(r["naiveAgree"] for r in rows), sum(not r["naiveAgree"] for r in rows)))
        for r in rows:
            if not r["naiveAgree"]: P("  NAIVE DISAGREE\t%s\tp=%d\td=%d\tsum_w=%d\tp_a(Z)_naive=%d\tp_a(Z)=%d" % (r["name"], r["p"], r["d"], r["sumw"], r["paNaive"], r["pa"]))
    return 0

if __name__ == "__main__":
    sys.exit(main())
