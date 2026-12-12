#!/usr/bin/env python3
"""qh_count.py LOG -- reads a log of qh_run.m2, computes the graded dimensions of the left sides and prints the verdict.

dim E_d = sum_e c_e * N(d - e): sum_e c_e T^e is the numerator of the multigraded Hilbert series of the Ext module
(line POINC) and N(v) the number of monomials of Pol of degree v = (M-degree, weight).  The degrees of s and the
tau_k are linearly independent and of weight 0, so a monomial of degree v is fixed by the exponents of x_1..x_q
(finitely many for a given weight); the other exponents are forced and must be integers >= 0.
(Counting method taken from scripts/ratc_review_count.py.)   STATUS: experiment.
Output: human-readable lines and one line "ROW\t..." for the summary table.
"""
import sys, ast, re
from math import gcd
from fractions import Fraction

import numpy as np

def inv_int(T):
    """(den * T^-1 as an integer matrix, den)"""
    n = len(T)
    A = [[Fraction(T[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    inv = [[A[i][n + j] for j in range(n)] for i in range(n)]
    den = 1
    for rw in inv:
        for x in rw: den = den * x.denominator // gcd(den, x.denominator)
    return np.array([[int(x * den) for x in rw] for rw in inv], dtype=np.int64), den

def main(path):
    name = path.split('/')[-1].replace('.log', '')
    ex, pch = name.rsplit('.p', 1)
    meta = degs = None
    poinc = {}; rhstot = {}; rhsfine = {}
    tl_line = ""; kciso = "?"; status = None; tag = ""; rline = ""; ainv = ""; rhs2 = ""; warn = []; timeout = False; finished = False; bstop = ""
    for line in open(path, errors='replace'):
        line = line.rstrip("\n")
        if line.startswith("META "): meta = ast.literal_eval(line[5:])
        elif line.startswith("DEGS "): degs = ast.literal_eval(line[5:])
        elif line.startswith("RHSTOT "): rhstot[line[7]] = ast.literal_eval(line[9:].replace("null", "None"))
        elif line.startswith("RHSFINE "): rhsfine[line[8]] = ast.literal_eval(line[10:])
        elif line.startswith("POINC "):
            f = line.split(" ", 4); poinc[(f[1], int(f[2]), int(f[3]))] = ast.literal_eval(f[4])
        elif line.startswith("STATUS "): status = line[7:]
        elif line.startswith("TAG "): tag = line[4:]
        elif line.startswith("R: "): rline = line
        elif line.startswith("AINV "): ainv = line[5:].split()[0]
        elif line.startswith("RHS2 "): rhs2 = line
        elif line.startswith("KCISO "): kciso = line.split()[1]
        elif line.startswith("WARNING"): warn.append(line)
        elif line.startswith("TIME LIMIT"): timeout = True; tl_line = line
        elif line.startswith("FINISHED"): finished = True
        elif "error" in line.lower() and not line.startswith("START"): warn.append("M2: " + line[:200])
    def row(verdict, D="", steps="", lo="", ro="", lw="", rw="", note=""):
        print("ROW\t" + "\t".join(str(x) for x in [ex, pch, D, steps, ro, lo, rw, lw, verdict, note]))
    if status:
        print("STATUS", status)
        row(status.split()[0], note=status); return
    if meta is None or not poinc:
        v = "TIMEOUT" if timeout else "ERROR"
        Dm = re.search(r"D=(\d+)", rline)
        row(v, D=Dm.group(1) if Dm else "", steps=tag.split("steps r = ")[-1].split("  ")[0] if tag else "",
            ro=rhstot.get("O", ""), rw=rhstot.get("W", ""),
            note=("before the left side was computed; " if v == "TIMEOUT" else "") + "; ".join(warn)[:300]); return
    q, rho, D, W, p = meta
    N = len(degs)
    DM = np.array([d[:rho] for d in degs], dtype=np.int64).T        # rho x N
    wt = [d[rho] for d in degs]
    assert all(w > 0 for w in wt[:q]) and all(w == 0 for w in wt[q:])
    assert N - q == rho
    Tinv, den = inv_int(DM[:, q:].tolist())
    G = Tinv @ DM[:, :q]                                              # rho x q  (scaled by den)
    cache = {}
    def comps(u):
        if u not in cache:
            rows = []
            def rec(i, left, alpha):
                if i == q - 1:
                    if left % wt[i] == 0: rows.append(alpha + [left // wt[i]])
                    return
                for c in range(left // wt[i] + 1): rec(i + 1, left - c * wt[i], alpha + [c])
            if u >= 0: rec(0, u, [])
            cache[u] = (np.array(rows, dtype=np.int64).reshape(-1, q) @ G.T) if rows else np.zeros((0, rho), dtype=np.int64)
        return cache[u]
    pre = {}
    def prep(key):
        """terms of a POINC line grouped by weight: weight -> (coefficients, Tinv * M-degree)"""
        if key not in pre:
            byw = {}
            for c, e in poinc[key]: byw.setdefault(e[rho], []).append((c, e[:rho]))
            pre[key] = {w: (np.array([c for c, _ in L], dtype=np.int64), np.array([e for _, e in L], dtype=np.int64).reshape(-1, rho) @ Tinv.T) for w, L in byw.items()}
        return pre[key]
    def dimw(key, n):
        """dim of the piece of M-degree 0 and weight n"""
        tot = 0
        for w, (cs, es) in prep(key).items():
            arr = comps(n - w)
            if arr.shape[0] == 0: continue
            for lo_ in range(0, es.shape[0], 2000):
                diff = -es[lo_:lo_+2000, None, :] - arr[None, :, :]          # den * exponents of s, tau_k
                ok = np.all(diff >= 0, axis=2) & np.all(diff % den == 0, axis=2)
                tot += int((cs[lo_:lo_+2000] * ok.sum(axis=1)).sum())
        return tot
    win = list(range(-W, W + 1))
    bs = sorted({k[1] for k in poinc})
    res = {}          # (tag, b) -> list over i = 1..D of list over the window
    for t in "OKC":
        for b in bs:
            if all((t, b, j) in poinc for j in range(2, D + 2)):
                res[(t, b)] = [[dimw((t, b, j), n) for n in win] for j in range(2, D + 2)]
    out = {}
    for t, nm in (("O", "O"), ("K", "omega[Kaehler]"), ("C", "omega[canonical module]")):
        have = [b for b in bs if (t, b) in res]
        if not have:
            out[t] = None; continue
        bl = max(have)
        stable = len(have) >= 2 and res[(t, bl)] == res[(t, have[-2])]
        first = min(b for b in have if all(res[(t, c)] == res[(t, bl)] for c in have if c >= b))
        tot = [sum(r) for r in res[(t, bl)]]
        out[t] = (bl, stable, first, tot, res[(t, bl)])
        for i in range(D):
            print(f"LHS {nm:24s} i={i+1} b={bl}: weights {-W}..{W}: {res[(t, bl)][i]}  total {tot[i]}")
        print(f"    {nm}: b computed up to {bl}; constant for b >= {first}; stable(last two b equal)={stable}")
    for i in range(D):
        print(f"RHS O     i={i+1}: {rhsfine['O'][i]}  total {rhstot['O'][i]}")
        print(f"RHS omega i={i+1}: {rhsfine['W'][i]}  total {rhstot['W'][i]}")
    notes = []; verdict = "PASS"
    def cmp(t, key, label):
        nonlocal verdict
        if out[t] is None:
            notes.append(f"{label} not computed"); return None
        bl, stable, first, tot, fine = out[t]
        if tot != rhstot[key]:
            verdict = "FAIL" if stable else ("UNSTABLE" if verdict != "FAIL" else verdict)
            notes.append(f"{label}: totals {tot} vs {rhstot[key]} (b={bl}, stable={stable})")
        elif not stable:
            if verdict == "PASS": verdict = "UNSTABLE"
            notes.append(f"{label}: equal at b={bl} but not stable")
        elif fine != rhsfine[key]:
            notes.append(f"{label}: totals equal, weight-by-weight differs")
            if verdict == "PASS": verdict = "PASS(total)"
        return tot
    lo = cmp("O", "O", "O")
    lc = cmp("C", "W", "omega-C")
    # K (Kaehler top forms) is used only as a cross-check: its Ext limit converges slowly (torsion off D(B))
    lk = None
    if out["K"] is not None:
        bl, stable, first, tot, fine = out["K"]
        lk = tot
        if not stable: notes.append(f"omega-K not stable at b={bl} (ignored)"); lk = str(tot) + "?"
        elif tot != rhstot["W"]:
            verdict = "FAIL"; notes.append(f"omega-K: totals {tot} vs {rhstot['W']} (stable)")
    if out["O"] is None or out["C"] is None:
        verdict = "TIMEOUT" if (timeout or not finished) else "ERROR"
    if kciso != "true":
        notes.append(f"K~=C~ on D(B): {kciso}")
        if verdict.startswith("PASS"): verdict = "PASS(omega unverified)"
    if timeout: notes.append("limit reached during the b-loop or RHS2 (" + tl_line[:40] + ")")
    if rhs2:
        notes.append("RHS2 " + ("ok" if rhs2.endswith("true") and "stable=true" in rhs2 else "NOT confirmed: " + rhs2[-60:]))
    elif not timeout: notes.append("RHS2 not run")
    notes += warn
    steps = tag.split("steps r = ")[-1].split("  ")[0] if tag else ""
    bmaxs = "/".join(str(out[t][0]) if out[t] else "-" for t in "OKC")
    lw = f"{lc if lc is not None else '-'}" + (f" K{lk}" if lk is not None else "")
    print(f"VERDICT {name}: {verdict}; a(R)={ainv}; " + "; ".join(notes))
    row(verdict, D=D, steps=steps, lo=lo if lo is not None else "-", ro=rhstot["O"], lw=lw, rw=rhstot["W"],
        note=f"a={ainv}; b={bmaxs}; W={W}; KC={kciso}; " + "; ".join(notes))

if __name__ == "__main__":
    main(sys.argv[1])
