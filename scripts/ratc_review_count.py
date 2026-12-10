#!/usr/bin/env python3
"""ratc_review_count.py -- reads a log of scripts/ratc_review_run.m2 and computes the graded dimensions.

dim E_d = sum_e c_e * N(d - e), where sum_e c_e T^e is the numerator of the Hilbert series of E (line POINC)
and N(v) = number of monomials of Pol of degree v.  Degrees are (M-degree in Z^rho, weight).
The columns q..N-1 of the M-degree matrix (degrees of s and of the tau_k) are linearly independent
(a Z-basis of M), so a monomial of degree v is given by the exponents of x_1..x_q with the right weight; the other exponents
are then forced, and one checks that they are integers >= 0.
STATUS: experiment.  Usage: python3 scripts/ratc_review_count.py LOG  (appends DIRECT/VERDICT lines to stdout)
"""
import sys, ast
from math import gcd
from fractions import Fraction
import numpy as np

def inv_int(T):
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
    for row in inv:
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
    # den * inverse (integer matrix) and den; den = 1 when the degrees of s, tau_k are a Z-basis of the coordinates
    return np.array([[int(x * den) for x in row] for row in inv], dtype=np.int64), den

def main(path):
    meta = degs = kap = expO = expW = None
    poinc = {}
    ended = False
    for line in open(path):
        if line.startswith("META "): meta = ast.literal_eval(line[5:])
        elif line.startswith("DEGS "): degs = ast.literal_eval(line[5:])
        elif line.startswith("KAPPA "): kap = ast.literal_eval(line[6:])
        elif line.startswith("EXPO "): expO = ast.literal_eval(line[5:])
        elif line.startswith("EXPW "): expW = ast.literal_eval(line[5:])
        elif line.startswith("POINC "):
            f = line.split(" ", 4)
            poinc[(f[1], int(f[2]), int(f[3]))] = ast.literal_eval(f[4])
        elif line.startswith("END"): ended = True
    if meta is None:
        print("NOT COMPUTED: no META line in", path); return
    q, rho, Dim, a, lo, hi, p = meta
    N = len(degs)
    DM = np.array([d[:rho] for d in degs], dtype=np.int64).T        # rho x N
    wt = [d[rho] for d in degs]
    assert all(w > 0 for w in wt[:q]) and all(w == 0 for w in wt[q:])
    Tinv, den = inv_int(DM[:, q:].tolist())
    G = Tinv @ DM[:, :q]                                              # rho x q
    cache = {}
    def comps(u):
        """rows Tinv*D_x*alpha for all alpha in N^q of weight u"""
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
    def nmon(v):
        arr = comps(v[rho])
        if arr.shape[0] == 0: return 0
        c = Tinv @ np.array(v[:rho], dtype=np.int64)
        diff = c - arr                       # den * (exponents of s, tau_k)
        return int((np.all(diff >= 0, axis=1) & np.all(diff % den == 0, axis=1)).sum())
    def dim(terms, d):
        return sum(c * nmon([d[l] - e[l] for l in range(rho + 1)]) for c, e in terms)
    win = list(range(lo, hi + 1))
    degO = [[0] * rho + [n] for n in win]
    hasW = len(kap) > 0
    degW = [kap[:rho] + [a + n] for n in win] if hasW else []
    assert (not hasW) or kap[rho] == a
    termsA = poinc[("A", 0, 0)]
    bs = sorted({k[1] for k in poinc if k[0] == "E"})
    results = {}
    for b in bs:
        if not all(("E", b, j) in poinc for j in range(1, Dim + 1)): continue
        res = []
        for j in range(1, Dim + 1):
            t = poinc[("E", b, j)]
            dO = [dim(t, d) for d in degO]; dW = [dim(t, d) for d in degW]
            if j == 1:
                dO = [x + dim(termsA, d) for x, d in zip(dO, degO)]
                dW = [x + dim(termsA, d) for x, d in zip(dW, degW)]
            res.append((dO, dW))
            print(f"DIRECT b={b} O     i={j-1}: {dO}")
            if hasW: print(f"DIRECT b={b} omega i={j-1}: {dW}")
        results[b] = res
    print(f"EXPECT weights n = {lo}..{hi}")
    for i in range(Dim):
        print(f"EXPECT O     i={i}: {expO[i]}")
        if hasW: print(f"EXPECT omega i={i}: {expW[i]}")
    if not results:
        print("NOT COMPUTED: no complete b in", path); return
    bl = max(results)
    want = [(expO[i], expW[i] if hasW else []) for i in range(Dim)]
    stable = sum(1 for b in results if results[b] == results[bl])
    first_stable = min(b for b in results if all(results[c] == results[bl] for c in results if c >= b))
    agree = results[bl] == want
    tot = [sum(results[bl][i][0]) for i in range(1, Dim)]
    totW = [sum(results[bl][i][1]) for i in range(1, Dim)]
    print(f"VERDICT {path.split('/')[-1]}: b computed {min(results)}..{bl}{'' if ended else ' (run did not finish)'}; values constant for b >= {first_stable}; "
          f"agrees with the prediction at b = {bl}: {agree}; sum over the window of dim H^i(O), i=1..: {tot}; of dim H^i(omega), i=1..: "
          + (str(totW) if hasW else "NOT COMPUTED (final ring not a complete intersection in this presentation)"))
    for i in range(Dim):
        for nm, k in (("O", 0), ("omega", 1)):
            if results[bl][i][k] != want[i][k]:
                print(f"   MISMATCH {nm} i={i}: direct {results[bl][i][k]} expected {want[i][k]}")

if __name__ == "__main__":
    main(sys.argv[1])
