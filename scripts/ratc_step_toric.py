#!/usr/bin/env python3
"""T062 sanity check (toric case only) of the step lemma of docs/notes-ja/rationality-route-c-2026-12-10.md:
    dim H^j_{g''}(A'')_{(m,0)} = dim H^j_g(A)_m   for all j and all m with omega(m) = 0,
where A = k[x,y,s] is the starting ring of route C for R = k[x,y] with weights (w1,w2), g = (x,y),
A'' = k[X,y,S,T] is the ring after one step, g'' = rad( g^{[r]} * (y_a : omega(a) != 0) ).
Local cohomology of a monomial ideal is computed degree by degree (fine Z^n-degree alpha) from the Cech
complex on the generators: the term of a subset sigma is k if alpha_j >= 0 for every variable j not dividing
the product of the generators in sigma, and 0 otherwise.  Ranks over Q (fractions).
This checks nothing outside these two toric examples.  usage: python3 scripts/ratc_step_toric.py
"""
from fractions import Fraction
from itertools import combinations, product

def rank(mat):
    m = [[Fraction(x) for x in row] for row in mat]
    r = 0
    if not m: return 0
    ncol = len(m[0])
    for c in range(ncol):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None: continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == len(m): break
    return r

def local_cohomology_dims(nvars, gens, alpha):
    """gens: list of sets of variable indices (squarefree monomials). returns [dim H^0, ..., dim H^k]."""
    k = len(gens)
    alive = {}
    for p in range(k + 1):
        for sig in combinations(range(k), p):
            supp = set().union(*[gens[i] for i in sig]) if sig else set()
            if all(alpha[j] >= 0 for j in range(nvars) if j not in supp):
                alive[sig] = True
    by_p = [[s for s in alive if len(s) == p] for p in range(k + 1)]
    ranks = []
    for p in range(k):
        rows, cols = by_p[p + 1], by_p[p]
        if not rows or not cols:
            ranks.append(0); continue
        mat = [[0] * len(cols) for _ in rows]
        for a, tau in enumerate(rows):
            for pos, i in enumerate(tau):
                sig = tau[:pos] + tau[pos + 1:]
                if sig in alive:
                    mat[a][cols.index(sig)] = (-1) ** pos
        ranks.append(rank(mat))
    dims = []
    for p in range(k + 1):
        d = len(by_p[p]) - (ranks[p] if p < k else 0) - (ranks[p - 1] if p > 0 else 0)
        dims.append(d)
    return dims

def total(nvars, gens, degs, target, B):
    """sum over fine degrees alpha in [-B,B]^nvars with coarse degree = target."""
    k = len(gens)
    tot = [0] * (k + 1)
    for alpha in product(range(-B, B + 1), repeat=nvars):
        coarse = tuple(sum(a * d[c] for a, d in zip(alpha, degs)) for c in range(len(target)))
        if coarse != tuple(target): continue
        if all(a >= 0 for a in alpha):
            continue  # all coordinates >= 0: the Cech complex is the full simplex, acyclic
        dims = local_cohomology_dims(nvars, gens, alpha)
        tot = [t + d for t, d in zip(tot, dims)]
    return tot

def run(name, w, r, degs2, B):
    # before: A = k[x,y,s], degrees (w1, w2, -1), g = (x, y)
    degs1 = [(w[0],), (w[1],), (-1,)]
    gens1 = [{0}, {1}]
    # after: A'' = k[X, y, S, T]; g'' = rad((x^r, y^r) * (X, S)) = (X*T, y*X, y*S)   (x^r = X^r T^{omega_x})
    gens2 = [{0, 3}, {1, 0}, {1, 2}]
    print(f"== {name}: weights {w}, r = {r}, box [-{B},{B}]")
    ok = True
    for m in range(-4 * r, 2 * r + 1, r):
        before = total(3, gens1, degs1, (m,), B)
        after = total(4, gens2, degs2, (m, -m // r), B)
        b = before + [0] * (len(after) - len(before))
        same = (b == after)
        ok = ok and same
        print(f"  m = {m:4d}: dim H^j_g(A)_m (j=0..) = {before}   dim H^j_g''(A'')_(m,0) = {after}   {'equal' if same else 'DIFFERENT'}")
    print(f"  RESULT {name}: {'all equal' if ok else 'MISMATCH'}")

# example 1: weights (1,2), r = 2, omega(x) = 1, omega(y) = 0, omega(s) = 1; coordinates (m,(n-m)/2)
run("A2_w12_r2", (1, 2), 2, [(1, 0), (2, -1), (-1, 1), (0, -1)], 9)
# example 2: weights (2,3), r = 3, omega(x) = 2, omega(y) = 0, omega(s) = 2; coordinates (m,(n-m)/3)
run("A2_w23_r3", (2, 3), 3, [(2, 0), (3, -1), (-1, 1), (0, -1)], 9)
