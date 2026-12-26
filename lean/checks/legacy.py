# Independent verifier excerpt (region, orbit and KKT rules).
import itertools
import json
import os
import sys
from math import prod
from functools import lru_cache
from math import comb

def C(n, r):
    if r < 0 or n < 0 or r > n:
        return 0
    return comb(n, r)


@lru_cache(maxsize=None)
def beta(m, t, i, j, k):
    """Schrijver's beta^{m,t}_{i,j,k} = sum_u (-1)^{u-t} C(u,t) C(m-2k,m-k-u) C(m-k-u,i-u) C(m-k-u,j-u)."""
    tot = 0
    for u in range(0, m + 1):
        term = C(u, t) * C(m - 2 * k, m - k - u) * C(m - k - u, i - u) * C(m - k - u, j - u)
        if term:
            tot += term if (u - t) % 2 == 0 else -term
    return tot


def triple_class(u, v, z):
    def lab(a, b, c):
        return (len(a - b - c), len((b & c) - a))
    return tuple(sorted((lab(u, v, z), lab(v, u, z), lab(z, u, v))))


@lru_cache(maxsize=None)
def class_ijts(n, w, i, j, t, s):
    """explicit words: u0 = {0..w-1}; v removes A1 (size i) from u0 and adds A2 (size i) outside;
    z removes B1 (size j), adds B2 (size j); |A1 n B1| = t, |A2 n B2| = s."""
    X1 = list(range(w)); X2 = list(range(w, n))
    if min(i - t, j - t, t, w - i - j + t, i - s, j - s, s, n - w - i - j + s) < 0:
        return None
    A1 = set(X1[:i]); B1 = set(X1[:t]) | set(X1[i:i + j - t])
    A2 = set(X2[:i]); B2 = set(X2[:s]) | set(X2[i:i + j - s])
    u0 = frozenset(X1)
    v = frozenset((u0 - A1) | A2)
    z = frozenset((u0 - B1) | B2)
    assert len(v) == w and len(z) == w and len(A1 & B1) == t and len(A2 & B2) == s
    return triple_class(u0, v, z)


@lru_cache(maxsize=None)
def class_pattern(n, w, i, p):
    """explicit u, v with |u - v| = i and z with pattern p = sizes of z in (u n v, u-v, v-u, out)."""
    K = (w - i, i, i, n - w - i)
    cells = []
    o = 0
    for k in range(4):
        cells.append(list(range(o, o + K[k]))); o += K[k]
    u = frozenset(cells[0] + cells[1]); v = frozenset(cells[0] + cells[2])
    z = frozenset(x for k in range(4) for x in cells[k][:p[k]])
    assert len(u) == w and len(v) == w and len(z) == w
    return triple_class(u, v, z)


def pair_cls(l):
    return ((0, 0), (0, 0), (l, l))


def half_dists(c):
    a, b, e = c
    return sorted((a[0] + b[1], a[0] + e[1], b[0] + e[1]))


class Vars:
    def __init__(self, n, w, d):
        self.n, self.w, self.d, self.dl = n, w, d, d // 2
        self.idx = {}
        for i in range(w + 1):
            for j in range(w + 1):
                for t in range(0, min(i, j) + 1):
                    for s in range(0, min(i, j) + 1):
                        c = class_ijts(n, w, i, j, t, s)
                        if c is None:
                            continue
                        if all(h == 0 or h >= self.dl for h in half_dists(c)) and c not in self.idx:
                            self.idx[c] = len(self.idx)
        self.zero = self.idx[pair_cls(0)]

    def get(self, c):
        return self.idx.get(c)

    def pair(self, l):
        return self.idx.get(pair_cls(l))


def leading_minors_positive(Y):
    n = len(Y)
    A = [row[:] for row in Y]
    prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for a in range(k + 1, n):
            for b in range(k + 1, n):
                num = A[a][b] * A[k][k] - A[a][k] * A[k][b]
                q, r = divmod(num, prev)
                if r != 0:
                    return False
                A[a][b] = q
        prev = A[k][k]
    return True


@lru_cache(maxsize=None)
def region_bound(cl, D):
    """own upper bound for words with |z n cell| = a per cell (cl = sorted ((size, a), ...)),
    pairwise distance >= D: size, diameter, Johnson deletion of a point / co-point, integral Plotkin."""
    cl = tuple(sorted((m, a) for (m, a) in cl if 0 < a < m))
    if not cl:
        return 1
    size = 1
    for (m, a) in cl:
        size *= C(m, a)
    if sum(2 * min(a, m - a) for (m, a) in cl) < D:
        return 1
    best = size
    for k in range(len(cl)):
        m, a = cl[k]
        rest = cl[:k] + cl[k + 1:]
        best = min(best, (m * region_bound(tuple(sorted(rest + ((m - 1, a - 1),))), D)) // a)
        best = min(best, (m * region_bound(tuple(sorted(rest + ((m - 1, a),))), D)) // (m - a))
    M = 2
    den = prod(m for m,a in cl)
    if sum(2*a*(m-a)*(den//m) for m,a in cl) >= D*den:
        stop = sum(m for m,a in cl)//D + 1
    else: stop=best
    while M <= min(best,stop):
        tot = 0
        for (m, a) in cl:
            q, r = divmod(M * a, m)
            tot += 2 * ((m - r) * q * (M - q) + r * (q + 1) * (M - q - 1))
        if tot < D * M * (M - 1):
            best = M - 1
            break
        M += 1
    return best


def patterns(n, w, i):
    K = (w - i, i, i, n - w - i)
    for p in itertools.product(*[range(K[k] + 1) for k in range(3)]):
        e = w - sum(p)
        if 0 <= e <= K[3]:
            yield p + (e,)


def shell_maxdist(n, w, k, l):
    """max distance between y+c in V_k and z+c in V_l, by enumerating the overlaps."""
    best = -1
    for o1 in range(max(0, k + l - w), min(k, l) + 1):
        for o2 in range(max(0, k + l - (n - w)), min(k, l) + 1):
            best = max(best, (k + l - 2 * o1) + (k + l - 2 * o2))
    return best


@lru_cache(maxsize=None)
def shell_data(n, w, d):
    H = [k for k in range(d // 2, w + 1) if k <= n - w]
    Q = {k: region_bound(tuple(sorted(((w, k), (n - w, k)))), d) for k in H}
    Qc = {}
    for k in H:
        for l in H:
            if k == l or shell_maxdist(n, w, k, l) < d:
                continue
            tot = 0
            for o1 in range(max(0, k + l - w), min(k, l) + 1):
                for o2 in range(max(0, k + l - (n - w)), min(k, l) + 1):
                    if (k + l - 2 * o1) + (k + l - 2 * o2) >= d:
                        tot += region_bound(tuple(sorted(((l, o1), (w - l, k - o1), (l, o2), (n - w - l, k - o2)))), d)
            Qc[(k, l)] = min(Q[k], tot)
    sup = []
    for r in range(1, len(H) + 1):
        for S in itertools.combinations(H, r):
            if all(shell_maxdist(n, w, a, b) >= d for a, b in itertools.combinations(S, 2)):
                sup.append(S)
    return tuple(H), Q, Qc, tuple(sup)


def shell_row_ok(n, w, d, p, q):
    H, Q, Qc, sup = shell_data(n, w, d)
    if q <= 0 or any(pk < 0 or k not in H for k, pk in p.items()):
        return False
    for S in sup:
        tot = 0
        for k in S:
            if k in p:
                cap = Q[k]
                for l in S:
                    if l != k:
                        cap = min(cap, Qc[(k, l)])
                tot += p[k] * cap
        if tot > q:
            return False
    return True


def p_odd(n, k, x):
    return sum(C(x, j) * C(n - x, k - j) for j in range(0, k + 1) if j % 2 == 1)


def p_even(n, k, x):
    return sum(C(x, j) * C(n - x, k - j) for j in range(0, k + 1) if j % 2 == 0)


def two_row_rhs(n, w, k, M):
    N = C(n, k)
    tot = M * p_odd(n, k, w)
    q, r = tot // N, tot % N
    return 2 * ((N - r) * q * (M - q) + r * (q + 1) * (M - q - 1))


def row_coeffs(V, e, fixed=None):
    n, w, d = V.n, V.w, V.d
    typ = e["type"]
    if typ == "kkt_shell":
        p = {}
        for k, pk in e["p"]:
            p[int(k)] = p.get(int(k), 0) + int(pk)
        q = int(e["q"])
        if not shell_row_ok(n, w, d, p, q):
            raise ValueError("kkt_shell row not valid for own shell caps")
        co = {V.zero: q}
        for k, pk in p.items():
            v = V.pair(k)
            if v is None:
                raise ValueError("kkt_shell: no pair variable")
            co[v] = co.get(v, 0) - pk * C(w, k) * C(n - w, k)
        return co
    if typ in ("kkt_2row", "size_cap"):
        M = int(e["M"])
        if fixed is None or M != fixed:
            raise ValueError("fixed-size row without matching fixed_size")
        shells_ = [k for k in range(1, w + 1) if V.pair(k) is not None]
        if typ == "size_cap":
            co = {V.zero: M - 1}
            for k in shells_:
                co[V.pair(k)] = -C(w, k) * C(n - w, k)
            return co
        k = int(e["k"])
        if not (1 <= k <= n):
            raise ValueError("bad k")
        R = two_row_rhs(n, w, k, M)
        if e["form"] == "minus":
            co = {V.zero: R}
            for i in shells_:
                c = M * p_odd(n, k, 2 * i) * C(w, i) * C(n - w, i)
                if c:
                    co[V.pair(i)] = -c
            return co
        if e["form"] == "plus":
            co = {V.zero: R - C(n, k) * M * (M - 1)}
            for i in shells_:
                c = M * p_even(n, k, 2 * i) * C(w, i) * C(n - w, i)
                if c:
                    co[V.pair(i)] = c
            return co
        raise ValueError("bad form")
    if typ == "parent":
        c = tuple(tuple(x) for x in e["child"]); pc = tuple(tuple(x) for x in e["parent"])
        if pc[0] != (0, 0) or pc[1] != (0, 0) or pc[2][0] != pc[2][1] or pc[2][0] not in half_dists(c):
            raise ValueError("parent row: not a pair of the class")
        if V.get(c) is None or V.get(pc) is None or V.get(c) == V.get(pc):
            raise ValueError("parent row: unknown class")
        return {V.get(pc): 1, V.get(c): -1}
    i = int(e["i"])
    xi = V.pair(i)
    if xi is None or i == 0 and typ == "local":
        raise ValueError("bad pair distance")
    K = (w - i, i, i, n - w - i)
    if typ == "local":
        p = tuple(int(x) for x in e["pattern"])
        if len(p) != 4 or sum(p) != w or any(not (0 <= p[k] <= K[k]) for k in range(4)):
            raise ValueError("bad pattern")
        B = int(e["B"])
        if B < region_bound(tuple(sorted(zip(K, p))), d):
            raise ValueError("local row: B below own region bound")
        c = class_pattern(n, w, i, p)
        v = V.get(c)
        Np = 1
        for k in range(4):
            Np *= C(K[k], p[k])
        co = {xi: B}
        if v is not None:
            co[v] = co.get(v, 0) - Np
        return co
    if typ == "interval":
        sg = tuple(int(x) for x in e["sigma"]); ta = tuple(int(x) for x in e["tau"])
        if any(not (0 <= sg[k] <= ta[k] <= K[k]) for k in range(4)):
            raise ValueError("bad interval")
        s, t = sum(sg), sum(ta)
        if not (s <= w <= t):
            raise ValueError("bad interval sizes")
        B = int(e["B"])
        if B < region_bound(((t - s, w - s),), d):
            raise ValueError("interval row: B below own bound")
        F = B
        for k in range(4):
            F *= C(K[k], ta[k]) * C(ta[k], sg[k])
        co = {xi: F}
        for p in patterns(n, w, i):
            f = 1
            for k in range(4):
                f *= C(p[k], sg[k]) * C(K[k] - p[k], ta[k] - p[k])
            if f == 0:
                continue
            v = V.get(class_pattern(n, w, i, p))
            if v is None:
                continue        # such triples cannot occur in a code (a distance in (0, d))
            Np = 1
            for k in range(4):
                Np *= C(K[k], p[k])
            co[v] = co.get(v, 0) - f * Np
        return co
    raise ValueError("unknown row type")


