"""Generate Lean 4.37.1 modules for an integer SDP/SoS certificate of A(n,d,w) < T.

Inputs (read only): the deep certificate JSON (block tags, rows, linear rows with multipliers),
the primitive JSON (integer Gram vectors), and a list of kept parts (pruned subset).
Everything is exact integer / Fraction arithmetic (FloatOps=0).

The generator
  1. builds the Lean certificate data (Gram blocks, combined tables, rows with cap chains),
  2. evaluates the Lean total function Etot per triple type exactly in Python,
  3. cross-checks every orbit sum against the independent residual replay (K * B_u / lambda_u),
  4. chooses the finish data (FE list) and checks the shell rows,
  5. writes the Lean data, check and orbit modules.

Extended extension (stage 2): in deep-only mode every reference row kind is emitted.  Histogram rows (`hist`),
clipped projection rows (`clip`), parent rows (`parent`) and interval rows of any shape (`interval`
outside the merge-convertible shapes) go to the extended certificate `Cert2` (WeightBound.Extended).  The orbit
values are cross-checked against the reference integer verifier semantics (lean/checks/arithmetic.py), row by row
for exactly the kept parts.  With no extended rows the output is the base output, byte for byte.

usage: python3 generate.py --deep D.json [--prim P.json --keep replay.json] --out DIR --ns NAME [--chunk N]
       (without --prim/--keep: deep-only mode, exact block matrices Y and every supported row)
       [--force-fail]
"""
import json, sys, os, time, argparse
from math import comb, factorial, lcm
from fractions import Fraction
from functools import lru_cache
from collections import Counter, defaultdict


def secs(t0):
    ms = (time.monotonic_ns() - t0) // 1000000
    return '%d.%03d' % divmod(ms, 1000)

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capchain

def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0

def ms(a, b):  # Nat subtraction
    return a - b if a > b else 0

def F(m, k):
    return (1 << k) * factorial(m) // factorial(m - 2 * k)

@lru_cache(None)
def Hz(k, a, b, c, z):
    if k == 0:
        return 1
    return 2 * (a * z * Hz(k - 1, ms(a, 1), b, c, ms(z, 1)) - b * c * Hz(k - 1, a, ms(b, 1), ms(c, 1), z))

def comps(sizes, j):
    out = [()]
    for m in sizes:
        out = [p + (z,) for p in out for z in range(0, min(m, j - sum(p)) + 1)]
    return [p for p in out if sum(p) == j]

def prodB(ss, zs):
    r = 1
    for s, z in zip(ss, zs):
        r *= C(s, z)
    return r

class Inst:
    def __init__(s, n, d, w, T):
        s.n, s.d, s.w, s.T = n, d, w, T
        s.delta = d // 2
        s.shells = [0] + list(range(s.delta, w + 1))
    def isShell(s, a):
        return a == 0 or (s.delta <= a <= s.w)
    def cells8(s, t):
        n, w = s.n, s.w
        a, b, c, tt = t
        return (tt, ms(ms(w, a), tt), ms(ms(w, b), tt), ms(a + b + tt, w), ms(ms(w, c), tt), ms(a + c + tt, w),
                ms(b + c + tt, w), ms(ms(ms(ms(n, a), b), c), tt))
    def cellsZX(s, i):
        n, w = s.n, s.w
        return (ms(w, i), i, i, ms(ms(n, w), i))
    def patL(s, t):
        w = s.w
        a, b, c, tt = t
        return (tt, ms(ms(w, b), tt), ms(ms(w, c), tt), ms(b + c + tt, w))
    def vok(s, t):
        n, w = s.n, s.w
        a, b, c, tt = t
        return a + tt <= w and b + tt <= w and w <= a + b + tt and c + tt <= w and w <= a + c + tt and w <= b + c + tt and a + b + c + tt <= n
    def admT(s, t):
        return all(s.isShell(x) for x in t[:3]) and t[3] <= s.w and s.vok(t)

def key(t):
    a, b, c, tt = t
    return (min(a, b, c), a + b + c - min(a, b, c) - max(a, b, c), max(a, b, c), tt)

def perm6(u):
    a, b, c, t = u
    return [(a, b, c, t), (b, a, c, t), (a, c, b, t), (c, a, b, t), (b, c, a, t), (c, b, a, t)]

# ---------------------------------------------------------------- Lean semantics mirrored

class Blk:
    def __init__(s, rows, V):
        s.rows = list(rows); s.V = [list(v) for v in V]
        s.idx = {r: i for i, r in enumerate(s.rows)}
        s._M = {}
    def M(s, x, y):
        k = (x, y)
        if k not in s._M:
            if x in s.idx and y in s.idx:
                ix, iy = s.idx[x], s.idx[y]
                s._M[k] = sum(v[ix] * v[iy] for v in s.V)
            else:
                s._M[k] = 0
        return s._M[k]

class BlkM(Blk):
    """block given by its exact integer matrix on the listed rows"""
    def __init__(s, rows, Y):
        Blk.__init__(s, rows, [])
        s.Y = [list(r) for r in Y]
        assert len(s.Y) == len(s.rows) and all(len(r) == len(s.rows) for r in s.Y)
        assert all(s.Y[i][j] == s.Y[j][i] for i in range(len(s.rows)) for j in range(len(s.rows)))
    def M(s, x, y):
        if x in s.idx and y in s.idx:
            return s.Y[s.idx[x]][s.idx[y]]
        return 0

EMPTY = Blk([], [])

def ldl_cert(b):
    """exact weighted Gram certificate of the local Gram matrix: s*M = sum_k w_k u_k u_k^T (s>0, w_k>=0)"""
    m = len(b.rows)
    if m == 0:
        return 1, []
    M = [[Fraction(b.M(b.rows[i], b.rows[j])) for j in range(m)] for i in range(m)]
    A = [r[:] for r in M]
    terms = []
    for k in range(m):
        p = A[k][k]
        if p == 0:
            assert all(A[k][j] == 0 for j in range(m)), 'not PSD'
            continue
        assert p > 0, 'not PSD'
        ip = Fraction(p.denominator, p.numerator)
        l = [A[i][k] * ip for i in range(m)]
        terms.append((p, l))
        for i in range(m):
            for j in range(m):
                A[i][j] -= p * l[i] * l[j]
    assert all(A[i][j] == 0 for i in range(m) for j in range(m))
    ints = []
    den = 1
    for p, l in terms:
        g = 1
        for x in l:
            g = lcm(g, x.denominator)
        u = [int(x * g) for x in l]
        wq = Fraction(p.numerator, p.denominator * g * g)
        ints.append((wq, u))
        den = lcm(den, wq.denominator)
    S = den
    W = [(int(wq * S), u) for wq, u in ints]
    for i in range(m):
        for j in range(m):
            assert S * M[i][j] == sum(wk * u[i] * u[j] for wk, u in W)
    return S, W

def gE(M, k, h, e):
    e111, e110, e101, e100, e011, e010, e001, e000 = e
    return M(e101 + e100, e110 + e100) * Hz(k, e100, e101, e110, e111) * Hz(h, e000, e001, e010, e011)

def gB(I, M, k, h, t):
    return gE(M, k, h, I.cells8(t))

def Gw(I, M, k, h, i):
    P = I.cellsZX(i)
    tot = 0
    for z in comps(P, I.w):
        tot += prodB(P, z) * gE(M, k, h, (z[0], z[1], z[2], z[3], P[0] - z[0], P[1] - z[1], P[2] - z[2], P[3] - z[3]))
    return tot

def phiH(M, k, h, P, s):
    return M(s[0] + s[1], s[0] + s[2]) * Hz(k, s[3], s[2], s[1], s[0]) * Hz(h, ms(P[3], s[3]), ms(P[2], s[2]), ms(P[1], s[1]), ms(P[0], s[0]))

def om(r, q, l):
    return 0 if l < r else (1 if l == r else q)

def gsum(m, pat, g):
    return sum(z for t, z in zip(m, pat) if t == g)

def grpEq(m, x, pat):
    return all(gsum(m, pat, g) == x[g] for g in range(len(x)))

# ---------------------------------------------------------------- caps

def cap_cert(A):
    steps, M = capchain.chain(A)
    v = capchain.chain_value(A, steps, M)
    return (steps, M), v

def cap_lean(cc):
    steps, M = cc
    s = f'(.plot {M})'
    for j, b in reversed(steps):
        s = f'(.del {j} {b} {s})'
    return s

def rget(A, i):
    return A[i] if i < len(A) else (0, 0)

def rset(A, i, v):
    A = list(A)
    if i < len(A):
        A[i] = v
    return A

def wA(m, h, A):
    g = m[h]
    m0, a0 = rget(A, g)
    return rset(A, g, (ms(m0, 1), ms(a0, 1)))

# ---------------------------------------------------------------- Extended: new row kinds mirrored

REF = os.path.join(os.path.dirname(HERE), 'checks')

def load_ref():
    """the reference integer verifier (read-only copy) and its excerpt `legacy`"""
    if REF not in sys.path:
        sys.path.insert(0, REF)
    import legacy as L
    import arithmetic as VF
    return L, VF

def hyv(T, v, b, x):
    return T * (v[x] if x < len(v) else 0) - b

def histM(T, v, b, x, y):
    a, c = hyv(T, v, b, x), hyv(T, v, b, y)
    return 2 * a * c - a - c

def ivW(P, p, s, r):
    out = 1
    for g in range(4):
        out *= C(p[g], s[g]) * C(ms(P[g], p[g]), r[g])
    return out

def sc4(P, p, q):
    return sum(q[g] * (2 * p[g] - P[g]) for g in range(4))

def clipV(S, v, x):
    y = S * x - v
    return y if y > 0 else 0

def floordiv(a, b):
    # Lean Int `/` (Euclidean) for b > 0 is the floor
    assert b > 0
    return a // b

def mxv(k, beta, a):
    return max(beta * r - a * r * r for r in range(k + 1))

def clip_chk(n, w, delta, P, q, v, e, S, Z):
    """mirror of TripleSum.clipChk"""
    m = sum(P[g] * q[g] for g in range(4))
    sq = sum(P[g] * q[g] * q[g] for g in range(4))
    t = 2 * w - n
    Tp = n * sq - m * m
    A = n * v - S * m * t
    H = S * S * Tp
    B = n * (n - 4 * delta) - t * t
    U = A * A - H * B
    V = 2 * A * (n * e) - 4 * n * delta * H
    L = len(Z)
    ok = n > 0 and e >= 0 and S > 0 and Tp >= 0 and A >= 0 and U >= 0 and 2 * U * L + V >= 0 and (U * L + V) * L + (n * e) * (n * e) >= 0
    for k, (a, b, c) in enumerate(Z):
        if not (a >= 0 and b > 0):
            return False
        R = a * (w * k * k - delta * k * (k - 1)) + c * w * k + sum(P[g] * mxv(k, b * q[g] - c, a) for g in range(4))
        ok = ok and S * (2 * floordiv(R, b) - m * k) <= v * k + e
    return ok

def parent_pattern(I, L, child, parent):
    """shell i and pattern sigma at i whose reference class is the child class"""
    c = tuple(tuple(x) for x in child); pc = tuple(tuple(x) for x in parent)
    assert pc[0] == (0, 0) and pc[1] == (0, 0) and pc[2][0] == pc[2][1] and pc[2][0] in L.half_dists(c)
    i = pc[2][0]
    for p in L.patterns(I.n, I.w, i):
        if L.class_pattern(I.n, I.w, i, p) == c:
            return i, tuple(p)
    raise AssertionError(('parent pattern', child, parent))

# ---------------------------------------------------------------- build

def build(args):
    t0 = time.monotonic_ns()
    deep = json.load(open(args.deep))
    n, d, w, T = deep['n'], deep['d'], deep['w'], deep['excluded']
    I = Inst(n, d, w, T)
    capchain.D = d
    nb = len(deep['blocks'])
    dropped = Counter()
    if args.prim:
        # primitive Gram vectors with divisor G, and the pruned keep list of the residual replay
        prim = json.load(open(args.prim)); rep = json.load(open(args.keep))
        G = prim['divisor']
        assert rep['divisor'] == G
        keep = rep['keep']
        assert len(prim['blocks']) == nb
        for (tag, rows, _), b in zip(deep['blocks'], prim['blocks']):
            assert b['tag'] == tag and b['rows'] == rows
    else:
        # deep-only: the exact integer block matrices Y themselves, every supported row
        prim = rep = None
        G = 1
        keep = list(range(nb))
        for li, (t, f) in enumerate(deep['lin']):
            kind = t[0]
            ok = kind in ('merge', 'local', 'marg', 'lp', 'moment', 'interval', 'hist', 'clip', 'parent')
            if kind == 'kkt_shell':
                ok = len(t[1]) in (1, 2) and t[1][0][1] == 1
            if ok:
                keep.append(nb + li)
            else:
                dropped[kind] += 1
        if args.keep:
            # deep-only with a given keep list (same indices as the deep file)
            rk = set(json.load(open(args.keep))['keep'])
            keep = [i for i in keep if i in rk]
            print('deep-only with keep list:', len(keep), 'parts', flush=True)
        print('deep-only: rows dropped', dict(dropped), flush=True)
    Nsh = lambda i: C(w, i) * C(n - w, i)
    Lref = load_ref()[0] if any(idx >= nb and deep['lin'][idx - nb][0][0] == 'parent' for idx in keep) else None
    par_of = {}
    for idx in keep:
        if idx >= nb and deep['lin'][idx - nb][0][0] == 'parent':
            t = deep['lin'][idx - nb][0]
            par_of[idx] = parent_pattern(I, Lref, t[1], t[2])
    # multipliers m'_p = K * sigma_p * (f/G)
    sig = []
    for idx in keep:
        if idx < nb:
            tag = deep['blocks'][idx][0]
            if tag[0] == 'base':
                sig.append(Fraction(1, F(w, tag[1]) * F(n - w, tag[2])))
            else:
                _, j, k, h, q, W = tag
                sig.append(Fraction(C(n, w), C(n, j) * F(j, k) * F(n - j, h)))
        else:
            t, f = deep['lin'][idx - nb]
            assert f > 0 and f % G == 0
            kind = t[0]
            if kind in ('kkt_shell', 'moment'):
                s0 = Fraction(1)
            elif kind == 'lp':
                s0 = Fraction(C(n, w), F(n, t[1]))
            elif kind == 'hist':
                s0 = Fraction(C(n, w), 2 * C(n, t[1]))
            elif kind == 'parent':
                pi, ps = par_of[idx]
                s0 = Fraction(1, Nsh(pi) * prodB(I.cellsZX(pi), ps))
            else:
                s0 = Fraction(1, Nsh(t[1]))
            sig.append(s0 * (f // G))
    K = 1
    for s in sig:
        K = lcm(K, s.denominator)
    mp = {}
    for idx, s in zip(keep, sig):
        v = s * K
        assert v.denominator == 1 and v > 0
        mp[idx] = int(v)
    # ---- blocks
    base = {}   # (k,h) -> {0: (blk, c), 1: (blk, c)}
    holes = {}  # j -> {'q':, 'r':, 'es': [(k,h,blk,c)]}
    for idx in keep:
        if idx >= nb:
            continue
        tag, rows, _ = deep['blocks'][idx]
        blk = Blk(rows, prim['blocks'][idx]['V']) if prim else BlkM(rows, deep['blocks'][idx][2])
        if tag[0] == 'base':
            _, k, h, pr = tag
            base.setdefault((k, h), {})
            assert pr not in base[(k, h)]
            base[(k, h)][pr] = (blk, mp[idx], idx)
        else:
            _, j, k, h, q, W = tag
            r = min(z for z, _ in W)   # the first level: J at distance exactly d/2 from Z
            assert j + (w - I.delta) <= 2 * r
            Wd = dict((z, x) for z, x in W)
            for l in range(0, min(j, w) + 1):
                assert Wd.get(l, 0) == om(r, q, l), ('hole weights', tag)
            hq = ((j - r > 0 and j // (j - r) <= q) or (w - r > 0 and (n - j) // (w - r) <= q))
            assert hq
            holes.setdefault(j, {'q': q, 'r': r, 'es': []})
            assert holes[j]['q'] == q
            holes[j]['es'].append((k, h, blk, mp[idx], idx))
    baseL = []
    for (k, h) in sorted(base):
        e = base[(k, h)]
        b0, c0, i0 = e.get(0, (EMPTY, 0, None))
        b1, c1, i1 = e.get(1, (EMPTY, 0, None))
        baseL.append(dict(k=k, h=h, b0=b0, c0=c0, b1=b1, c1=c1, i0=i0, i1=i1))
    holeL = [dict(j=j, r=holes[j]['r'], q=holes[j]['q'], es=holes[j]['es']) for j in sorted(holes)]
    # ---- rows
    rows = defaultdict(list)   # shell -> list of ('merge', m, x, A, cc, Mu, Q) / ('wmerge', m, x, h, A, cc, Mu, Q) / ('marg', s)
    rows0 = []
    rowsX = defaultdict(list)  # shell -> ('ivl', s, r, A, cc, Mu, Q) / ('clip', q, v, e, S, Z, Mu, Qc) / ('par', sigma, Mu, Q)
    hists = []
    capstat = Counter()
    for idx in keep:
        if idx < nb:
            continue
        t, f = deep['lin'][idx - nb]
        kind = t[0]
        Mu = mp[idx]
        if kind in ('merge', 'local'):
            if kind == 'merge':
                _, i, m, x, q = t
            else:
                _, i, x, q = t
                m = [0, 1, 2, 3]
            P = I.cellsZX(i)
            A = [(gsum(m, P, g), x[g]) for g in range(len(x))]
            cc, v = cap_cert(A)
            assert v <= q, ('cap', t, v)
            capstat['merge'] += 1
            rows[i].append(('merge', tuple(m), tuple(x), A, cc, Mu, Mu * q))
        elif kind == 'interval':
            _, i, s_, t_, q = t
            P = I.cellsZX(i)
            conv = convert_interval(I, i, s_, t_, q)
            if conv is None and prim is not None:
                raise SystemExit('unsupported interval row shape %s' % (t,))
            if conv is None:
                # general interval row (Extended): sigma = s_, rho_g = P_g - t_g, one region (t - s, w - s)
                assert all(0 <= s_[g] <= t_[g] <= P[g] for g in range(4)) and sum(s_) <= w <= sum(t_)
                r_ = tuple(P[g] - t_[g] for g in range(4))
                A = [(sum(t_) - sum(s_), w - sum(s_))]
                cc, v = cap_cert(A)
                assert v <= q, ('ivl cap', t, v)
                ivF = prodB(P, s_) * prodB([P[g] - s_[g] for g in range(4)], r_)
                rows_x = ('ivl', tuple(s_), r_, A, cc, Mu, Mu * q * ivF)
                rowsX[i].append(rows_x)
                capstat['ivl'] += 1
            elif conv[0] == 'merge':
                _, m, x = conv
                A = [(gsum(m, P, g), x[g]) for g in range(len(x))]
                cc, v = cap_cert(A)
                assert v <= q
                F0 = q
                rows[i].append(('merge', tuple(m), tuple(x), A, cc, Mu, Mu * F0))
            else:
                _, m, x, hh, F0 = conv
                A = [(gsum(m, P, g), x[g]) for g in range(len(x))]
                A2 = wA(m, hh, A)
                cc, v = cap_cert(A2)
                assert P[hh] * v <= F0, ('wmerge cap', t, v)
                rows[i].append(('wmerge', tuple(m), tuple(x), hh, A, cc, Mu, Mu * F0))
            capstat['interval'] += 1
        elif kind == 'clip':
            _, i, Q4, v, e, S, Kz, Z = t
            assert len(Z) == Kz and len(Q4) == 4
            assert clip_chk(n, w, I.delta, I.cellsZX(i), Q4, v, e, S, Z), ('clip check', t)
            rowsX[i].append(('clip', tuple(Q4), v, e, S, [tuple(z) for z in Z], Mu, Mu * e))
            capstat['clip'] += 1
        elif kind == 'parent':
            i, sg = par_of[idx]
            rowsX[i].append(('par', sg, Mu, Mu * prodB(I.cellsZX(i), sg)))
            capstat['par'] += 1
        elif kind == 'hist':
            _, j, l, q, v, b = t
            assert 0 <= j <= n and max(0, w + j - n) <= l <= min(w, j) and len(v) == j + 1
            A = [(j, l), (n - j, w - l)]
            cc, cv = cap_cert(A)
            assert cv <= q, ('hist cap', t, cv)
            hists.append(dict(j=j, l=l, q=q, v=list(v), b=b, cc=cc, Mu=Mu, idx=idx))
            capstat['hist'] += 1
        elif kind == 'marg':
            _, i, sg = t
            assert abs(sg) == 1
            rows[i].append(('marg', sg * Mu))
        elif kind == 'kkt_shell':
            _, ps, q = t
            if len(ps) == 1:
                (i, b), = ps
                assert b == 1
                A = [(w, w - i), (n - w, i)]
                cc, v = cap_cert(A)
                assert v <= q
                rows0.append(('kkt1', i, cc, Mu, Mu * q))
            elif len(ps) == 2:
                (i1, b1), (i2, c2) = ps
                assert b1 == 1
                A1 = [(w, w - i1), (n - w, i1)]; A2 = [(w, w - i2), (n - w, i2)]
                cc1, v1 = cap_cert(A1); cc2, v2 = cap_cert(A2)
                assert v1 <= q and v2 <= 1
                P2 = I.cellsZX(i2)
                L = []
                for y in product4(P2):
                    if sum(y) == w and y[0] + y[1] == w - i1 and I.isShell(w - (y[0] + y[2])):
                        A = [(P2[g], y[g]) for g in range(4)]
                        cc, v = cap_cert(A)
                        L.append((y, A, cc, v))
                pv = sum(e[3] for e in L)
                assert pv + c2 <= q, ('kkt2 joint', pv, c2, q)
                rows0.append(('kkt2', i1, i2, c2, q, cc1, cc2, L, Mu, Mu * q))
            else:
                raise SystemExit('unsupported kkt row')
        elif kind == 'lp':
            rows0.append(('lp', t[1], Mu))
        elif kind == 'moment':
            rows0.append(('mom', t[1], t[2], Mu))
        else:
            raise SystemExit('unsupported row kind ' + kind)
    rowsL = [(i, rows[i]) for i in sorted(rows)]
    rowsXL = [(i, rowsX[i]) for i in sorted(rowsX)]
    D = dict(I=I, K=K, base=baseL, holes=holeL, rows=rowsL, rows0=rows0, mp=mp, keep=keep, rep=rep, capstat=capstat,
             dropped=dropped, hists=hists, rowsX=rowsXL, deep=deep, nb=nb)
    print('build', secs(t0), 's  base groups', len(baseL), 'hole groups', len(holeL),
          'row shells', len(rowsL), 'rows', sum(len(r) for _, r in rowsL), 'rows0', len(rows0), 'caps', dict(capstat),
          'hist', len(hists), 'rowsX', sum(len(r) for _, r in rowsXL), flush=True)
    return D

def product4(P):
    for a in range(P[0] + 1):
        for b in range(P[1] + 1):
            for c in range(P[2] + 1):
                for e in range(P[3] + 1):
                    yield (a, b, c, e)

def convert_interval(I, i, s, t, q):
    """interval row  q*prod C(m,s)C(m-s,t-s) [pair] - [a=i] prod C(z,s)C(m-z,t-z)  as a grouped row.
    Supported: each cell is forced (s=t, and then z=s), free (s=0, t=m), or one cell with s=1, t=m (weight z)."""
    P = I.cellsZX(i)
    kinds = []
    for g in range(4):
        if s[g] == t[g]:
            kinds.append('fix')
        elif s[g] == 0 and t[g] == P[g]:
            kinds.append('free')
        elif s[g] == 1 and t[g] == P[g]:
            kinds.append('wt')
        else:
            return None
    # the forced cells must have C(z,s)C(m-z,t-z) = [z = s] : true when s = t
    F0 = q
    for a, b, m in zip(s, t, P):
        F0 *= C(m, a) * C(m - a, b - a)
    wt = [g for g in range(4) if kinds[g] == 'wt']
    free = [g for g in range(4) if kinds[g] == 'free']
    fix = [g for g in range(4) if kinds[g] == 'fix']
    if len(wt) > 1:
        return None
    # group: each fixed cell its own group, all free cells (and the weighted cell) into one group
    m = [0] * 4; x = []
    gid = 0
    for g in fix:
        m[g] = gid; x.append(s[g]); gid += 1
    rest = free + wt
    if rest:
        for g in rest:
            m[g] = gid
        x.append(I.w - sum(s[g] for g in fix)); gid += 1
    if not wt:
        return ('merge', m, x)
    return ('wmerge', m, x, wt[0], F0)

def interval_weight(I, i, s, t, pat):
    P = I.cellsZX(i)
    r = 1
    for a, z, b, m in zip(s, pat, t, P):
        r *= C(z, a) * C(m - z, b - z)
    return r

# ---------------------------------------------------------------- per-type evaluation (mirror of Etot)

def Etot_type(D, t, cache):
    I = D['I']; n, w, T = I.n, I.w, I.T
    a, b, c, tt = t
    tot = 0
    # base
    for g in D['base']:
        k, h = g['k'], g['h']
        Mb = lambda x, y, g=g: g['c0'] * g['b0'].M(x, y) - g['c1'] * g['b1'].M(x, y)
        tot += gB(I, Mb, k, h, t)
        if c == 0:
            ck = ('Gw', k, h, a)
            if ck not in cache:
                cache[ck] = Gw(I, lambda x, y, g=g: g['c1'] * g['b1'].M(x, y), k, h, a)
            tot += cache[ck]
    # holes
    c8 = I.cells8(t)
    P = I.cellsZX(c)
    for Gh in D['holes']:
        j, r, q = Gh['j'], Gh['r'], Gh['q']
        leaf = lambda s, Gh=Gh, P=P: sum(phiH(lambda x, y, e=e: e[3] * e[2].M(x, y), e[0], e[1], P, s) for e in Gh['es'])
        if c == 0:
            ck = ('P2', j, a)
            if ck not in cache:
                Pa = I.cellsZX(a)
                cache[ck] = sum(prodB(Pa, s) * sum(phiH(lambda x, y, e=e: e[3] * e[2].M(x, y), e[0], e[1], Pa, s) for e in Gh['es'])
                                for s in comps(Pa, j))
            tot += q * cache[ck]
        # Psi3 with pruning
        s3 = 0
        for l in range(r, min(j, sum(c8[:4])) + 1):
            for yz in comps(c8[:4], l):
                fz = prodB(c8[:4], yz)
                for yn in comps(c8[4:], j - l):
                    s = tuple(x + y for x, y in zip(yz, yn))
                    s3 += om(r, q, l) * fz * prodB(c8[4:], yn) * leaf(s)
        tot -= s3
    # rows of shell a (and all for c = 0)
    for i, R in D['rows']:
        if c != 0 and a != i:
            continue
        for rw in R:
            if rw[0] == 'merge':
                _, m, x, A, cc, Mu, Q = rw
                v = (Q if (c == 0 and a == i) else 0) - (Mu if (a == i and grpEq(m, x, I.patL(t))) else 0)
            elif rw[0] == 'wmerge':
                _, m, x, hh, A, cc, Mu, Q = rw
                v = (Q if (c == 0 and a == i) else 0) - (Mu * I.patL(t)[hh] if (a == i and grpEq(m, x, I.patL(t))) else 0)
            else:
                s = rw[1]
                v = s * ((-T if (c == 0 and a == i) else 0) + (1 if a == i else 0))
            tot += v
    # Extended: histogram rows (table of histM on [0, j]^2, level exactly l)
    for hk, Hh in enumerate(D.get('hists', [])):
        j, l, q, v, b, Mu = Hh['j'], Hh['l'], Hh['q'], Hh['v'], Hh['b'], Hh['Mu']
        Mh = lambda x, y, j=j, v=v, b=b: histM(T, v, b, x, y) if (x <= j and y <= j) else 0
        if c == 0:
            ck = ('H2', hk, a)
            if ck not in cache:
                Pa = I.cellsZX(a)
                cache[ck] = sum(prodB(Pa, s) * Mh(s[0] + s[1], s[0] + s[2]) for s in comps(Pa, j))
            tot += Mu * q * cache[ck]
        s3 = 0
        if l <= j:
            for yz in comps(c8[:4], l):
                fz = prodB(c8[:4], yz)
                for yn in comps(c8[4:], j - l):
                    s = tuple(x + y for x, y in zip(yz, yn))
                    s3 += fz * prodB(c8[4:], yn) * Mh(s[0] + s[1], s[0] + s[2])
        tot -= Mu * s3
    # Extended: interval / clip / parent rows of shell a (and all for c = 0)
    for i, R in D.get('rowsX', []):
        if c != 0 and a != i:
            continue
        Pi = I.cellsZX(i)
        pat = I.patL(t)
        pr = (c == 0 and a == i)
        for rw in R:
            if rw[0] == 'ivl':
                _, s_, r_, A, cc, Mu, Q = rw
                tot += (Q if pr else 0) - (Mu * ivW(Pi, pat, s_, r_) if a == i else 0)
            elif rw[0] == 'clip':
                _, Q4, v, e, S, Z, Mu, Qc = rw
                tot += (Qc if pr else 0) - (Mu * clipV(S, v, sc4(Pi, pat, Q4)) if a == i else 0)
            else:
                _, sg, Mu, Q = rw
                tot += (Q if pr else 0) - (Mu if (a == i and tuple(pat) == tuple(sg)) else 0)
    if c == 0:
        for rw in D['rows0']:
            if rw[0] == 'kkt1':
                _, i, cc, Mu, Q = rw
                tot += (Q if a == 0 else 0) - (Mu if a == i else 0)
            elif rw[0] == 'kkt2':
                _, i1, i2, c2, q, cc1, cc2, L, Mu, Q = rw
                tot += (Q if a == 0 else 0) - (Mu if a == i1 else 0) - (c2 * Mu if a == i2 else 0)
            elif rw[0] == 'lp':
                _, k, Mu = rw
                tot += Mu * Hz(k, ms(ms(n, w), a), a, a, ms(w, a))
            elif rw[0] == 'mom':
                _, k, z, Mu = rw
                A0 = z * (z + 1) * C(n, k) - (2 * z + 1) * T * C(w, k)
                tot += Mu * (T * C(ms(w, a), k) + (A0 if a == 0 else 0))
    return tot

def evaluate(D, force_fail=False):
    t0 = time.monotonic_ns()
    I = D['I']; w, T = I.w, I.T
    VT = [(a, b, c, t) for a in I.shells for b in I.shells for c in I.shells for t in range(w + 1) if I.admT((a, b, c, t))]
    orbs = sorted(set(key(t) for t in VT))
    cls = {u: [] for u in orbs}
    for t in VT:
        cls[key(t)].append(t)
    cache = {}
    val = {}
    for t in VT:
        val[t] = Etot_type(D, t, cache)
    if force_fail:
        val[VT[0]] += 1
    A = {u: sum(val[t] for t in cls[u]) for u in orbs}
    # cross-check with the independent residual replay: A_u * lambda_u = K * B_u
    rep = D['rep']
    if rep is None:
        bad = xcheck_rows(D, orbs, cls, A)
        print('evaluate', secs(t0), 's  types', len(VT), 'orbits', len(orbs), 'cross-check vs reference verifier BAD', bad,
              flush=True)
        return VT, orbs, cls, A, bad
    keys = [tuple(u) for u in rep['orbits']]
    B = dict(zip(keys, rep['pruned_coeff']))
    Nsh = lambda i: C(I.w, i) * C(I.n - I.w, i)
    bad = 0
    for u in orbs:
        lam = Nsh(cls[u][0][0]) * prodB(I.cellsZX(cls[u][0][0]), I.patL(cls[u][0]))
        for t in cls[u]:
            assert Nsh(t[0]) * prodB(I.cellsZX(t[0]), I.patL(t)) == lam
        if A[u] * lam != D['K'] * B.get(u, 0):
            bad += 1
    extra = [u for u in keys if u not in A and B[u] != 0]
    bad += len(extra)
    print('evaluate', secs(t0), 's  types', len(VT), 'orbits', len(orbs), 'cross-check BAD', bad, flush=True)
    return VT, orbs, cls, A, bad

def xcheck_rows(D, orbs, cls, A):
    """deep-only: the orbit values against the reference integer verifier semantics on exactly the kept parts:
    A_u * lambda_u = K * Areference[class(u)]  with  lambda_u = N_a * prod C(cells, pattern)"""
    t0 = time.monotonic_ns()
    L, VF = load_ref()
    I = D['I']; n, w, d, T = I.n, I.w, I.d, I.T
    deep, nb = D['deep'], D['nb']
    V = L.Vars(n, w, d)
    row_totals = Counter()
    for idx in D['keep']:
        if idx < nb:
            tg, rw, Y = deep['blocks'][idx]
            row_totals.update(VF.block(V, tg, rw, Y))
        else:
            t, f = deep['lin'][idx - nb]
            for u, x in VF.row(V, T, t).items():
                row_totals[u] += x * f
    Nsh = lambda i: C(I.w, i) * C(I.n - I.w, i)
    bad = 0
    hit = set()
    for u in orbs:
        t = cls[u][0]
        c = L.class_pattern(n, w, t[0], I.patL(t))
        for t2 in cls[u]:
            assert L.class_pattern(n, w, t2[0], I.patL(t2)) == c
        vid = V.get(c)
        lam = Nsh(t[0]) * prodB(I.cellsZX(t[0]), I.patL(t))
        if vid is None:
            bad += (A[u] != 0)
            continue
        hit.add(vid)
        if A[u] * lam != D['K'] * row_totals[vid]:
            bad += 1
    extra = [vid for vid, x in row_totals.items() if x != 0 and vid not in hit]
    bad += len(extra)
    print('xcheck_rows', secs(t0), 's  classes', len(V.idx), 'hit', len(hit), 'extra', len(extra), 'BAD', bad, flush=True)
    return bad

def finish(D, orbs, cls, A):
    I = D['I']; w, T = I.w, I.T
    Nsh = lambda i: C(I.w, i) * C(I.n - I.w, i)
    pairs = {i: (0, i, i, w - i) for i in I.shells}
    pairs[0] = (0, 0, 0, w)
    inv = {v: i for i, v in pairs.items()}
    FE = []
    for u in orbs:
        if u in inv:
            FE.append(dict(u=u, cl=cls[u], A=A[u], i=inv[u], f=1, s=u))
        elif A[u] <= 0:
            FE.append(dict(u=u, cl=cls[u], A=A[u], i=0, f=0, s=u))
        else:
            tgt = max(sorted({i for i in u[:3]}), key=Nsh)
            sg = [t for t in perm6(u) if t[0] == tgt][0]
            f = prodB(I.cellsZX(tgt), I.patL(sg))
            FE.append(dict(u=u, cl=cls[u], A=A[u], i=tgt, f=f, s=sg))
    Bsh = {i: sum(e['A'] * e['f'] for e in FE if e['i'] == i) for i in I.shells}
    rowv = [Bsh[0] + (T - 1) * Bsh[i] for i in I.shells[1:]]
    return FE, rowv

# ---------------------------------------------------------------- Lean output

def L_list(xs):
    return '[' + ', '.join(xs) + ']'

def L_int(x):
    return str(x) if x >= 0 else f'({x})'

def L_nats(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'

def L_ints(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'

def L_t4(t):
    return '⟨%d, %d, %d, %d⟩' % tuple(t)

def L_pairs(A):
    return '[' + ', '.join('(%d, %d)' % p for p in A) + ']'

def tab_rows(Mf, lim):
    return [[Mf(x, x + dd) for dd in range(lim + 1 - x)] for x in range(lim + 1)]

def L_tab(rows):
    return '[' + ',\n    '.join(L_ints(r) for r in rows) + ']'

def write_lean(D, FE, args, ns):
    I = D['I']; n, w, T, delta = I.n, I.w, I.T, I.delta
    out = args.out
    os.makedirs(out, exist_ok=True)
    mod = f'WeightBound.{ns}'
    files = {}
    ext = bool(D.get('hists')) or bool(D.get('rowsX'))
    hdr = lambda imp, doc: f'import {imp}\n/-! {doc} -/\nnamespace TripleSum.{ns}\nopen TripleSum\nset_option maxRecDepth 100000\n\n'
    # --- blocks: tables with weighted Gram certificates
    bl = []
    def psdt(name, b, c, lim):
        S, W = ldl_cert(b)
        t = tab_rows(lambda x, y: c * b.M(x, y), lim) if b.rows else []
        Ds = '[' + ',\n    '.join(f'({c * wk}, {L_ints(u)})' for wk, u in W) + ']'
        bl.append(f'noncomputable def {name} : PSDT where\n  lim := {lim}\n  t := {L_tab(t)}\n  s := {S}\n'
                  f'  rows := {L_nats(b.rows)}\n  D := {Ds}\n')
        return name
    tb = []
    bnames = []
    for g in D['base']:
        p0 = psdt(f'p_b{g["k"]}_{g["h"]}_0', g['b0'], g['c0'], w)
        p1 = psdt(f'p_b{g["k"]}_{g["h"]}_1', g['b1'], g['c1'], w)
        nm = f'bg_{g["k"]}_{g["h"]}'
        bnames.append(nm)
        tB = tab_rows(lambda x, y: g['c0'] * g['b0'].M(x, y) - g['c1'] * g['b1'].M(x, y), w)
        tb.append(f'noncomputable def {nm} : BaseG where\n  k := {g["k"]}\n  h := {g["h"]}\n  P0 := {p0}\n  P1 := {p1}\n'
                  f'  tB := {L_tab(tB)}\n')
    hnames = []
    for Gh in D['holes']:
        es = []
        for (k, h, b, c, idx) in Gh['es']:
            pn = psdt(f'p_h{Gh["j"]}_{k}_{h}', b, c, Gh['j'])
            nm = f'he_{Gh["j"]}_{k}_{h}'
            tb.append(f'noncomputable def {nm} : HoleE where\n  k := {k}\n  h := {h}\n  P := {pn}\n')
            es.append(nm)
        nm = f'hg_{Gh["j"]}'
        hnames.append(nm)
        tb.append(f'noncomputable def {nm} : HoleG where\n  j := {Gh["j"]}\n  r := {Gh["r"]}\n  q := {Gh["q"]}\n  es := {L_list(es)}\n')
    files['Blocks'] = hdr('WeightBound.Extended.Sound2' if ext else 'WeightBound.Sound', f'Block tables with weighted Gram certificates ({ns}).') + '\n'.join(bl) + f'\nend TripleSum.{ns}\n'
    files['Tables'] = hdr(f'{mod}.Blocks', f'Block groups ({ns}).') + '\n'.join(tb) + f'\nend TripleSum.{ns}\n'
    # --- rows
    rl = []
    rnames = []
    for i, R in D['rows']:
        items = []
        for rw in R:
            if rw[0] == 'merge':
                _, m, x, A, cc, Mu, Q = rw
                items.append(f'.merge {m[0]} {m[1]} {m[2]} {m[3]} {L_nats(x)} {L_pairs(A)} {cap_lean(cc)} {Mu} {Q}')
            elif rw[0] == 'wmerge':
                _, m, x, hh, A, cc, Mu, Q = rw
                items.append(f'.wmerge {m[0]} {m[1]} {m[2]} {m[3]} {L_nats(x)} {hh} {L_pairs(A)} {cap_lean(cc)} {Mu} {Q}')
            else:
                items.append(f'.marg {L_int(rw[1])}')
        nm = f'rows_{i}'
        rnames.append((i, nm))
        rl.append(f'noncomputable def {nm} : List RowD := [\n  ' + ',\n  '.join(items) + ']\n')
    r0 = []
    for rw in D['rows0']:
        if rw[0] == 'kkt1':
            _, i, cc, Mu, Q = rw
            r0.append(f'.kkt1 {i} {cap_lean(cc)} {Mu} {Q}')
        elif rw[0] == 'kkt2':
            _, i1, i2, c2, q, cc1, cc2, L, Mu, Q = rw
            Ls = '[' + ', '.join(f'({L_nats(y)}, {L_pairs(A)}, {cap_lean(cc)})' for (y, A, cc, v) in L) + ']'
            r0.append(f'.kkt2 {i1} {i2} {c2} {q} {cap_lean(cc1)} {cap_lean(cc2)} {Ls} {Mu} {Q}')
        elif rw[0] == 'lp':
            r0.append(f'.lp {rw[1]} {rw[2]}')
        else:
            r0.append(f'.mom {rw[1]} {rw[2]} {rw[3]}')
    rl.append('noncomputable def rows0 : List Row0 := [\n  ' + ',\n  '.join(r0) + ']\n')
    rl.append(f'noncomputable def cert : Cert where\n  n := {n}\n  w := {w}\n  δ := {delta}\n  T := {T}\n  base := {L_list(bnames)}\n'
              f'  holes := {L_list(hnames)}\n  rows := {L_list(["(%d, %s)" % (i, nm) for i, nm in rnames])}\n  rows0 := rows0\n')
    xnames = []
    hrnames = []
    if ext:
        for hk, Hh in enumerate(D['hists']):
            nm = f'hr{hk}'
            hrnames.append(nm)
            tH = tab_rows(lambda x, y, Hh=Hh: histM(T, Hh['v'], Hh['b'], x, y), Hh['j'])
            rl.append(f'noncomputable def {nm} : HistR where\n  j := {Hh["j"]}\n  l := {Hh["l"]}\n  q := {Hh["q"]}\n'
                      f'  v := {L_ints(Hh["v"])}\n  b := {L_int(Hh["b"])}\n  t := {L_tab(tH)}\n  cc := {cap_lean(Hh["cc"])}\n'
                      f'  Mu := {Hh["Mu"]}\n')
        for i, R in D['rowsX']:
            items = []
            for rw in R:
                if rw[0] == 'ivl':
                    _, s_, r_, A, cc, Mu, Q = rw
                    items.append(f'.ivl {s_[0]} {s_[1]} {s_[2]} {s_[3]} {r_[0]} {r_[1]} {r_[2]} {r_[3]} {cap_lean(cc)} {Mu} {Q}')
                elif rw[0] == 'clip':
                    _, Q4, v, e, S, Z, Mu, Qc = rw
                    Zs = '[' + ', '.join(f'({a}, {b}, {L_int(c)})' for a, b, c in Z) + ']'
                    items.append(f'.clip {L_int(Q4[0])} {L_int(Q4[1])} {L_int(Q4[2])} {L_int(Q4[3])} {L_int(v)} {L_int(e)} {L_int(S)} {Zs} {Mu} {Qc}')
                else:
                    _, sg, Mu, Q = rw
                    items.append(f'.par {L_nats(sg)} {Mu} {Q}')
            nm = f'rowsX_{i}'
            xnames.append((i, nm))
            rl.append(f'noncomputable def {nm} : List RowX := [\n  ' + ',\n  '.join(items) + ']\n')
        rl.append(f'noncomputable def cert2 : Cert2 where\n  C := cert\n  hist := {L_list(hrnames)}\n'
                  f'  rowsX := {L_list(["(%d, %s)" % (i, nm) for i, nm in xnames])}\n')
    files['Rows'] = hdr(f'{mod}.Tables', f'Rows with cap chains and the certificate ({ns}).') + '\n'.join(rl) + f'\nend TripleSum.{ns}\n'
    # --- static checks
    st = []
    for nm in bnames:
        st.append(f'theorem ok_{nm} : baseOK {w} {nm} = true := by decide +kernel\n')
    for Gh, nm in zip(D['holes'], hnames):
        st.append(f'theorem ok_{nm} : holeOK {n} {w} {delta} {nm} = true := by decide +kernel\n')
    for i, nm in rnames:
        st.append(f'theorem ok_{nm} : ({nm}).all (rowOK {n} {w} {delta} {i}) = true := by decide +kernel\n')
    st.append(f'theorem ok_rows0 : rows0.all (row0OK {n} {w} {delta}) = true := by decide +kernel\n')
    simp_names = ', '.join([f'ok_{nm}' for nm in bnames] + [f'ok_{nm}' for nm in hnames])
    if not ext:
        st.append(f'theorem static_ok : staticOK cert = true := by\n'
                  f'  have hr : rowsOK {n} {w} {delta} cert.rows = true := by\n'
                  f'    simp only [rowsOK, cert, List.all_cons, List.all_nil, Bool.and_true, ' + ', '.join(f'ok_{nm}' for _, nm in rnames) + ']\n'
                  f'  simp only [staticOK, hr, ok_rows0, Bool.and_true]\n'
                  f'  simp only [cert, List.all_cons, List.all_nil, Bool.and_true, {simp_names}]\n'
                  f'  decide\n')
    else:
        # Extended: the static check by rewriting with the parts (no evaluation of the whole check in the elaborator)
        rlist = L_list(["(%d, %s)" % (i, nm) for i, nm in rnames])
        st.append(f'theorem ok_bases : List.all {L_list(bnames)} (baseOK {w}) = true := by\n'
                  f'  simp only [List.all_cons, List.all_nil, Bool.and_true' + ''.join(f', ok_{nm}' for nm in bnames) + ']\n')
        st.append(f'theorem ok_holes : List.all {L_list(hnames)} (holeOK {n} {w} {delta}) = true := by\n'
                  f'  simp only [List.all_cons, List.all_nil, Bool.and_true' + ''.join(f', ok_{nm}' for nm in hnames) + ']\n')
        st.append(f'theorem ok_rowsAll : rowsOK {n} {w} {delta} {rlist} = true := by\n'
                  f'  simp only [rowsOK, List.all_cons, List.all_nil, Bool.and_true' + ''.join(f', ok_{nm}' for _, nm in rnames) + ']\n')
        st.append(f'theorem static_ok : staticOK cert = true := by\n'
                  f'  show (decide ({delta} ≤ {w}) && List.all {L_list(bnames)} (baseOK {w}) && List.all {L_list(hnames)} (holeOK {n} {w} {delta})\n'
                  f'    && rowsOK {n} {w} {delta} {rlist} && List.all rows0 (row0OK {n} {w} {delta})) = true\n'
                  f'  rw [ok_bases, ok_holes, ok_rowsAll, ok_rows0]\n'
                  f'  all_goals rfl\n')
    if ext:
        for nm in hrnames:
            st.append(f'theorem ok_{nm} : histOK {n} {w} {delta} {T} {nm} = true := by decide +kernel\n')
        for i, nm in xnames:
            st.append(f'theorem ok_{nm} : ({nm}).all (xOK {n} {w} {delta} {i}) = true := by decide +kernel\n')
        st.append(f'theorem ok_hists : List.all {L_list(hrnames)} (histOK {n} {w} {delta} {T}) = true := by\n'
                  f'  simp only [List.all_cons, List.all_nil, Bool.and_true' + ''.join(f', ok_{nm}' for nm in hrnames) + ']\n')
        st.append(f'theorem ok_rowsXs : rowsXOK {n} {w} {delta} {L_list(["(%d, %s)" % (i, nm) for i, nm in xnames])} = true := by\n'
                  f'  simp only [rowsXOK, List.all_cons, List.all_nil, Bool.and_true' + ''.join(f', ok_{nm}' for _, nm in xnames) + ']\n')
        st.append(f'theorem static_ok2 : staticOK2 cert2 = true := by\n'
                  f'  show (staticOK cert && List.all {L_list(hrnames)} (histOK {n} {w} {delta} {T})\n'
                  f'    && rowsXOK {n} {w} {delta} {L_list(["(%d, %s)" % (i, nm) for i, nm in xnames])}) = true\n'
                  f'  rw [static_ok, ok_hists, ok_rowsXs]\n  rfl\n')
    files['Static'] = hdr(f'{mod}.Rows', f'Finite checks of blocks, tables and rows ({ns}).') + '\n'.join(st) + f'\nend TripleSum.{ns}\n'
    # --- orbit chunks
    ch = args.chunk
    chunks = [FE[i:i + ch] for i in range(0, len(FE), ch)]
    onames = []
    oid = 0
    for ci, E in enumerate(chunks):
        body = ''
        names = []
        for e in E:
            on = f'o{oid}'
            oid += 1
            names.append(on)
            body += (f'noncomputable def {on} : FE := {{ u := {L_t4(e["u"])}, cl := {L_list([L_t4(t) for t in e["cl"]])}, '
                     f'A := {L_int(e["A"])}, i := {e["i"]}, f := {e["f"]}, σ := {L_t4(e["s"])} }}\n'
                     + (f'theorem ok_{on} : feChk2 cert2 {on} = true := by decide +kernel\n\n' if ext else
                      f'theorem ok_{on} : feChk cert {on} = true := by decide +kernel\n\n'))
        nm = f'E{ci}'
        onames.append(nm)
        body += f'noncomputable def {nm} : List FE := {L_list(names)}\n\n'
        body += (f'theorem ok_{nm} : {nm}.all ({"feChk2 cert2" if ext else "feChk cert"}) = true := by\n  simp only [{nm}, List.all_cons, List.all_nil, '
                 + ', '.join(f'ok_{x}' for x in names) + ', Bool.and_true]\n')
        files[f'Orb{ci}'] = hdr(f'{mod}.Rows', f'Orbit values, chunk {ci} ({ns}).') + body + f'\nend TripleSum.{ns}\n'
    # --- main
    imps = '\n'.join(f'import {mod}.Orb{ci}' for ci in range(len(chunks)))
    rest = I.shells[1:]
    mb = (f'import {mod}.Static\n{imps}\n/-! The certificate closes: no code of size {T} ({ns}). -/\nnamespace TripleSum.{ns}\nopen TripleSum\n\n'
          f'noncomputable def E : List FE := ' + ' ++ '.join(onames) + '\n\n'
          f'theorem ok_E : E.all ({"feChk2 cert2" if ext else "feChk cert"}) = true := by\n  simp only [E, List.all_append, ' + ', '.join(f'ok_{nm}' for nm in onames) + ', Bool.and_true]\n\n'
          f'theorem ok_orbs : orbsOK E = true := by decide +kernel\n\n'
          f'theorem ok_cl : clChk {n} {w} {delta} (E.map FE.u) = true := by decide +kernel\n\n'
          f'theorem ok_fin : finChk cert E {L_nats(rest)} = true := by decide +kernel\n\n'
          f'theorem no_code {{χ : Word → Bool}} (hC : IsCode {n} {w} {delta} χ) (hT : card {n} χ = {T}) : False :=\n'
          + (f'  cert2_contra cert2 E {L_nats(rest)} static_ok2 ok_E ok_orbs ok_cl ok_fin hC hT\n\nend TripleSum.{ns}\n' if ext else
             f'  cert_contra cert E {L_nats(rest)} static_ok ok_E ok_orbs ok_cl ok_fin hC hT\n\nend TripleSum.{ns}\n'))
    files['Main'] = mb
    # --- public statement A(n, 2δ, w) ≤ T - 1 through the list-code bridge
    fb = (f'import WeightBound.Bound\nimport {mod}.Main\n/-! Public statement A({n},{2 * delta},{w}) ≤ {T - 1} ({ns}). -/\n'
          f'namespace WeightBound\n\n'
          f'theorem ub_{n}_{2 * delta}_{w} : UpperBound {n} {2 * delta} {w} {T - 1} :=\n'
          f'  upper_of_no_code (n := {n}) (δ := {delta}) (w := {w}) (T := {T}) (fun _ hC hT => TripleSum.{ns}.no_code hC hT)\n\n'
          f'end WeightBound\n')
    files['Final'] = fb
    sub = os.path.join(out, ns)
    os.makedirs(sub, exist_ok=True)
    order = ['Blocks', 'Tables', 'Rows', 'Static'] + [f'Orb{ci}' for ci in range(len(chunks))] + ['Main', 'Final']
    for k in order:
        open(os.path.join(sub, k + '.lean'), 'w', encoding='utf8', newline='\n').write(files[k])
    json.dump(dict(order=[f'{mod}.{k}' for k in order]), open(os.path.join(sub, 'order.json'), 'w'))
    return order

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--deep', required=True)
    ap.add_argument('--prim', default='')
    ap.add_argument('--keep', default='')
    ap.add_argument('--out', required=True)
    ap.add_argument('--ns', required=True)
    ap.add_argument('--chunk', type=int, default=8)
    ap.add_argument('--force-fail', action='store_true')
    ap.add_argument('--no-lean', action='store_true')
    args = ap.parse_args()
    t0 = time.monotonic_ns()
    D = build(args)
    VT, orbs, cls, A, bad = evaluate(D, args.force_fail)
    FE, rowv = finish(D, orbs, cls, A)
    worst = max(rowv)
    print('finish rows max', worst, 'negative', worst < 0, flush=True)
    if bad or worst >= 0:
        print('FloatOps=0 BAD=%d' % (bad + (worst >= 0)))
        sys.exit(1)
    if not args.no_lean:
        order = write_lean(D, FE, args, args.ns)
        print('wrote', len(order), 'modules to', os.path.join(args.out, args.ns))
    print('total', secs(t0), 's  FloatOps=0 BAD=0')

if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('FloatOps=0 BAD=1 assertion', e)
        sys.exit(1)
