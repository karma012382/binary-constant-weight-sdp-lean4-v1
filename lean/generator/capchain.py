"""Cap chains (deletion + Plotkin) for region families; pure integers (FloatOps=0).
A region list is a tuple of (m, a): m positions, every member has a ones there.
Members are pairwise at Hamming distance >= D."""
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)
D = 8

def plotT(M, m, a):
    q = a * M // m if m else 0
    return 2 * (M * M * a - (2 * q + 1) * M * a + m * q * (q + 1))

def plotD(M, A):
    return sum(plotT(M, m, a) for m, a in A)

def canon(A):
    return tuple(sorted((m, min(a, m - a)) for m, a in A if 0 < a < m))

@lru_cache(None)
def best(C):
    """(value, rule) for a canonical region tuple C."""
    # Plotkin terminal: first M>=2 with plotD < D*M*(M-1)
    cand = None
    M = 2
    lim = 1
    for m, a in C:
        lim *= 1  # placeholder
    # product bound only used as search limit
    from math import comb
    prod = 1
    for m, a in C: prod *= comb(m, a)
    while M <= prod + 1:
        if plotD(M, C) < D * M * (M - 1):
            cand = (M - 1, ('plot', M)); break
        M += 1
        if M > 4096: break
    for idx, (m, a) in enumerate(C):
        for bit in (0, 1):
            div = a if bit else m - a
            if div <= 0: continue
            child = canon(C[:idx] + ((m - 1, a - bit),) + C[idx + 1:])
            r = best(child)[0]
            v = m * r // div
            if cand is None or v < cand[0]:
                cand = (v, ('del', (m, a), bit))
    return cand

def chain(A):
    """Concrete chain for an actual region list A (list of (m,a)): steps [(j,b)], final M, value."""
    A = list(A)
    steps = []
    while True:
        C = canon(A)
        v, rule = best(C)
        if rule[0] == 'plot':
            M = rule[1]
            assert plotD(M, A) < D * M * (M - 1)
            return steps, M
        _, (m, amin), bit = rule
        for j, (mj, aj) in enumerate(A):
            if mj == m and 0 < aj < mj and min(aj, mj - aj) == amin:
                break
        else:
            raise AssertionError('no region')
        flipped = aj > mj - aj
        b = 1 - bit if flipped else bit
        steps.append((j, b))
        A[j] = (mj - 1, aj - b)

def chain_value(A, steps, M):
    """Value computed exactly like the Lean checker."""
    A = list(A)
    stack = []
    for j, b in steps:
        m, a = A[j]
        div = a if b == 1 else m - a
        assert 0 < div and j < len(A) and b <= 1
        stack.append((m, div))
        A[j] = (m - 1, a - b)
    assert M >= 1 and plotD(M, A) < D * M * (M - 1)
    v = M - 1
    for m, div in reversed(stack):
        v = m * v // div
    return v
