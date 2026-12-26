"""Integer replay for three fixed certificates. Standard library only."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.joinpath('lean')
sys.path.insert(0, str(LEAN.joinpath('checks')))
import arithmetic as check

CASES = [(22,6,9,3668,27,162), (27,8,12,10348,48,333), (28,8,14,22147,62,443)]
ENTRY = re.compile(r'def o(\d+) : FE := .*? A := \(?(-?\d+)\)?, i := (\d+), f := (\d+),')

def manifest():
    seen = set()
    for line in (ROOT.joinpath('SHA256SUMS.txt')).read_text('utf8').splitlines():
        digest, name = line.split('  ', 1)
        path = (ROOT.joinpath(name)).resolve()
        assert ROOT in path.parents and name not in seen
        assert sha256(path.read_bytes()).hexdigest() == digest, name
        seen.add(name)
    return seen

def run(case, flip, seen):
    n,d,w,u,count,orbits = case
    family = 'A' + str(n)
    folder = LEAN.joinpath('WeightBound', family)
    order = json.loads((folder.joinpath('order.json')).read_bytes())['order']
    assert len(set(order)) == len(order) == count
    total = {i:0 for i in [0,*range(d//2,w+1)]}
    ids = set()
    for mod in order:
        assert mod.startswith('WeightBound.' + family + '.')
        name = 'lean/' + mod.replace('.', '/') + '.lean'
        assert name in seen
        s = (ROOT.joinpath(name)).read_text('utf8')
        if mod.endswith('.Final'):
            assert f'theorem ub_{n}_{d}_{w} : UpperBound {n} {d} {w} {u} :=' in s
        for j,a,i,f in ENTRY.findall(s):
            assert j not in ids
            ids.add(j)
            total[int(i)] += int(a)*int(f)
    assert ids == set(map(str,range(orbits)))
    margins = [total[0] + u*total[i] for i in total if i]
    assert max(margins) < 0
    file = ('proof' if n==28 else 'deep') + f'_{n}_{d}_{w}.json'
    cert = check.load(LEAN.joinpath('data', file))
    if flip:
        cert['blocks'][0][2][0][0] = -1
    if n == 27:
        gram = check.load(LEAN.joinpath('data/primitive_10348.json'))
        assert len(gram['blocks']) == len(cert['blocks']) == 130
        assert gram['divisor'] > 0
        cells = 0
        for b,(tag,rows,matrix) in zip(gram['blocks'],cert['blocks']):
            assert b['tag'] == tag and b['rows'] == rows
            assert all(len(v) == len(rows) for v in b['V'])
            for i,row in enumerate(matrix):
                for j,value in enumerate(row):
                    assert gram['divisor']*sum(v[i]*v[j] for v in b['V']) == value
                    cells += 1
        assert cells == 5748
        print('Gram entries checked', cells)
    result = check.verify(cert)
    assert result[:4] == [n,d,w,u]
    check.lifted.cache_clear()
    check.mark.cache_clear()
    print(f'A({n},{d},{w}) <= {u}  orbits={len(ids)}  shells={len(margins)}',
          f'blocks={result[4]}  linear={result[5]}  residual={result[-1]}', flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--force-fail',action='store_true')
    args = parser.parse_args()
    if not __debug__:
        sys.exit('Assertions must be enabled')
    try:
        seen = manifest()
        for case in CASES:
            run(case, args.force_fail, seen)
    except Exception as exc:
        print('REJECT', type(exc).__name__, str(exc), 'FloatOps=0 BAD=1 EXIT=1')
        sys.exit(1)
    print('FloatOps=0 BAD=0 EXIT=0')
