"""Replay the formal extra single and score using only genuine H's.

Hit every exceptional row three times. Exercise multiple competing short gaps,
every height at both short exits, and late starts with a polar first level.
"""
from collections import Counter
from itertools import accumulate, product
import os
import random
import subprocess

from check_spans import HERE, audit, five


def cases():
    rng = random.Random(500199)
    for q in range(2,29):
        for k,mode in product(range(max(3,q)),('base','long','ties')):
            def even():
                return 4 if mode == 'base' else 4+2*rng.randrange(6)
            du = [2 if j == k or (j < k and mode == 'ties' and k < q) else even()
                  for j in range(1,q)]
            u = list(accumulate(du,initial=2))
            dv = [2 if mode == 'base' else even() for _ in range(q+2)]
            if q == 2:
                dv[1] = 2 if k == 2 else even()
            v = list(accumulate(dv,initial=u[-1]+(1 if mode != 'long' else 7)))
            yield v[-1]+(5 if mode == 'base' else 11), u, v, k

        for x, switch, tail in product((2,4,12),(1,5),(1,3,5,13)):
            if x == 2 and tail >= 5:
                continue
            def even():
                return 2 if switch == 1 else 2*rng.randint(1,5)
            u = list(accumulate((even() for _ in range(q-1)),initial=x))
            v = list(accumulate((even() for _ in range(q+2)),initial=u[-1]+switch))
            yield v[-1]+tail,u,v,None


def check(case, line):
    d,u,v,k = case
    q = len(u)
    row,*vals = map(int,line.split())
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    if k is not None:
        assert k == row, (case,row)
    expected = list(five.draw(0,d,u,v,False))
    assert pts == expected, (case,next(i for i in range(d+1) if pts[i] != expected[i]))
    # v[0] can be polar too. For a late start, time two is left polar.
    audit(pts,u,v[1:],d,2*q+1,False)
    if k is not None:
        return (q,k)
    if d-v[-1] == 1:
        return 'corner'
    return 'spare' if u[0] > 2 else 'third-last'


def run():
    tests = list(cases())
    data = ''.join(' '.join(map(str,(d,len(u),*u,*v)))+'\n' for d,u,v,_ in tests)
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckExtra.lean'],
                            cwd=HERE, env={**os.environ,'LEAN_NUM_THREADS':'2'},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    counts = Counter(check(c,l) for c,l in zip(tests,result.stdout.splitlines(),strict=True))
    rows = [counts[k] for k in counts if isinstance(k,tuple)]
    assert len(rows) == 406 and min(rows) == 3
    print(f'{len(tests)} paths, {sum(d+1 for d,*_ in tests)} sites, '
          f'{sum(2*len(u)+1 for _,u,_,_ in tests)} required contacts, '
          f'{len(rows)} rows, {[(k,x) for k,x in counts.items() if isinstance(k,str)]}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
