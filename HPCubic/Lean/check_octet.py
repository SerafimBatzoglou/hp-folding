"""Compare Lean octets with octet.tag and octet.draw.

Exercise the three-secondary exceptions on both sides, all threshold
transitions, the empty middle group, unit spacings and simultaneous
stretches. Score contacts only at U and V with both endpoints polar.
"""
from collections import Counter
from itertools import product
import os
import random
import subprocess

from check_spans import HERE, audit, octet


def cases():
    rng = random.Random(3988)
    for a,b,c in product((3,4,5,6,7,10), (0,1,5,6,7,10), (3,4,5,6,7,10)):
        if not octet.timed(a,b,c,True):
            continue
        for mode in ('min','min4','mixed','tight','big'):
            primary, secondary = [0], []
            for n in (a,b,c):
                def pairs():
                    if mode in ('min','min4'):
                        return 0
                    return rng.randrange(11 if mode == 'big' else 4)
                if n == 0:
                    primary.append(primary[-1]+(4 if mode == 'min4' else 2)+2*pairs())
                    continue
                secondary.append(primary[-1]+1+2*pairs())
                for _ in range(1,n):
                    secondary.append(secondary[-1]+2+2*pairs())
                exit_gap = 3 if n == 3 else 1
                primary.append(secondary[-1]+exit_gap+(0 if mode == 'tight' else 2*pairs()))
            yield (a,b,c),primary,secondary


def check(case, line):
    (a,b,c), p, s = case
    d = p[-1]
    vals = list(map(int, line.split()))
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    data = octet.tag(p,0,s,[0,a,a+b,a+b+c])
    expected = list(octet.draw(0,0,d,data,False))
    assert pts == expected, (case, next(i for i in range(d+1) if pts[i] != expected[i]))
    u, v = p[1:3]
    chosen = data[-1][:-1]
    audit(pts,[u,v],chosen,d,8,False)
    assert set(chosen) <= set(s)
    for t in (u,v):
        n = sum(abs(t-j)>1 and sum(abs(x-y) for x,y in zip(pts[t],pts[j]))==1 for j in chosen)
        assert n == 4, (case,t,n)
    return data[1][0]


def run():
    tests = list(cases())
    lines = [' '.join(map(str, (*abc,*sorted(p+s)))) for abc,p,s in tests]
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckOctet.lean'],
                            cwd=HERE, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                            input='\n'.join(lines)+'\n', text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    rows = Counter(check(c,l) for c,l in zip(tests, result.stdout.splitlines(), strict=True))
    exceptions = sum(3 in abc for abc,_,_ in tests)
    assert len(rows)==4 and exceptions
    print(f'{len(tests)} paths, {sum(p[-1]+1 for _,p,_ in tests)} sites, '
          f'{8*len(tests)} contacts, {exceptions} three-secondary exceptions, {dict(rows)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
