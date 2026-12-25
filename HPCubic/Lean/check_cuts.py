"""Cross-check Lean's circular cut functional including unequal counts,
wraps, negative dummies, tied maxima and the full nine-contact tag."""
from itertools import product
import os
import random
import subprocess

from check_optimizer import HERE
import cyclic


def cases():
    rng = random.Random(199500)
    for n in range(2,10):
        for colors in product(range(2),repeat=n):
            if len(set(colors)) < 2:
                continue
            yield [(o,0,0) for o in colors]
            data = []
            for o in colors:
                d = rng.randrange(4)==0
                data.append((o,int(d),0 if d else rng.randrange(10)))
            yield data


def check(data,line):
    n = len(data)
    q = sum(o for o,_,_ in data)
    vals = list(map(int,line.split()))
    assert len(vals)==3*n
    pts = list(zip(*(iter(vals),)*3))
    ids = [2*i+o for i,(o,_,_) in enumerate(data)]
    extra = {t for t,(_,d,_) in zip(ids,data) if d}
    tags = {t:('raised',(b,)) for t,(_,_,b) in zip(ids,data) if b}
    optimum = cyclic.cut(ids,tags,extra)
    weights = [3-6*d+2*b for _,d,b in data]
    scores = []
    for j,(a,b,v) in enumerate(pts):
        rotated = list(range(j,n))+list(range(j))
        inside = [i for i in rotated[:q] if ids[i]%2==0]
        outside = [i for i in rotated[q:] if ids[i]%2==1]
        assert a==len(inside)==len(outside)==b
        assert v==sum(weights[i] for i in inside+outside)
        scores.append(v)
    assert (max(scores),scores.index(max(scores)),q)==optimum
    assert sum(scores)==sum((q if t%2==0 else n-q)*x for t,x in zip(ids,weights))
    return sum(v<0 for v in scores)


def run():
    tests = list(cases())
    lines = ''.join(' '.join(str(t) for slot in data for t in slot)+'\n' for data in tests)
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckCuts.lean'],
                            cwd=HERE, env={**os.environ,'LEAN_NUM_THREADS':'2'},
                            input=lines,text=True,capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    neg = sum(check(c,l) for c,l in zip(tests,result.stdout.splitlines(),strict=True))
    assert neg
    print(f'{len(tests)} merged lists, {sum(map(len,tests))} cuts, {neg} negative credits')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
