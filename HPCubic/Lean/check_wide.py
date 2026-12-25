"""Compare actual Lean walks to UNIT_GAP and the original WIDER code.

The score check keeps the virtual anchor, skipped secondary and final
endpoint polar on long exits. Test every adjustable interval individually,
then vary them simultaneously, including odd and even staircase tips.
"""
from collections import Counter
from itertools import accumulate, product
import os
import random
import subprocess

from check_spans import HERE, audit, unit_gap


def cases():
    rng = random.Random(199500)
    for q, x, start, switch, end in product(
            (1, 2, 3), (3, 5, 13), (3, 5, 15), (1, 3, 11), (1, 3, 5, 7, 19)):
        gaps = [start] + [2]*(q-1) + [switch] + [2]*(q+2) + [end]

        def sample(delta):
            stamps = list(accumulate(a+2*b for a,b in zip(gaps, delta, strict=True)))
            return x+stamps[-1], x, [x+t for t in stamps[:q]], [x+t for t in stamps[q:-1]]

        yield sample([0]*len(gaps))
        yield sample([rng.randrange(9) for _ in gaps])
        if x in (3, 5) and start == 3 and switch == 1 and end == 5:
            for j in range(len(gaps)):
                for extra in (1, 2, 9, 36):
                    yield sample([extra if i == j else 0 for i in range(len(gaps))])


def check(case, line):
    d, x, u, v = case
    q = len(u)
    vals = list(map(int, line.split()))
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    expected = list(unit_gap.draw(0, d, x, u, v, False))
    assert pts == expected, (case, next(i for i in range(d+1) if pts[i] != expected[i]))
    tail = d-v[-1]
    secondary = v if tail < 5 else v[1:]
    assert x-1 not in {0, x, *u, *secondary}
    audit(pts, u, [x, *secondary], d, 2*q+2, False)
    if tail < 5:
        return q, 'exit', tail
    if x == 3:
        return q, 'shallow', u[0] == 6
    return q, 'deep', v[1]-u[-1] == 3, tail == 5


def run():
    tests = list(cases())
    data = ''.join(' '.join(map(str, (d,len(u),x,*u,*v)))+'\n' for d,x,u,v in tests)
    result = subprocess.run(['lake', 'env', 'lean', '-j2', '--run', 'CheckWide.lean'],
                            cwd=HERE, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-500:]+result.stderr[-500:])
    rows = Counter(check(c, l) for c,l in zip(tests, result.stdout.splitlines(), strict=True))
    assert len(rows) == 24
    print(f'{len(tests)} paths, {sum(d+1 for d, *_ in tests)} sites, '
          f'{sum(2*len(u)+2 for _,_,u,_ in tests)} required contacts, '
          f'{len(rows)} branches, minimum {min(rows.values())} examples each')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
