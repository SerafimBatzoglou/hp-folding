"""Exercise Lean's double placement on independent Python strips."""
from itertools import accumulate, product
import os
import random
import subprocess

from check_spans import HERE, audit, turn_contacts


def samples():
    rng = random.Random(398)
    for h, end, switch, n in product((4,5,6,7,12,13,42,43), (1,3,17), (1,9), range(3)):
        def gap():
            return 2 if n == 0 else 2*rng.randint(1, 4)
        u = list(accumulate(gap() for _ in range(h+2)))
        v = list(accumulate((gap() for _ in range(h+3)), initial=u[-1]+switch))
        yield h, u, v, v[-1]+end


def cases():
    for h,u,v,d in samples():
        # Invert just the standard unshifted strip. Compare every placement.
        base,_ = turn_contacts.draw(0,0,d,u,v,False,False)
        b = v[-2] if v[-1]+1 == d else v[-1]
        strip = [(y-2,-1-x,z+1) for x,y,z in base[u[1]:b+1]]
        assert strip[0] == (0,0,0) and strip[-1] == (0,0,1)
        for down, moved in product((False,True), repeat=2):
            yield h,u,v,d,down,moved,strip


def check(case, line):
    h,u,v,d,down,moved,_ = case
    vals = list(map(int, line.split()))
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    expected,credit = turn_contacts.draw(0,0,d,u,v,down,moved)
    assert pts == expected and credit == 3*h
    # Credit neither skipped H. Retain the corner only in the covalent case.
    reserved = v[-1]+1 == d
    covalent = reserved and v[0] == u[-1]+1
    use = v if covalent else v[:-1] if reserved else v[1:]
    audit(pts,u[1:],use,d,credit,down,True,moved)
    return covalent


def run():
    tests = list(cases())
    data = ''.join(' '.join(map(str,(int(a),int(b),d,h,*u,*v,*(t for p in strip for t in p))))
                   +'\n' for h,u,v,d,a,b,strip in tests)
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckDock.lean'],
                            cwd=HERE, env={**os.environ,'LEAN_NUM_THREADS':'2'},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    counts = [check(c,l) for c,l in zip(tests,result.stdout.splitlines(),strict=True)]
    print(f'{len(tests)} placements, {sum(d+1 for _,_,_,d,*_ in tests)} sites, '
          f'{sum(counts)} covalent links, {sum(3*h for h,*_ in tests)} required contacts')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
