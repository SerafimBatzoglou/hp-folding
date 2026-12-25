"""Compare Lean's assembly against the original Python algorithm and
enumerate all the actual cross contacts independently of Lean slots."""
import os
import subprocess

from check_dock import samples, turn_contacts, HERE


def cases():
    for h, a, b, d in samples():
        full, _ = turn_contacts.draw(0, 0, d, a, b, False, False)
        u, v = a[1:], b[:-1] if d == b[-1]+1 else b[1:]
        pts = [(y-2, -1-x, z+1) for x,y,z in full]
        def between(i,j):
            return pts[i:j+1]
        x = between(u[(h-1)//2], u[-(h//2)])
        y = between(v[h//2-1], v[-((h+1)//2)])
        yield h, u, v, x, y, between(u[0],v[-1])


def adj(p,q):
    return sum(abs(a-b) for a,b in zip(p,q)) == 1


def check(c, line):
    h,u,v,x,y,expected = c
    vals = list(map(int, line.split()))
    n = 3*len(expected)
    assert len(vals) == n + 2*(3*h-2)
    pts = list(zip(*(iter(vals[:n]),)*3))
    pairs = list(zip(*(iter(vals[n:]),)*2))
    assert pts == expected and len(set(pts)) == len(pts)
    assert all(adj(p,q) for p,q in zip(pts, pts[1:]))
    assert all(a >= 0 and b >= -1 and a+b >= 0 and -1 <= a-b <= 2 and
               (a or b or z <= 1) for a,b,z in pts)
    hits = {(i,j) for i in u for j in v if adj(pts[i-u[0]],pts[j-u[0]])}
    assert set(pairs) <= hits and len(set(pairs)) == 3*h-2
    assert pairs[3] == (u[-1],v[0])
    fee = v[0] == u[-1]+1
    assert sum(j == i+1 for i,j in pairs) == fee
    extra = {(i,j) for i,j in hits-set(pairs)
             if u[(h-1)//2] <= i < u[(h-1)//2]+len(x)
             and v[h//2-1] <= j < v[h//2-1]+len(y)
             and (i == u[(h-1)//2+1] or j in v[h//2:h//2+3])}
    assert len(extra) >= 2 and all(i+1 < j for i,j in extra)
    return fee


def run():
    tests = list(cases())
    data = ''.join(' '.join(map(str,(h,len(x),*u,*v,*(t for p in x+y for t in p))))
                   +'\n' for h,u,v,x,y,_ in tests)
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckStrip.lean'],
                            cwd=HERE, env={**os.environ,'LEAN_NUM_THREADS':'2'},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    fees = [check(c,l) for c,l in zip(tests,result.stdout.splitlines(),strict=True)]
    print(f'{len(tests)} strips, {sum(len(c[-1]) for c in tests)} sites, '
          f'{sum(fees)} covalent links, {sum(3*c[0]-2 for c in tests)} track pairs')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
