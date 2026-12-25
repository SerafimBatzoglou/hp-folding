"""Replay the short-window refutations using signed integer inequalities.

Only reads data strings, never executes formal proof or generator code.
Indices 0..3 denote the four counters b, v, E, R. A tuple (f,i,j,u)
represents f[j]-f[i] <= u. A proof of False has no such tuple.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent / "Lean/CubicHP"
if not __debug__:
    raise RuntimeError("Run without -O to enable every test")


def large():
    # Compare against the largest possible integer number of secondaries.
    def margin(b):
        return 10*(6*(5*b//8)-3*b-53)-3*(5*b//3)-1
    assert [margin(b) for b in range(228,234)] == [9,36,0,24,51,15]
    # Each of the 24 residue classes has slope 60 per period.
    for b in range(228,252):
        assert margin(b) >= 0 and margin(b+24) == margin(b)+60


def ceilings():
    cap = []
    lengths = []
    for j in range(1, 39):
        best = 0
        for l in range(1, 229):
            upper = (3 * (5*l//3) - 6*j - 2)//10
            lower = 1
            if l >= 6:
                lower = max(1, min(6*(5*(q+2)//8)-34-3*q for q in range(l-6, l-2)))
            if lower <= upper:
                best = max(best, upper)
                lengths.append(l)
        cap.append(best)
    assert max(lengths) == 138 and cap[36:] == [2, 0]
    assert max(cap[10:]) == 50
    return cap[:11]


def rectangle(t):
    assert t >= 0
    if t < 5:
        return [(2, 2), (3, 3), (3, 4), (3, 4), (4, 5)][t]
    if t <= 17:
        return t+3, t+3
    if t <= 19:
        return t+2, 20
    return (t+28)//3+6, (t+28)//3+4


def integers(body):
    a = 0
    for c in body:
        k = 44 if c == 'p' else ord(c)-48
        assert 0 <= k < 64
        a = a*32 + k % 32
        if k < 32:
            yield a
            a = 0
    assert a == 0 and k < 32


ARITY = [(3,0),(4,2),(1,1),(1,2),(1,2),(1,1),(1,1),(2,2),(2,2),(2,2),
         (3,4),(3,4),(3,4),(3,4),(3,4),(0,3),(3,2),(3,0),(3,4)]


def initial(n, s, f, i, j):
    assert f in range(4) and max(i, j) <= n
    if i == j:
        return 0
    if f == 0:
        return 138 if i < j else j-i-(j == 0)
    if f == 1:
        return s if i < j else (-s if i == n and j == 0 else 0)
    if f == 2:
        return 690 if i < j else (-10*s if i == n and j == 0 else j-i)
    raise ValueError("no initial bound for the wide-gap counter")


def infer(n, s, op, r, args, facts):
    # Require exactly the claimed antecedents, including order and orientation.
    def at(*keys):
        assert [v[:3] for v in facts] == list(keys)
        return [v[3] for v in facts]

    if op in (0, 17):
        f, i, j = args
        assert f < 4 and max(i, j) <= n
        if op == 0:
            assert initial(n,s,f,i,j) <= r
        return f,i,j,r
    if op == 1:
        f,i,k,j = args
        assert sum(at((f,i,k),(f,k,j))) <= r
        return f,i,j,r
    if op == 16:
        f,i,j = args
        assert sum(at((f,i,j),(f,j,i))) < 0
        return None
    if op in range(2,7):
        j, = args
        assert 0 <= j <= n
        if op == 2:
            a, = at((0,j,j-1))
            assert j and r >= -(a <= -2)
            return 3,j,j-1,r
        if op == 3:
            a,b = at((2,j,0),(3,j,0))
            assert r >= 0 or 3*(5*(-r-1)//3) < -a+6*j-2*b
            return 0,j,0,r
        if op == 4:
            a,b = at((0,0,j),(3,j,0))
            assert a < 0 or r >= 3*(5*a//3)-6*j+2*b
            return 2,0,j,r
        assert j < n
        if op == 5:
            a, = at((1,0,j))
            assert r >= max(1,10*a-1)
            return 2,0,j,r
        a, = at((2,j,0))
        assert -a > 1 and 10*(-r-1) <= -a
        return 1,j,0,r
    if op == 10:
        m,i,j = args
        assert m < i < j <= n
        a,b,c,d = at((0,i,m),(0,i,j),(0,j,i),(2,j,j-1))
        y = 2 + (-d+2)//3
        assert -a >= 2 and b <= 3 and y >= b+2
        assert r >= c-(4 if y >= b+3 else 2)
        return 1,j,m,r
    # Contraposition of the pool inequality. Include the negation of the
    # proposed conclusion, then show that neither alternative can hold.
    assert op in (7,8,9,11,12,13,14)
    single = op <= 9
    if single:
        m,j = args
        i = j
    else:
        m,i,j = args
        assert i < j
    assert m < i <= j <= n and (n < 11 or i > 1)
    target = {7:(0,m,i),8:(2,i-1,j),9:(1,j,m),11:(2,i-1,j),12:(0,m,i),
              13:(1,j,m),14:(0,j,i)}[op]
    bounds = {p[:3]:p[3] for p in facts}
    f,u,v = target
    bounds[f,v,u] = -r-1
    t = max(0,bounds[1,m,j])
    if not single:
        t += 3*max(0,bounds[0,i,j])
    I,J = rectangle(t)
    assert -bounds[0,i,m] > I
    wide = 0 if single else -bounds[3,j,i]
    assert -bounds[2,j,i-1]+6*(j-i+1)+2*wide > 3*J
    return *target,r


def check(n,s,body):
    data = iter(integers(body))
    claims, used = [None], [None]
    for op in data:
        na, np = ARITY[op]
        r = next(data)-1024
        args = tuple(next(data) for _ in range(na))
        ids = [next(data) for _ in range(np)]
        assert all(0 < k < len(claims) for k in ids)
        facts = [claims[k] for k in ids]
        if op == 18:
            x,y,L,R = ids
            f,i,j = args
            assert used[x] == {x} and used[y] == {y}
            assert claims[L] is None and claims[R] is None
            assert claims[x][:3] == (f,i,j) and claims[y][:3] == (f,j,i)
            assert claims[x][3]+claims[y][3] == -1
            result = None
            deps = (used[L]-{x}) | (used[R]-{y})
        else:
            result = infer(n,s,op,r,args,facts)
            deps = {len(claims)} if op == 17 else set().union(*(used[k] for k in ids))
        claims.append(result)
        used.append(deps)
    assert len(claims) > 1 and claims[-1] is None and not used[-1]
    return len(claims)-1


def main():
    large()
    pending = {(i,s) for i,c in enumerate(ceilings(),1) for s in range(1,c+1)}
    assert len(pending) == 646
    records = 0
    for file in sorted((ROOT/"Trials").glob("Batch*.lean")):
        for n,s,body in re.findall(r'trial_proof (\d+) (\d+) "([^"]+)"', file.read_text()):
            n,s = int(n),int(s)
            pending.remove((n,s))
            records += check(n,s,body)
    assert not pending
    print(f"646 mixed trials, {records:,} proof records, no undischarged hypotheses")


if __name__ == "__main__":
    main()
