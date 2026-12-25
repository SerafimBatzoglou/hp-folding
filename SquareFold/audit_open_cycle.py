"""S102. Arithmetic, circular clusters, accounting and physical folds."""

from itertools import combinations
from random import Random
from check_universal import verify_walk
from open_cycle import applicable, candidate, plans, units
from coupled_marks import fold


def h(v, x):
    return max(0, v-x)*max(0, v-3)


def arithmetic():
    sizes = (28,31,34,37)
    counts = []
    for m in sizes:
        U = 2*m+1
        target = (35*U+103)//104
        v = m
        count = 0
        for x in range(m//2+1):
            a = m-x
            for y in range(x,m//2+1):
                b = m-y
                for u in range(m+2*x+1):
                    p = max(0,u-2*x)
                    bonus = h(p//2,x)+h((p+1)//2,x)
                    base = m*m+2*a*b-a-b-2*u
                    v = min(v, 1+(base+bonus+2*(a+b)-1)//(2*(a+b)))
                    count += 1
        assert v >= target
        counts.append((m,count,v))
    print("m, inventories, guarantee", counts)
    # Independent elimination. Bound each direction's u by its marked
    # centers plus the omitted X sites, and minimize separately.
    tests = 0
    for m in sizes:
        t = (2*m+1)//3-1
        for a in range((m+1)//2,m+1):
            for b in range((m+1)//2,a+1):
                def cost(v):
                    return max(0, v-m+a)*max(0, v-3)-2*(v+m-a)
                allowance = 2*min(map(cost, range(a+1)))
                assert m*m+2*a*b+allowance > (2*t+1)*(a+b)
                tests += 1
    print("independent unit comparisons", tests)


def reference(sites,n,d):
    # Read the parity starting immediately after a missing site.
    start = next(i for i in range(min(sites)%2,n,2) if i not in sites)
    run = []
    result = set()
    for j in range(1,n//2+1):
        i = (start+2*d*j)%n
        if i in sites:
            run.append(i)
        else:
            while len(run)>1:
                result.add(tuple(run[-2:]))
                del run[-2:]
            if run:
                result.add(tuple(run))
                run.clear()
    return result


def words():
    # All admissible even words through length 14, including those with
    # no PP and clusters crossing the original break on both parities.
    for l in range(4,8):
        for m in range(4,l+1):
            for left in combinations(range(2,2*l,2),m-1):
                for right in combinations(range(1,2*l-1,2),m-1):
                    sites = {0,2*l-1,*left,*right}
                    yield "".join("H" if i in sites else "P" for i in range(2*l))
    rng = Random(102103)
    for m in (28,31,34,37):
        for extra in [0,1,2,4,9,m,2*m,5*m]:
            n = 2*(m+extra)
            for trial in range(1 if extra==0 else 24):
                sites = {0,n-1}
                for p in (0,1):
                    side = list(range(2-p,n-1,2))
                    if trial==0:
                        sites.update(side[:m-1])
                    else:
                        sites.update(rng.sample(side,m-1))
                yield "".join("H" if i in sites else "P" for i in range(n))


def physical():
    total = wrap = cases = walks = small = 0
    for w in words():
        n = len(w)
        m = w.count("H")//2
        assert applicable(w)==(m>=28)
        total += 1
        actual = verify_walk(w,candidate(w))
        walks += 1
        if m>=28:
            assert 104*actual>=35*(2*m+1)
        else:
            small += 1
        if 2*m==n:
            assert actual==m-1
            continue
        counts = []
        for parity in (0,1):
            S = {i for i in range(parity,n,2) if w[i]=="H"}
            for d in (1,-1):
                ref = reference(S,n,d)
                assert set(units(S,n,d))==ref
                wrap += sum(len(u)==2 and abs(u[0]-u[1])>2 for u in ref)
            counts.append(len(ref))
        a,b = sorted(counts,reverse=True)
        u = sum(w[i]==w[i-1]=="H" for i in range(n))
        p = max(0,u-2*(m-a))
        bound = m*m+2*a*b-a-b-2*u+h(p//2,m-a)+h((p+1)//2,m-a)
        rows = list(plans(w))
        assert 2*(a+b)*(max(row[0] for row in rows)-1)>=bound
        cases += len(rows)
        if n<=14:
            for val,rev,charge,pairs in rows:
                s = -1 if rev else 1
                walk = fold(w[::s],charge,pairs,joined=True)[::s]
                assert verify_walk(w,walk)>=val
                walks += 1
    print("words, small, wraps, plans, walks",total,small,wrap,cases,walks)


if __name__=="__main__":
    arithmetic()
    physical()
