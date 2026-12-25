"""Check the three run drawings, count minimization, and the integrated S107 solver."""
from collections import Counter
from itertools import groupby,product
from random import Random
from check_concentration import zmin,rows
from concentration import improve,select
import matched_edges
import swing
import unit_switch
from solve import best

C = Counter()


def check_walk(w,walk):
    assert len(w)==len(walk)==len(set(walk))
    def near(i,j):
        x,y = walk[i]
        a,b = walk[j]
        return abs(x-a)+abs(y-b)==1
    assert all(near(i,i+1) for i in range(len(w)-1))
    sites = [i for i,c in enumerate(w) if c=="H"]
    C["walks"] += 1
    v = sum(near(i,j) for i in sites for j in sites if j>i+1)
    C["contacts"] += v
    return v


def doubles(sites):
    # Consume the first two in a cluster until fewer than two remain.
    last,n = -3,0
    for i in sites:
        if i-last==2:
            last,n = -3,n+1
        else:
            last = i
    return n


def run_check(w,draw):
    sites = [i for i,c in enumerate(w) if c=="H"]
    start = next((j for j,i in enumerate(sites) if (sites[j-1]-i)%2),None)
    if start is None:
        return
    largest = [0,0]
    for c,part in groupby(sites[start:]+sites[:start],key=lambda i:i%2):
        size = sum(i-1 not in sites and i+1 not in sites for i in part)
        largest[c] = max(largest[c],size)
    C["words"] += 1
    weight,plan = swing.search(w)
    if draw:
        assert check_walk(w,swing.fold(w,plan))>=weight//2
    for parity in (0,1):
        X,Y = ([i for i in sites if i%2==p] for p in (parity,1-parity))
        x,y = doubles(X),doubles(Y)
        a,k = len(X)-x,len(Y)-2*y
        R,S = largest[parity],largest[1-parity]
        if R:
            assert weight//2>=min(2*y,2*R-x)
            C["X runs"] += 1
        if not S:
            continue
        v,plan = unit_switch.search(w,parity)
        if draw:
            assert check_walk(w,unit_switch.realize(w,plan,True))>=v
        # Solve the failure inequalities for the minimum attainable score.
        first = min(2*((a-3)//2),2*((S-k+2*y+3)//4))
        second = min(2*(a//2)-k-2,(S+len(Y)+1)//2)
        assert v>=max(first,second),(w,parity,S,v,first,second)
        C["positive double bound"] += int(first>0)
        C["positive site bound"] += int(second>0)


def parts(n,m):
    if not n:
        yield ()
    for x in range(1,min(n,m)+1):
        for tail in parts(n-x,x):
            yield (x,)+tail


def minima():
    for E,F in product(range(1,10),repeat=2):
        for e,f in product(range(1,E+1),range(1,F+1)):
            best_by_size = {}
            for x,y in product(parts(E,e),parts(F,f)):
                z = sum(min(i,j) for i in x for j in y)
                k = len(x),len(y)
                best_by_size[k] = min(z,best_by_size.get(k,z))
                C["partition pairs"] += 1
            assert zmin(E,F,e,f)==min(best_by_size.values())
            assert best_by_size=={(p,q):sum(min(i,j) for i in x for j in y)
                                  for p,x in rows(E,e) for q,y in rows(F,f)}


def integrated(rng):
    for U in range(69,157):
        if (17*U+49)//50<=max((9*U-1)//26,(34622*U-5333)//100000):
            continue
        want = (17*U+49)//50
        m,n = (U-1)//2,U//2
        for extra in ([0,2,17] if n>m else [0]):
            middle = [0]*(m-1-(m<n))+[1]*(n+extra-(m==n))
            rng.shuffle(middle)
            w = "H"
            for c in middle+[int(m==n)]:
                w += "P"*(((len(w)-c)%2)+2*rng.randrange(2))+"H"
            assert (w[::2].count("H"),w[1::2].count("H"))==(m,n+extra)
            v = check_walk(w,improve(w,[(i,0) for i in range(len(w))]))
            assert v>=want
            C["solver calls"] += 1
            if not extra:
                masked = select(w,n)
                walk = matched_edges.candidate(masked,request=(n,want))
                assert check_walk(w,walk)>=want
                C["direct requests"] += 1
            if U in (71,74) and extra==0:
                assert check_walk(w,best(w))>=want
                C["full calls"] += 1
        print(U,dict(C),flush=True)


if __name__=="__main__":
    minima()
    for n in range(1,13):
        for s in product("HP",repeat=n):
            run_check("".join(s),n<=8)
    rng = Random(107)
    for j in range(200):
        w = ""
        for c in [0,1]*rng.randrange(1,5):
            w += "P"*((len(w)-c)%2+2*rng.randrange(2))
            w += ("HPPP" if not c else "HP")*rng.randrange(1,10)
        run_check(w,j%3==0)
    print("runs",dict(C),flush=True)
    integrated(rng)
