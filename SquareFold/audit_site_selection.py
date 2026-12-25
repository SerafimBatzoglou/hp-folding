"""Check the S76 count selector independently by exhaustive independent subsets."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from reflected_sites import candidate, bound, sufficient, select
from sparse import ceiling


def value(sub):
    changes = sum((i-j)%2 for i,j in zip(sub,sub[1:]+sub[:1]))
    x = sum(i%2 for i in sub)
    return changes+min(x,len(sub)-x)


def brute(word, c):
    def choices(at, keep):
        if at>=len(word):
            c["independent subsets"] += 1
            return value(keep)
        best = choices(at+1,keep)
        if word[at]=="H":
            best = max(best,choices(at+2,keep+[at]))
        return best
    return choices(0,[])


def check(w,c,short):
    v,sites = select(w)
    assert all(w[i]=="H" for i in sites)
    assert all(j-i>1 for i,j in zip(sites,sites[1:]))
    assert v==value(sites)
    if short:
        assert v==brute(w,c)
    m = min(w[p::2].count("H") for p in (0,1))
    if not m:
        return
    hs = [i for i,z in enumerate(w) if z=="H"]
    r = sum((i-j)%2 for i,j in zip(hs,hs[1:]+hs[:1]))//2
    L = sum(len(t)//2 for t in w.split("P"))
    assert v >= 2*r+m-3*L
    yes,sub = sufficient(w)
    assert sub==sites
    k = 3*v+5*m-9
    assert yes==(k>0 and k*k>88*m*m)
    if yes:
        goal = (3*ceiling(w)+7)//8
        assert bound(sub)>=goal
        c["passes"] += 1
        if not short and "HH" in w:
            c["large HH passes"] += 1
            if 3*(2*r+m-3*L)+5*m-9<=0 or (3*(2*r+m-3*L)+5*m-9)**2<=88*m*m:
                c["selection gains"] += 1
            assert len(recount(w,candidate(w,sub)))>=goal
    c["nonzero inputs"] += 1


def main():
    c = Counter()
    for n in range(13):
        for letters in product("HP",repeat=n):
            check("".join(letters),c,True)
    print(c,flush=True)
    rng = Random(7607)
    for i in range(300):
        p = rng.uniform(.16,.94)
        w = "".join("H" if rng.random()<p else "P" for _ in range(rng.randrange(45,170)))
        check(w,c,False)
    print(c)


if __name__=="__main__":
    main()
