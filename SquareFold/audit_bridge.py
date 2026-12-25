"""Independent checks of the strict count inequality and all-subset optimization."""

from fractions import Fraction
from itertools import product
from random import Random

from bridge import estimate, select
from check_balance import optimal
from recover import recovery


def lower(x,y):
    a,b = max(x,y),min(x,y)
    if b<2:
        return b
    return int(Fraction(b)-Fraction(b*(b-1),2*(a-1)))+1


def legal(seq,p,free_joins=False):
    h = set(seq)
    if any(i+1 in h for i in h):
        return None
    x = sorted(i for i in h if i%2==p)
    y = sorted(h-set(x))
    if len(y)%2 or any(j-i!=2 for i,j in zip(y[::2],y[1::2])):
        return None
    components = []
    for i in x:
        if not components or i-components[-1][-1]>4:
            components.append([])
        components[-1].append(i)
    for u in components:
        q = sum(j-i==2 for i,j in zip(u,u[1:]))
        if q>1 or not free_joins and q and any(j-3 in h or j+3 in h for j in u):
            return None
    a,b = sorted((len(x),len(y)//2),reverse=True)
    score = lower(a,b)
    if free_joins and b>=2:
        score = max(b*(2*a-b+1)//(2*a)+1,
                    min(a//2,-(-b*(2*a-b+3)//(2*a+2))))
    return score,len(x)+len(y)//2,len(y)//2


def selections(n, free_joins=False):
    for p in range(2):
        values = []
        for mask in range(1<<n):
            q = legal([i for i in range(n) if (mask>>i)&1],p,free_joins)
            values.append(q if q is not None else (-1,-1,-1))
        # Max over all subsets by removing one residue at a time.
        for j in range(n):
            for mask in range(1<<n):
                if (mask>>j)&1:
                    values[mask] = max(values[mask],values[mask^(1<<j)])
        for mask,target in enumerate(values):
            w = "".join("H" if (mask>>i)&1 else "P" for i in range(n))
            units = select(w,p,free_joins=free_joins)
            sites = [i for t,v in units for i in v]
            assert sites==sorted(set(sites)) and all(w[i]=="H" for i in sites)
            assert all((t=="S" and len(v)==2 and v[1]==v[0]+2 and v[0]%2!=p)
                       or (t=="X" and len(v)==1 and v[0]%2==p) for t,v in units)
            assert legal(sites,p,free_joins)==target, (p,w,units,target)
    print(2*(1<<n),"subset maxima checked")


def main():
    count = strict = improvement = 0
    def audit(w):
        nonlocal count,strict,improvement
        a,b = w.count("X"),w.count("Y")
        k = estimate(a,b)
        assert lower(a,b)==k<=optimal(w)
        count += 1
        if a>=b+2 and b>=2:
            e = recovery(w)
            assert e*(a-1)>b*(a-b)
            strict += 1
        if a>=b>=2:
            old = (2*a*b-b*b+1+2*a-1)//(2*a)
            improvement += k>old
    for n in range(1,16):
        for w in map("".join,product("XY",repeat=n)):
            audit(w)
    rng = Random(98736)
    for j in range(500):
        v = list("X"*rng.randint(2,115)+"Y"*rng.randint(2,115))
        rng.shuffle(v)
        audit("".join(v))
    print(count,"token circles,",strict,"strict recovery bounds,",improvement,"rounded gains")
    selections(15)


if __name__=="__main__":
    main()
