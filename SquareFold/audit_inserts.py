"""S105. Recount by H runs, test every cut and audit literal walks from the scheduler."""
from collections import Counter
from itertools import product,groupby
from random import Random

from inserts import plans
from bilateral import draw
from swing import schedule

stats = Counter()


def inventory(w):
    h = [i for i,c in enumerate(w) if c=='H']
    if not h or all(i%2==h[0]%2 for i in h):
        return 0,0,0,0
    first = next(t for t,i in enumerate(h) if (i-h[t-1])%2)
    r = [[],[]]
    for p,vals in groupby(h[first:]+h[:first],lambda i:i%2):
        n = sum(i-1 not in h and i+1 not in h for i in vals)
        if n:
            r[p].append(n)
    z = sum(min(x,y) for x in r[0] for y in r[1])
    extra = 2*(z+len(r[0])*len(r[1]))
    units = []
    for p in (0,1):
        last = -10
        c = 0
        for i in h:
            if i%2==p and i-last>=4:
                c += 1
                last = i
        units.append(c)
    u = sum(y-x==1 for x,y in zip(h,h[1:]))
    base = w[::2].count("H")*w[1::2].count("H")+2*units[0]*units[1]
    return sum(units),extra,base,u


def literal(w,n,ls,cost,required):
    value,steps = schedule(ls,n,required=required)
    walk = draw(w,steps)
    assert len(walk)==len(w)==len(set(walk))
    def adjacent(i,j):
        return sum(abs(u-v) for u,v in zip(walk[i],walk[j]))==1
    assert all(adjacent(i,i+1) for i in range(len(w)-1))
    # Generate every claimed pair by move type, including possible cap edges.
    claims = set()

    def add(i,j):
        edge = tuple(sorted((i,j)))
        assert w[i]==w[j]=='H' and edge not in claims and adjacent(i,j)
        claims.add(edge)

    prev = None
    for s,x,y,z,kind,out in steps:
        if prev:
            i,j = prev if s==1 else prev[::-1]
            if kind=="square":
                add(i,x)
                add(j,y)
            if kind in ("right","share"):
                add(x,j)
            if kind=="left":
                add(i,y)
            stats["switches"] += (x-i)%2
        add(j if kind=="side" else x,y)
        if z!=y:
            add(x,z)
        prev = (x,z) if s==1 else (z,x)
    assert len(claims)==value
    counted = sum(j-i>1 for i,j in claims)
    assert counted>=value-cost
    stats["walks"] += 1
    stats["scored edges"] += counted
    stats["covalent edges"] += value-counted


def audit(w,all_walks):
    stats["words"] += 1
    n = len(w)+4+len(w)%2
    cuts,bonus,base,u = inventory(w)
    for p in (0,1):
        aug = cap = regular = 0
        for lb,weight,plan in plans(w,p):
            stats["lists"] += 1
            left = [i for a,b in plan for i in a]
            right = [i for a,b in plan for i in b]
            both = left+right[::-1]
            assert all(w[t]=='H' for t in both)
            assert len(set(both))==len(both)
            assert sum((j-i)%n for i,j in zip(both,both[1:]+both[:1]))==n
            for side in (left,right):
                assert all(abs(i-j)>1 for i,j in zip(side,side[1:]))
            cost = int((left[0]-right[0])%n==1)+int((right[-1]-left[-1])%n==1)
            cap += cost
            assert lb==weight//2-cost
            normal = True
            x = y = 0
            for a,b in plan:
                assert a[0]%2!=b[0]%2
                if a[0]%2==p:
                    x += 2+len(a)*len(b)
                    normal = True
                else:
                    assert len(a)==len(b)==1
                    y += 2+2*normal
                    normal = False
            aug += y
            regular += x
            assert weight==x+y-int(x==0 and len(plan)==1)
            if all_walks or y and stats["lists"]%23==0:
                literal(w,n,plan,cost,weight-1)
        assert aug==bonus,(w,p,aug,bonus)
        assert regular-2*cap>=base-2*u,(w,p,regular,cap,base,u)
        stats["overlap weight"] += base-regular


def main():
    for n in range(13):
        for seq in product("HP",repeat=n):
            audit("".join(seq),n<=9)
    print(dict(stats),flush=True)
    rng = Random(105)
    for i in range(1200):
        seq = ["H"]
        for j in range(rng.randrange(3,65)):
            seq.append("P"*rng.choice([0,1,2,3,4,5,50] if i%3 else [0,0,0,1,2]))
            seq.append("H")
        audit("".join(seq),i<50)
    print(dict(stats))


if __name__=="__main__":
    main()
