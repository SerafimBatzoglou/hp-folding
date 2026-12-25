"""S78. Check widths and loss charges directly at opposing list edges."""

from collections import Counter
from itertools import combinations, product
from random import Random

from bundles import schedule
from chain import plan
from check_joined import recount
from long_changes import axis, estimate, run_data, threshold, widths
from reflected_sites import columns, counts, estimate as old
from sparse import realize


def inventory(pos):
    h = len(pos)
    turns = [i for i in range(h) if (pos[i]-pos[(i+1)%h])%2]
    flanks = {}
    for i in turns:
        for d in (-1,1):
            k = i+int(d==1)
            p = pos[k%h]%2
            span = []
            while pos[k%h]%2==p:
                span.append(pos[k%h])
                k += d
            flanks[i,p] = span
    charges = set()
    sizes = {}
    for i,j in combinations(turns,2):
        if (pos[i]-pos[j])%2==0:
            continue
        width = h
        for p in range(2):
            a,b = flanks[i,p],flanks[j,p]
            if a==b[::-1]:
                width = min(width,(len(a)+1)//2)
            else:
                width = min(width,len(a),len(b))
        sizes[i,j] = width
        for p in range(2):
            for e,f in ((i,j),(j,i)):
                a,b = flanks[e,p],flanks[f,p]
                if len(b)==width<len(a) and abs(a[width]-a[width-1])==2:
                    charges.add((e,f,p,width))
    return sizes,charges


def example(word,pos,stats,draw=False):
    (a,r,A,x,_),(m,_,B,y,_) = counts(pos)
    if m==0:
        return
    h = a+m
    rank = {i:k for k,i in enumerate(pos)}
    sizes,charges = inventory(pos)
    tally = Counter(sizes.values())
    w = widths(run_data(pos))
    assert all(tally[t]==w[t]-w[t+1] for t in range(1,h+1))
    assert len(sizes)==r*r
    budget = estimate(pos)
    prior = old(pos)
    assert budget>=prior, (pos,budget,prior)
    assert budget==2*a*m+2*h*(r-1)+A*B+(a-r-A)*(m-r-B)+2*sum(sizes.values())-len(charges)
    if 3*r<=m:
        z = x+y
        assert 2*budget>=4*a*m+4*h*(r-1)+3*r*r+2*sum(v-1 for v in sizes.values())
        if z<=r:
            assert 2*budget>=4*a*m+4*h*(r-1)+7*r*r-10*r*z+4*z*z-8*r
    mask = set(pos)
    circle = "".join("H" if i in mask else "P" for i in range(len(word)+2+len(word)%2))
    best = total = 0
    for s in range(h):
        cols = columns(pos,s)
        def edges(j):
            return rank[cols[j-1][0]],rank[cols[j][1]]
        pairs, changes, failed = axis(pos,s)
        for j,b in changes:
            assert sizes.pop(tuple(sorted(edges(j))))==b
            stats["changes"] += 1
            stats["extra rungs"] += b-1
        for lo,hi,(j,b),(k,d) in failed:
            for endpoint,adj,t,g in ((lo,lo+1,j,b),(hi,hi-1,k,d)):
                e = edges(t)
                p = cols[adj][0]%2
                side = int(cols[endpoint][0]%2!=p)
                assert abs(cols[endpoint][side]-cols[adj][side])==2
                charges.remove((e[side],e[1-side],p,g))
                stats["charges beyond first gap"] += g>1
        stats["failures"] += len(failed)
        order = [rank[i] for i,j in pairs]+[rank[j] for i,j in reversed(pairs)]
        assert len(order)==len(set(order))
        assert sum((j-i)%h for i,j in zip(order,order[1:]+order[:1]))==h
        assert all((i-j)%2 for i,j in pairs)
        b = sum((i-j)%2 for i,j in cols)
        assert len(pairs)==b+sum(k for _,k in changes)
        pay = 4*b-2+sum(2*k+2 for _,k in changes)-2*len(failed)
        for (i,j),(k,l) in zip(cols,cols[1:]):
            if (i-j)%2 and (k-l)%2 and (i-k)%2==0:
                pay -= 2-int((k-i==2)==(j-l==2))
        val = schedule(circle,pairs)[0]
        assert sum(val)>=pay, (pos,s,pairs,val,pay,failed)
        total += pay
        best = max(best,*val)
        if draw:
            for t in (0,1):
                moves = schedule(circle,pairs,trace=t)[1]
                contacts = recount(word,realize(len(word),pairs,moves))
                assert len(contacts)>=val[t]
                assert all(tuple(sorted(pair)) in contacts for pair in pairs)
                stats["walks"] += 1
        stats["axes"] += 1
    assert not sizes and total==budget+len(charges)
    if draw:
        assert plan(word,extended=True)[0]>=best
        stats["optimizer"] += 1
    stats["selections"] += 1
    stats["raised integer bound"] += (budget-1)//(2*h)>(prior-1)//(2*h)


def main():
    stats = Counter()
    for h in range(2,11):
        for gaps in product((2,3,4),repeat=h-1):
            pos = [0]
            for gap in gaps:
                pos.append(pos[-1]+gap)
            word = "H"+"".join("P"*(g-1)+"H" for g in gaps)
            example(word,pos,stats,h<=7)
    print("short",stats,flush=True)
    rng = Random(7807)
    for t in range(500):
        r = rng.randint(1,7)
        pos = [rng.randint(0,2)]
        for i in range(2*r):
            if i:
                pos.append(pos[-1]+rng.choice([3,3,5,7]))
            for _ in range(rng.choice([0,1,1,2,2,3,4,5,8])):
                pos.append(pos[-1]+rng.choice([2,2,2,4,6,8]))
        chosen = set(pos)
        word = "".join("H" if i in chosen or (t%2 and rng.randrange(9)==0)
                       else "P" for i in range(pos[-1]+1))
        example(word,pos,stats,t<160)
    print("all",stats,flush=True)
    for m in range(17,2501):
        for z in range(m//3+1):
            r = threshold(m,z)
            assert (56*r-63-14*z+32*m)**2>1920*m*m
            assert (56*(r-1)-63-14*z+32*m)**2<1920*m*m
            if z>r or 3*r>m:
                continue
            for a in (m,m+1):
                v = 4*a*m+4*(a+m)*(r-1)+7*r*r-10*r*z+4*z*z-8*r
                g = (6*m+10+3*(a>m))//8
                assert v>4*(a+m)*(g-1)
                stats["rounding"] += 1
    print(stats)


if __name__=="__main__":
    main()
