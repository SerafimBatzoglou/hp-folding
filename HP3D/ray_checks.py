"""Check infinite detour lanes for every allowed wide side, without truncating rays."""
from itertools import combinations, product
from collections import Counter
from fold import POINTS, choose, orient, route, bridge
from patterns import adj
from policy import WORDS, permits

if not __debug__:
    raise RuntimeError("Use assertions")


def delta(a,b):
    return tuple(x-y for x,y in zip(a,b))


def advance(a,u):
    return tuple(x+y for x,y in zip(a,u))


ZERO=(0,0,0)


def projections(p):
    x,y,z=p
    return x,y,z,x+y


def disjoint(left,right):
    # Separation in any projection proves disjointness. Reflection may turn
    # a vertical lane into a diagonal one, hence the x+y projection.
    p,u=left
    q,v=right
    for x,a,y,b in zip(*map(projections,(p,u,q,v))):
        if (a<=0<=b and x<y) or (b<=0<=a and y<x):
            return True
    return False


def check_ladder(p,q,pairs):
    # The two-site route fixes the entrances. The four-site route gives both
    # translations. The middle crossover for each parity translates rigidly.
    a,b=pairs[2]
    u=delta(pairs[4][1],a)
    assert adj(u,ZERO)
    c,d=advance(a,u),advance(b,u)
    assert pairs[4]==[a,c,d,b]
    assert pairs[3] in ([a,c,b],[a,d,b])
    for m,path in pairs.items():
        seq=[p]+path+[q]
        assert len(path)==m
        assert all(adj(x,y) for x,y in zip(seq,seq[1:]))
    assert pairs[5]==[a]+[advance(x,u) for x in pairs[3]]+[b]
    return [(a,u),(b,u)]


def main():
    count=Counter()
    for ph in range(4):
        upper=ph in (1,2)
        def embed(p):
            return orient(ph,p,0)

        for shape in product(range(3),repeat=5):
            word=choose(shape)
            assert permits(word,sum(int(bool(t))<<i for i,t in enumerate(shape)))
        for word in (w for group in WORDS for w in group):
            h=[embed(POINTS[c]) for c in word]
            assert len(set(h))==len(h) and all(adj(a,b) for a,b in zip(h,h[1:]))
            assert h[0]==((2 if ph%2 else 0),int(upper),0)
            assert h[-1]==((0 if ph%2 else 2),int(upper),0)
            for pattern in product(range(3),repeat=len(word)-1):
                bits=sum(int(bool(t))<<i for i,t in enumerate(pattern))
                if not permits(word,bits):
                    continue
                count['sides']+=1
                paths={m:[[embed(x) for x in block]
                          for block in route(word,[m if t==2 else t for t in pattern])]
                       for m in range(2,6)}
                obstacles=[(p,ZERO) for p in h]
                for i,t in enumerate(pattern):
                    runs={m:path[i] for m,path in paths.items()}
                    p,q=h[i:i+2]
                    if t==2:
                        lanes=check_ladder(p,q,runs)
                        count['ladders']+=1
                    elif t==1:
                        a,=runs[2]
                        assert all(r==[a] for r in runs.values())
                        assert adj(p,a) and adj(a,q)
                        lanes=[(a,ZERO)]
                    else:
                        assert all(not r for r in runs.values())
                        continue
                    for a,u in lanes:
                        assert not a[2] and not u[2]
                        assert (a[1]>=2 and u[1]>=0) if upper else (a[1]<0 and u[1]<=0)
                    obstacles.extend(lanes)
                for a,b in combinations(obstacles,2):
                    assert disjoint(a,b)
                    count['interval_tests']+=1

        # Both kinds of bridge, including their one-P common neighbor.
        p=embed(POINTS['Z'])
        q=orient((ph+1)%4,POINTS['X'],ph%2)
        assert adj(p,q)
        site,=bridge(p,q,1)
        assert adj(p,site) and adj(site,q)
        rays=check_ladder(p,q,{m:bridge(p,q,m) for m in range(2,6)})
        assert site in [a for a,u in rays]
        for a,u in rays:
            dx=1 if ph%2==0 else -1
            assert a[1] in (0,1) and u==(dx,0,0) and a[0]==p[0]+dx
        assert disjoint(*rays)
        count['bridges']+=1
    assert count['sides']==528
    print(dict(count))


if __name__=='__main__':
    main()
