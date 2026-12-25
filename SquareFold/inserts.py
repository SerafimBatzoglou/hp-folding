"""S105. Match the isolated H's between pairs of base units in opposite orientation."""
from bisect import bisect_left
from bilateral import groups,price,draw
from swing import schedule
from unit_switch import costs


def rows(word,p):
    n = len(word)+4+len(word)%2
    sites = [i for i,c in enumerate(word) if c=="H"]
    X = groups([i for i in sites if i%2==p])
    Y = groups([i for i in reversed(sites) if i%2!=p])
    reps = [sorted(g[0] for g in arm) for arm in (X,Y)]
    gaps = {g:[] for g in X+Y}
    unit = {g[0]:g for g in X+Y}
    if X and Y:
        for i in sites:
            if (i and word[i-1]=="H") or (i+1<len(word) and word[i+1]=="H"):
                continue
            # X sites go into backward Y gaps, Y sites into forward X gaps.
            k = int(i%2==p)
            r = reps[k]
            j = (bisect_left(r,i)-1+k)%len(r)
            gaps[unit[r[j]]].append(i)
        for g,values in gaps.items():
            d = 1 if g[0]%2==p else -1
            values.sort(key=lambda i:d*(i-g[0])%n)
    return X,Y,gaps


def plans(word,p):
    n = len(word)+4+len(word)%2
    X,Y,gaps = rows(word,p)
    if not X or not Y:
        return
    ring = sorted(X+Y)
    b = len(Y)
    for j in range(len(ring)):
        order = ring[j:]+ring[:j]
        xx = [g for g in order[:b] if g[0]%2==p]
        yy = [g for g in reversed(order[b:]) if g[0]%2!=p]
        assert len(xx)==len(yy)
        pairs = []

        def insert(g,t):
            h = min(len(gaps[g]),len(gaps[t]))
            pairs.extend(((u,),(v,)) for u,v in zip(gaps[g][:h],gaps[t][:h]))
            return 2*h+2*int(h>0)

        def xy(k):
            return order[k-1][0]%2==p and order[k][0]%2!=p

        w = insert(order[-1],order[0]) if xy(0) else 0
        for i,(g,t) in enumerate(zip(xx,yy)):
            last = i+1==len(xx)
            if not last or (t[0]-g[0])%n>2*(len(g)+len(t)-2):
                w += price(g,t)
                pairs.append((g,t))
            # At X|Y the two lists are at the opening of another cut.
            if not last or not xy(b):
                w += insert(g,t)
        if not pairs:
            continue
        # A single reversed pair with no base pays only one contact.
        if len(pairs)==1 and pairs[0][0][0]%2!=p:
            w -= 1
        yield w//2-costs(pairs,n),w,pairs


def candidate(word):
    n = len(word)+4+len(word)%2
    lower,w,plan = max((r for p in (0,1) for r in plans(word,p)),
                       key=lambda r:r[0],default=(0,0,[]))
    if not plan:
        return [(i,0) for i in range(len(word))]
    value,steps = schedule(plan,n,required=w-1)
    assert value-costs(plan,n)>=lower
    return draw(word,steps)
