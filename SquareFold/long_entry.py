"""S86. One extra contact per three singleton partners, with directed entries."""
from bilateral import draw
from hook_pairs import unit_options
from strip import score
from swing import schedule
from unit_switch import costs, realize, symmetric, search as unit_search


def ring_sites(word):
    """Preserve parity and tests for distances 1, 2 and 3."""
    ring = word+"P"*(4+len(word)%2)
    index = []
    start = 0
    for i,c in enumerate(ring+"H"):
        if c=="H":
            size = i-start
            keep = size if size<=3 else 3+(size-3)%2
            index.extend(range(start,start+keep))
            if i<len(ring):
                index.append(i)
            start = i+1
    return ''.join(ring[i] for i in index),index


def search(word,p):
    """Best plan in thirds. A flag forbids the first Y on its side as a single."""
    ring,index = ring_sites(word)
    n = len(ring)
    dp = [[[0]*4 for i in range(n)] for t in range(7)]
    trace = [None,None]
    for w in range(2,n+1):
        prev,row = dp[(w-1)%7],dp[w%7]
        steps = bytearray(4*n)
        trace.append(steps)
        for i in range(n):
            j = (i+w-1)%n
            for f in range(4):
                a = prev[(i+1)%n][f if i%2==p else f&2]
                b = prev[i][f if j%2==p else f&1]
                row[i][f] = max(a,b)
                steps[4*i+f] = int(a<b)
            if w%2 or ring[i]!='H' or ring[j]!='H':
                continue
            left = i%2==p
            for pair in (0,1):
                if pair and (w<4 or ring[j-2 if left else (i+2)%n]!='H'):
                    continue
                rest = w-4-2*pair
                val = 4+2*pair-3*((w==n)+(rest==-2))
                if rest>=2:
                    val += dp[rest%7][(i+(3 if left else 1+2*pair))%n][3]
                for f in range(4):
                    if not pair and f & (2 if left else 1):
                        continue
                    if val>row[i][f]:
                        row[i][f] = val
                        steps[4*i+f] = 2+pair
    i = max(range(n),key=lambda k:row[k][0])
    best = row[i][0]
    plan = []
    w,f = n,0
    while w>=2:
        j = (i+w-1)%n
        op = trace[w][4*i+f]
        if op<2:
            if (j if op else i)%2!=p:
                f &= 1 if op else 2
            i = (i+1-op)%n
            w -= 1
            continue
        if i%2==p:
            plan.append(((index[i],),(index[j],index[j-2]) if op==3 else (index[j],)))
            i = (i+3)%n
        else:
            plan.append(((index[i],index[(i+2)%n]) if op==3 else (index[i],),(index[j],)))
            i = (i+(3 if op==3 else 1))%n
        f = 3
        w -= 4+2*(op-2)
    return best,plan


def charge(plan):
    return sum(2*(len(x)+len(y)) for x,y in plan)


def fold(word,plan):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    target = charge(plan)//3
    value,steps = schedule(plan,n,choices=unit_options,required=2*target)
    walk = draw(word,steps)
    assert score(word,walk)>=value-costs(plan,n)
    return walk


def candidate(word):
    sites = [[i for i,c in enumerate(word) if c=="H" and i%2==p] for p in (0,1)]
    m,M = sorted(map(len,sites))
    if not m:
        return [(i,0) for i in range(len(word))]
    limit = (127*m+99)//100+11
    wide = m>=17 and M>=limit
    n = limit if wide else m+int(M>m)
    x,y = [h[:n] for h in sites]
    value,t = max((symmetric(word,x,y),symmetric(word,y,x)),key=lambda pair:pair[0])
    v,plan = max((search(word,p) for p in (0,1)),key=lambda pair:pair[0])
    if v//3>value:
        value = v//3
        walk = fold(word,plan)
    else:
        walk = realize(word,t,False)
    assert score(word,walk)>=value
    if wide:
        if 4*value<3*(m+1):
            value,plan = max((unit_search(word,p) for p in (0,1)),key=lambda pair:pair[0])
            walk = realize(word,plan,True)
            assert score(word,walk)>=value
        assert 4*value>=3*(m+1)
    elif m>=17:
        u = m+n+1
        assert 35*value>=12*u-63
        if m>=90:
            assert 3*value>u
    return walk
