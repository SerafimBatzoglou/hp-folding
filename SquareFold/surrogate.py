"""A duplicate partner, interval stabbing and a geometric extra contact."""

from itertools import groupby

from bridge import estimate
from capacity import match_tokens
from carry import draw, select
from strip import score


def guarantee(a,b):
    """Count bound for a=twice the number of centers, b=number of partners."""
    base = estimate(a,b)
    k = estimate(a,b+1)
    if k<=base or not b or k<3:
        return base
    if k%2 or estimate(a-a//k,b+1)>=k:
        return k
    return base


def separate(h,p,k):
    """Cut at a partner. Stab every interval with k/2 centers and few partners.

    Return an immediate plan instead if an interval has another center.
    """
    assert k%2==0 and k>=4
    t = k//2
    xx = [i for i,z in enumerate(h) if z%2==p]
    b = len(h)-len(xx)
    assert h[0]%2!=p
    limit = b-k+1
    # Any surplus witness can be shortened to t+1 consecutive centers.
    for i,j in zip(xx,xx[t:]):
        if j-i-t<=limit:
            xs = [z for z in h[i:j+1] if z%2==p]
            ys = [z for z in reversed(h[j+1:]+h[:i]) if z%2!=p][:k-1]
            return None,[(True,xs,ys)]
    hits = set()
    last = -1
    for i,j in zip(xx,xx[t-1:]):
        if i>last and j-i+1-t<=limit:
            hits.add(h[j])
            last = j
    assert len(hits)<=len(xx)//t
    return hits,None


def blocks(pairs,p):
    """Separate ordered lists by arm. Restore each physical site just once."""
    out = []
    for left,part in groupby(pairs,key=lambda edge:edge[0]%2==p):
        a,b = zip(*part)
        xs,ys = (a,b) if left else (b,a)
        out.append((left,list(dict.fromkeys(xs)),list(dict.fromkeys(ys))))
    return out


def assign(data,focus=None,tail=0):
    plan = []
    extra = None
    for j,(left,xs,ys) in enumerate(data):
        singles = tail if j==focus else len(ys)%2
        n = (len(ys)-singles)//2
        assert 2*n+singles==len(ys) and n>=0 and n+singles<=len(xs)
        plan.extend((left,xs[i],ys[2*i:2*i+2]) for i in range(n))
        if j==focus:
            extra = len(plan)
        plan.extend((left,xs[n+i],[ys[2*n+i]]) for i in range(singles))
    return plan,extra


def plan_for(data,k):
    """Convert the k matched pairs to ordinary groups or a single bonus."""
    real = sum(len(ys) for _,_,ys in data)
    if real==k:
        return assign(data)
    assert real==k-1
    # There is a spare center in any block of even size that lost a Y.
    for j,(_,xs,ys) in enumerate(data):
        if len(ys)%2==0 and 2*len(xs)>len(ys):
            return assign(data,j,2)
    if len(data)==1:
        return assign(data,0,3)
    j = next(i for i,(_,_,ys) in enumerate(data) if len(ys)%2)
    if j==len(data)-1:
        data = [(not left,xs[::-1],ys[::-1]) for left,xs,ys in reversed(data)]
        j = 0
    return assign(data,j,1)


def prepare(h,p,k):
    """Return a plan with k guaranteed contacts and its optional bonus index."""
    cut = next(i for i,z in enumerate(h) if z%2!=p)
    h = h[cut:]+h[:cut]
    hits = set()
    if k%2==0:
        hits,arc = separate(h,p,k)
        if arc is not None:
            return assign(arc,0,3)
    tokens = [h[0]]+[z for z in h for _ in range(1+int(z%2==p and z not in hits))]
    pairs = match_tokens(tokens)
    assert len(pairs)>=k
    return plan_for(blocks(pairs[:k],p),k)


def candidate(word):
    best = None
    for p in (0,1):
        h = select(word,p,guarantee)
        x = sum(z%2==p for z in h)
        b = len(h)-x
        k = guarantee(2*x,b)
        if k<=estimate(2*x,b):
            continue  # The ordinary selection already guarantees this score.
        plan,extra = prepare(h,p,k)
        v,claims,_ = draw(word,plan,extra=extra)
        assert len(claims)>=k
        if best is None or score(word,v)>score(word,best):
            best = v
    return best
