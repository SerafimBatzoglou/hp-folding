"""Maximize actual contacts over the whole side-word library in linear time."""
from functools import cache
from fold import POINTS, STEPS, move, orient, score, split, wide, thin
from policy import WORDS, permits
from special import compact, sheet


@cache
def side_candidates(ph, flags):
    return [(word,tuple(orient(ph,POINTS[c],0) for c in word))
            for words in WORDS for word in words if permits(word, flags)]


@cache
def inside(q):
    return sum(move(p,u) in q for p in q for u in STEPS)//2


@cache
def touch(p,q):
    return sum((x+dx,y+dy,0) in p for x,y,_ in q for dx,dy in ((0,0),(1,0),(0,1)))


@cache
def layers(ph, flags, remaining):
    """Yield candidate planes, deduplicating identical actual H sets."""
    seen = set()
    out = []
    for a,p in side_candidates(ph,flags & 31):
        second = side_candidates(ph+1,(flags>>len(a)) & 31) if len(a)<remaining else [('',())]
        for b,q in second:
            geom = frozenset((p+q)[:remaining])
            if geom not in seen:
                seen.add(geom)
                out.append((geom,(a,b)))
    return out


def stack_plan(s):
    prefix,runs,tail = split(s)
    if prefix==len(s):
        return 0, []
    h = len(runs)+1
    g = sum(m>0 for m in runs)
    windows=[0]*(h+1)
    for i in range(h-1,-1,-1):
        windows[i]=((windows[i+1]<<1) & 2047) | int((tail if i==h-1 else runs[i])>0)

    # A state stores the best geometric score, predecessor plane and words used.
    entries = [[{},{}] for _ in range(h+1)]
    entries[0][0][frozenset()] = (0,None,None)
    for i in range(h):
        for parity,prev in enumerate(entries[i]):
            if not prev:
                continue
            for q,words in layers(parity*2,windows[i],min(12,h-i)):
                gain=inside(q)
                best=-1
                for p,(e,_,_) in prev.items():
                    value=e+gain+touch(p,q)
                    if value>best:
                        best,source=value,p
                entries[i+len(q)][1-parity][q]=(best,source,words)
    e,b,p=max(((rec[0],parity,q) for parity,m in enumerate(entries[h]) for q,rec in m.items()),
              key=lambda t:t[0])
    route=[]
    i=h
    while i:
        _,q,words=entries[i][b][p]
        route.extend(reversed([u for u in words if u]))
        i-=len(p)
        b,p=1-b,q
    return e-h+1+g,route[::-1]


def stack(s):
    value,plan=stack_plan(s)
    def read(gs,i,j):
        return plan[j] if j<len(plan) else 'XYZ'
    walk=wide(s,read)
    if score(s,walk)!=value:
        raise ArithmeticError('Contact count disagrees with DP')
    return walk


def best_fold(s):
    candidates = [thin(s),thin(s,1),stack(s),stack(s[::-1])[::-1]]
    candidates.extend(f(s[::direction])[::direction]
                      for direction in (1,-1) for f in (compact,sheet))
    return max(candidates,key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s = sys.argv[1]
    w = best_fold(s)
    print(score(s,w),w)
