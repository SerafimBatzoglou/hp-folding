"""S117. A Y singleton earlier in this block permits a double-single bonus."""
from bilateral import draw
from inserts import plans as base
from spaced_gap import moves, offsets
from swing import schedule
import wide_gap


def marks(pairs,p,loc):
    n = len(loc)
    earlier = False
    for i,(x,y) in enumerate(pairs):
        if x[0]%2!=p:
            earlier = False
            continue
        if len(y)==1:
            earlier = True
            continue
        if not earlier or len(x)>1 or i+1==len(pairs):
            continue
        a,b = pairs[i+1]
        if len(a)>1 or len(b)>1 or a[0]%2!=p:
            continue
        old = pairs[i-1][1][-1]
        if loc[old]<=(old-y[0])%n-3 and loc[y[-1]]<=(y[-1]-b[0])%n-3:
            yield i


def plans(w,p):
    loc = offsets(w,1)
    for v,h,pairs in base(w,p):
        count = max(len(wide_gap.bonuses(w,pairs,p,loc)),sum(1 for _ in marks(pairs,p,loc)))
        price = h+count
        yield v+price//2-h//2,price,pairs


def candidate(word):
    _,h,ls,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                       for p in (0,1) for v,h,ls in plans(w,p)),
                      key=lambda t:t[0],default=(0,0,[],0))
    if not ls:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(ls,n,required=h-1,positioned=moves(w,short=True),joint=wide_gap.joint(w))
    walk = draw(w,steps)
    return walk[::-1] if back else walk
