"""S126. Reversals separated by a single base pair of singletons."""
from bilateral import draw
from inserts import plans as base
from reset_gap import marks
from spaced_gap import moves, offsets
from swing import schedule
from wide_gap import eligible, joint


def junctions(pairs,p):
    return sum(pairs[i-2][0][0]%2!=p and pairs[i][0][0]%2!=p and
               pairs[i-1][0][0]%2==p and all(len(g)==1 for g in pairs[i-1])
               for i in range(3,len(pairs)))


def extra(pairs,p,loc):
    # Optimize two-match marks. A T mark clears the earlier-singleton bit.
    starts = set(eligible(pairs,p,loc))
    resets = set(marks(pairs,p,loc))
    dp = [[-1,-1] for _ in range(len(pairs)+1)]
    dp[0][0] = 0
    for i,(x,y) in enumerate(pairs):
        for ready,v in enumerate(dp[i]):
            if v<0:
                continue
            bit = int(x[0]%2==p and (ready or len(y)==1))
            dp[i+1][bit] = max(dp[i+1][bit],v)
            if i in starts:
                dp[i+2][0] = max(dp[i+2][0],v+1)
            if ready and i in resets:
                dp[i+2][1] = max(dp[i+2][1],v+1)
    return junctions(pairs,p)+max(dp[-1])


def plans(w,p):
    loc = offsets(w,1)
    for v,h,pairs in base(w,p):
        price = h+extra(pairs,p,loc)
        yield v+price//2-h//2,price,pairs


def candidate(word):
    _,h,ls,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                       for p in (0,1) for v,h,ls in plans(w,p)),
                      key=lambda t:t[0],default=(0,0,[],0))
    if not ls:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(ls,n,required=h-1,positioned=moves(w,short=True),joint=joint(w))
    walk = draw(w,steps)
    return walk[::-1] if back else walk
