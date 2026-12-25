"""Stage 28. Share unused horizontal lanes across a thick sheet."""
from math import isqrt
from fold import gap,split,score
from special import assign
from thick import level,side_gap,seam
from mixed import solve as previous


def orient(gaps):
    # Turn unmatched gaps into a zero followed by the remaining P's.
    pairs=assign(gaps)
    lengths=[m for m,_ in pairs]
    balance=sum(dirn for m,dirn in pairs if m>=2)
    if balance>0:
        lengths.reverse()
    # Greedily switch right assignments to free left slots.
    route=assign(lengths)
    assert len(route)==len(lengths)
    return route,balance>0


def blocks(route):
    n=1
    incoming=0
    occupied=False
    for m,d in route+[(0,0)]:
        if not m:
            n+=1
            continue
        yield n,incoming,occupied,m,d
        occupied=n==1 or (n==2 and incoming==1)
        n=1
        incoming=d
    yield n-1,incoming,occupied,0,0


def initial(route):
    # First visit the single columns of each H run, then its doubles.
    out=[]
    for n,incoming,occupied,m,d in blocks(route):
        if n<=2:
            singles=n
        elif incoming==1:
            singles=2+n%2
        else:
            singles=n%2 or (2 if occupied else 0)
        part=[1]*singles+[2]*((n-singles)//2)
        out.extend((a,0,0) for a in part[:-1])
        out.append((part[-1],m,d))
    return out


def prepare(route,w):
    from collections import deque
    q=deque(initial(route))
    out=[]
    while q:
        if len(out)%w==0 and q[0][:2]==(2,0) and len(q)>1 and q[1][1]:
            assert q[1][0]==2
            _,m,d=q[1]
            q[1]=(1,m,d)
            q.appendleft((1,0,0))
        out.append(q.popleft())
    return out


def borrow(m,i,w):
    # Use the column immediately ahead, then its right neighbor.
    # At the edge of a row the second lane is beyond the last column.
    a=level(w,i+1,1)
    u=tuple(x-y for x,y in zip(level(w,i+1,2),a))
    v=tuple(x-y for x,y in zip(a,level(w,i,1)))
    b=tuple(x+y for x,y in zip(a,v))
    return gap(m,a,a,b,u)


def matched(s,w=None):
    lead,runs,tail=split(s)
    h=s.count('H')
    if not h:
        return [(0,0,i) for i in range(lead)]
    if w is None:
        w=max(4,2+isqrt(h-1))
    if w<4:
        raise ValueError('Need width at least four')
    route,backward=orient(runs)
    if backward:
        lead,tail=tail,lead
    plan=prepare(route,w)
    walk=[(0,0,k) for k in range(-lead,0)]
    for i,(a,m,d) in enumerate(plan):
        outward=i%w==0 or ((i+1)%w and m)
        order=[0] if a==1 else [0,1] if outward else [1,0]
        walk.extend(level(w,i,j) for j in order)
        if not m:
            continue
        if (i+1)%w==0:
            walk.extend(seam(m,i,w))
        elif d==1:
            assert a==1 and plan[i+1][0]==plan[i+2][0]==1
            walk.extend(borrow(m,i,w))
        else:
            walk.extend(side_gap(m,i,order[-1],plan[i+1][0]-1,w))
    x,y,z=walk[-1]
    walk.extend((x,y,z+k+1) for k in range(tail))
    return walk[::-1] if backward else walk


def solve(s):
    return max([previous(s),matched(s)],key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
