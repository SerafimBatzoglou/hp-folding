"""Stage 32. Plan both directions of the same matched station sequence."""
from collections import deque
from math import isqrt
from fold import score,split
from matched import blocks,borrow
from reserve import solve as previous
from special import assign
from thick import level,seam,side_gap


def columns(lengths):
    """A record contains height, outgoing P count, lane assignment, and fusion bit."""
    pairs=assign(lengths)
    assert len(pairs)==len(lengths)
    runs=list(blocks(pairs))
    out=[]
    busy=True
    fused=0
    hidden=0
    for i,(n,_,_,m,_) in enumerate(runs):
        j=runs[i+1][0] if m else 0
        if n==1 and not busy and not fused and (j>=4 and j%2==0 or m>=2 and j>=3):
            # Retain this station on the detour between two other runs.
            a,b,_,f=out[-1]
            out[-1]=(a,b+1+m,-1,f)
            hidden+=1
            busy=False
            continue
        incoming=bool(out and out[-1][2]==1)
        if n==2 and not busy and not fused and m==1 and j in (1,2):
            out.append((2,m,0,True))
            fused=True
        else:
            if n<=2:
                singles=n
            elif incoming:
                singles=2+n%2
            else:
                singles=n%2 or (2 if busy else 0)
            part=[1]*singles+[2]*((n-singles)//2)
            out.extend((a,0,0,False) for a in part[:-1])
            busy_after=n==1 or (n==2 and incoming)
            direction=(1 if busy_after else -1) if m>=2 else 0
            out.append((part[-1],m,direction,False))
            fused=False
        busy=n==1 or (n==2 and incoming)
    return out,hidden


def prepare(plan,w):
    q=deque(plan)
    out=[]
    while q:
        if len(out)%w==0:
            if q[0][3]:
                # An outer-first pair cannot start a row.
                q[0]=(1,1,0,False)
                q.appendleft((1,0,0,False))
            elif q[0][:2]==(2,0) and len(q)>1 and q[1][1]:
                assert q[1][0]==2 and not q[1][3]
                _,m,d,_=q[1]
                q[1]=(1,m,d,False)
                q.appendleft((1,0,0,False))
        out.append(q.popleft())
    return out


def build(lead,plan,tail,w):
    seq=prepare(plan,w)
    walk=[(0,0,k) for k in range(-lead,0)]
    for i,(height,m,d,fused) in enumerate(seq):
        outward=not fused and (i%w==0 or ((i+1)%w and m))
        order=[0] if height==1 else [0,1] if outward else [1,0]
        walk.extend(level(w,i,j) for j in order)
        if not m:
            continue
        if (i+1)%w==0:
            walk.extend(seam(m,i,w))
        elif d==1:
            assert height==1 and seq[i+1][0]==seq[i+2][0]==1
            walk.extend(borrow(m,i,w))
        else:
            if fused:
                assert m==1 and seq[i+1][0]==1
            walk.extend(side_gap(m,i,order[-1],seq[i+1][0]-1,w))
    x,y,z=walk[-1]
    walk.extend((x,y,z+k+1) for k in range(tail))
    return walk


def candidates(s,w=None):
    head,gaps,tail=split(s)
    h=s.count('H')
    if not h:
        return [[(0,0,k) for k in range(head)]]
    if w is None:
        w=max(4,isqrt(h-1)+2)
    if w<4:
        raise ValueError('Need width at least four')
    lengths=[m for m,_ in assign(gaps)]
    return [build(head,columns(lengths)[0],tail,w),
            build(tail,columns(lengths[::-1])[0],head,w)[::-1]]


def solve(s):
    return max([previous(s)]+candidates(s),key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
