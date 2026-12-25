"""Stage 29. Average a paired-row snake over translations in sequence order."""
from functools import cache
from fold import STEPS,score,split
from matched import solve as previous
from offsets import station_edges
from special import assign,sheet

W=20
SIZE=W*W
T=2*SIZE
DISTANCES=(1,2,4,6,8,10,12)


def plane():
    out=[]
    for y in range(0,W,2):
        if y%4==0:
            out.extend((x,k) for x in range(W) for k in (y,y+1))
        else:
            out.extend([(W-1,y),(W-1,y+1)])
            out.extend((x,k) for x in range(W-2,0,-1) for k in (y+1,y))
            out.extend([(0,y),(0,y+1)])
    return tuple(out)


PLANE=plane()


def point(i):
    z,k=divmod(i,SIZE)
    x,y=PLANE[SIZE-1-k if z%2 else k]
    return x,y,z


@cache
def tables():
    index={point(t):t for t in range(-T,2*T)}
    degree=[]
    forward=[]
    pairs={d:[] for d in DISTANCES}
    cut=[3*SIZE-2*W]
    for i in range(T):
        x,y,z=point(i)
        neighbors={index[x+a,y+b,z+c] for a,b,c in STEPS if (x+a,y+b,z+c) in index}
        degree.append(len(neighbors))
        forward.append(sum(j>i for j in neighbors))
        cut.append(cut[-1]+2*forward[-1]-degree[-1])
        for d in DISTANCES:
            pairs[d].append(int(i+d in neighbors))
    return degree,forward,cut[:-1],pairs


def credits(core):
    """Lower bounds on the geometric H edge count for each possible start."""
    deg,forward,cut,pairs=tables()
    counts=[0]*T
    pp={d:[0]*T for d in DISTANCES}
    n=len(core)
    for i,x in enumerate(core):
        if x=='P':
            counts[i%T]+=1
            for d in DISTANCES:
                if i+d<n and core[i+d]=='P':
                    pp[d][i%T]+=1
    rounds,rem=divmod(n,T)
    base=rounds*sum(forward)
    pref=[0]
    for b in forward*2:
        pref.append(pref[-1]+b)
    values=[base+pref[t+rem]-pref[t]-cut[(t+rem)%T] for t in range(T)]
    for block,weights,sign in [(counts,deg,-1)]+[(pp[d],pairs[d],1) for d in DISTANCES]:
        for j,v in enumerate(block):
            if v:
                for t,e in enumerate(weights[j:]+weights[:j]):
                    values[t]+=sign*v*e
    return values


def zigzag(s):
    core=s.strip('P')
    if not core:
        return [(0,0,j) for j in range(len(s))]
    t=max(enumerate(credits(core)),key=lambda p:p[1])[0]
    walk=[point(t+i) for i in range(len(core))]
    lead=s.index('H')
    tail=len(s)-lead-len(core)
    x,y,z=walk[0]
    a,b,c=walk[-1]
    return ([(x,y,z-i) for i in range(lead,0,-1)]+walk+
            [(a,b,c+i+1) for i in range(tail)])


def solve(s):
    best=previous(s)
    if s.count('H')<134:
        return best
    m=1+len(assign(split(s)[1]))
    w=max(range(2,101),key=lambda a:station_edges(m,a))
    return max([best,zigzag(s),sheet(s,width=w,balanced=True)],key=lambda v:score(s,v))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
