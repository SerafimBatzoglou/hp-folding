"""Station sheets and offset-averaged dense snakes. See OFFSETS.md."""
from functools import cache
from fold import STEPS,split,score
from special import sheet,assign
from corners import solve as previous

WIDTH=16
PERIOD=2*WIDTH**2


def point(t):
    z,j=divmod(t,WIDTH**2)
    if z%2:
        j=WIDTH**2-1-j
    y,x=divmod(j,WIDTH)
    return (x if y%2==0 else WIDTH-1-x),y,z


@cache
def counts():
    """Cylinder degree, forward edges and edges crossing the cut just before t."""
    index={point(t):t for t in range(-PERIOD,2*PERIOD)}
    deg=[]
    forward=[]
    cut=[3*WIDTH**2-2*WIDTH]
    for t in range(PERIOD):
        x,y,z=point(t)
        adj=[index[x+a,y+b,z+c] for a,b,c in STEPS if (x+a,y+b,z+c) in index]
        deg.append(len(adj))
        forward.append(sum(u>t for u in adj))
        cut.append(cut[-1]+2*forward[-1]-deg[-1])
    return deg,forward,cut[:-1]


def credits(core):
    """One certified lower bound on geometric H-H edges per starting offset."""
    degree,forward,cut=counts()
    n=len(core)
    polar=[0]*PERIOD
    for i,c in enumerate(core):
        if c=='P':
            polar[i%PERIOD]+=1
    consecutive=core.count('P')-core.count('HP')
    base,rem=divmod(n,PERIOD)
    common=base*sum(forward)+consecutive
    pref=[0]
    for x in forward*2:
        pref.append(pref[-1]+x)
    penalties=[(i,k) for i,k in enumerate(polar) if k]
    for t in range(PERIOD):
        missing=sum(k*degree[(t+i)%PERIOD] for i,k in penalties)
        yield common+pref[t+rem]-pref[t]-cut[(t+rem)%PERIOD]-missing


def offset_walk(s):
    core=s.strip('P')
    if not core:
        return [(0,0,i) for i in range(len(s))]
    lead=s.index('H')
    tail=len(s)-len(core)-lead
    t=max(enumerate(credits(core)),key=lambda z:z[1])[0]
    w=[point(t+i) for i in range(len(core))]
    x,y,z=w[0]
    a,b,c=w[-1]
    return ([(x,y,z-i) for i in range(lead,0,-1)]+w+
            [(a,b,c+i) for i in range(1,tail+1)])


def station_edges(m,w):
    k,t=divmod(m,2*w)
    if k==0:
        return 0
    return k*(9*w-5)-5*w+2+max(0,9*(t//2)-5)+t%2


def best_sheet(s):
    lead,runs,_=split(s)
    if lead==len(s):
        return [(0,0,i) for i in range(lead)]
    m=len(assign(runs))+1
    w=max(range(2,65),key=lambda u:station_edges(m,u))
    return sheet(s,width=w,balanced=True)


def solve(s):
    return max([previous(s),best_sheet(s),offset_walk(s)],key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
