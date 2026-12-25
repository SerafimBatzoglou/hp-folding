"""Variable-width rows in sequence order, folded back at the midpoint."""
from functools import cache
from fold import score,split,move,diff
from terraces import catalogue,sites,routes,touch,BAR
from two_ends import expand,reverse
from islands import solve as previous

# The i-th bit names a local site (i,1) or, from bit 5, (i-5,2).
FOUR=(0,4,132,260,388,6,134,262,390,454,12,140,268,396,908,14,142,
      270,398,462,910,974,15,143,271,399,463,911,975,1007,30,158,
      286,414,478,926,990,2014,31,159,287,415,479,927,991,1023,2015)


@cache
def library(deep=False):
    if deep:
        from deep_rows import supplement
        return library(False)+supplement()
    out=[(3,sites(m),d) for m,d in catalogue()]
    for m in FOUR:
        shape=frozenset([(x,0) for x in range(4)]+
                        [(j,1) if j<5 else (j-5,2) for j in range(11) if m>>j&1])
        out.append((4,shape,routes(shape,(3,0))))
    return out


def place(p,w,phase,z):
    x,l=p
    return (w-1-x+l if phase else x),-l,z


@cache
def extras(j,phase,deep=False):
    w,h,_=library(deep)[j]
    return tuple(q for p in h if (q:=place(p,w,phase,0)) not in BAR)


@cache
def values(phase,deep=False):
    """Row scores minus the gap bonus. Indices are current, then preceding."""
    out=[]
    for j,(w,h,_) in enumerate(library(deep)):
        q=extras(j,phase,deep)
        base=11-len(h)+touch(q,q,0)//2+sum(touch(q,BAR,d) for d in (-1,0,1))
        out.append([None if phase and w>v else base+touch(q,extras(i,1-phase,deep),1)
                    for i,(v,_,_) in enumerate(library(deep))])
    return out


@cache
def allowed(x,deep=False):
    return [(j,len(h)) for j,(_,h,d) in enumerate(library(deep)) if x%(1<<(len(h)-1)) in d]


def plan(runs,deep=False,additional=None,menu=None):
    """Maximize three times total credit minus eight per dummy H."""
    h=len(runs)+1
    end=h+11
    n=len(library(deep))
    val=[[None]*4 for _ in range(15)]
    links=[None]*end
    mask=singles=0
    for pos in range(end,-1,-1):
        mask=((mask<<1)+int(pos<h-1 and runs[pos]>0))&8191
        options=allowed(mask,deep) if menu is None else menu(mask)
        if additional:
            singles=((singles<<1)+int(pos<h-1 and runs[pos]==1))&8191
            options=options+[(j,len(points)) for j,(bits,need,points,_) in additional.items()
                             if mask%(1<<(len(points)-1))==bits and singles&need==need]
        if pos<end:
            links[pos]=bytearray([255])*(4*n)
        for p in range(4):
            # Shift the terminal reward by 88 to keep -1 for impossible states.
            best=[8*(end-pos) if pos>=h and p==2 else -1]*n
            mat=values(p%2,deep)
            for j,k in options:
                if pos+k>end:
                    continue
                later=val[(pos+k)%15][(p+1)%4][j]
                if later<0:
                    continue
                for i,b in enumerate(mat[j]):
                    if b is not None and 3*b+later>best[i]:
                        best[i]=3*b+later
                        links[pos][p*n+i]=j
            val[pos%15][p]=best
    pos=i=0
    work=[]
    while pos<h or len(work)%4!=2:
        i=links[pos][len(work)%4*n+i]
        if i==255:
            raise AssertionError('Missing route')
        k=len(library(deep)[i][1])
        x=sum(1<<t for t,g in enumerate(runs[pos:pos+k-1]) if g)
        work.append((i,x))
        pos+=k
    return work


def row(j,x,p,z,deep=False,additional=None):
    w,_,d=library(deep)[j]
    if isinstance(x,tuple):
        # A preselected local path and its detours (SWITCH).
        points,specs=x
    elif additional and j in additional and additional[j][0]==x:
        points,specs=additional[j][2:]
    else:
        points,specs=d[x]
    def f(q):
        return place(q,w,p,z)
    return [f(q) for q in points],[
        None if a is None else (f(a[0]),f(a[1]),f(a[2]),diff(f(a[3]),f((0,0))))
        for a in specs]


def join(a,b,u):
    """Climb vertically or one step left, reserving two external rays."""
    left,right=move(a,u),move(b,u)
    common=right if a[:2]!=b[:2] or min(u)<0 else left
    return common,left,right,u


def column(z,j,right):
    # The cap has a vertical pillar on each side of the top connector.
    point=(2,1,z) if right else (0,0,z)
    d=1 if right else -1
    u=(d,0,0) if j%2==0 else (0,d,0)
    return join(move(point,(0,0,-1)),point,u)


def top(t,z):
    """The top horizontal path. The pillar parity determines free rays."""
    height,b=divmod(t-4,2)
    q=height%2
    if not b:
        path=[(0,0),(1,0),(2,0),(2,1)]
        lanes=[((0,1),(0,1),(1,1),(0,1)),((2,-1),(1,-1),(2,-1),(0,-1)),
               ((3,0),(3,q-1),(3,q),(1,0))]
    elif not q:
        path=[(0,0),(1,0),(1,1),(1,2),(2,1)]
        lanes=[((1,-1),(0,-1),(1,-1),(0,-1)),((2,0),(2,-1),(2,0),(1,0)),
               ((0,2),(0,1),(0,2),(-1,0)),((2,2),(1,3),(2,2),(1,0))]
    else:
        path=[(0,0),(1,0),(2,0),(3,0),(2,1)]
        lanes=[((0,1),(0,1),(1,1),(0,1)),((2,-1),(1,-1),(2,-1),(0,-1)),
               ((3,-1),(3,-1),(4,-1),(0,-1)),((3,1),(4,0),(3,1),(1,0))]
    h=z+height
    points=[(0,0,i) for i in range(z,h)]+[(*p,h) for p in path]+[
            (2,1,i) for i in range(h-1,z-1,-1)]
    # Include the two external connections to the last complete plane.
    specs=([column(z+j,j,False) for j in range(height+1)]+
           [((*a,h),(*c,h),(*d,h),(*u,0)) for a,c,d,u in lanes]+
           [reverse(column(z+j,j,True)) for j in range(height,-1,-1)])
    return points,specs


def piece(records,inverted=False,deep=False,additional=None):
    points=[]
    specs=[]
    for t,(j,x) in enumerate(records):
        a,b=row(j,x,t%2,t,deep,additional)
        if t:
            specs.append(join(points[-1],a[0],(1 if t%2 else -1,0,0)))
        points.extend(a)
        specs.extend(b)
    if inverted:
        pivot=(2,1,len(records)-1)
        points=[diff(pivot,q) for q in points]
        specs=[None if p is None else tuple(diff(pivot,q) for q in p[:3])+
               (diff((0,0,0),p[3]),) for p in specs]
    return points,specs


def assemble(records,deep=False,additional=None):
    n=len(records)//2-1
    low,a=piece(records[:n],False,deep,additional)
    high,b=piece(records[n+2:],True,deep,additional)
    length=sum(len(library(deep)[j][1]) for j,x in records[n:n+2])
    middle,c=top(length,n)
    return low+middle+high,a+c+b


def relay(s,deep=False,additional=None):
    lead,runs,tail=split(s)
    if len(runs)<140:
        raise ValueError('Use the previous construction below 141 H')
    h=len(runs)+1
    points,specs=assemble(plan(runs,deep,additional),deep,additional)
    x,y,z=points[h-1]
    return ([(0,0,i) for i in range(-lead,0)]+expand(points[:h],specs[:h-1],runs)+
            [(x,y,z-i-1) for i in range(tail)])


def solve(s):
    best=previous(s)
    if s.count('H')>=141:
        return max([best,relay(s)],key=lambda w:score(s,w))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
