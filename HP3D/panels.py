"""A compact cross section with exposed edges for multiple polar gaps."""
from functools import cache
from fold import gap,split,score
from run_tiles import solve as previous

STEPS=((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1))
LEFT=(-1,0)
RIGHT=(1,0)
UP=(0,1)
DOWN=(0,-1)


def points(n):
    if n not in (18,21):
        raise ValueError(n)
    return [(x,y) for x in range(4+(n==21)) for y in range(5) if 1<=x+y<=6]


def adjacent(p,q):
    return (q[0]-p[0],q[1]-p[1]) in STEPS


@cache
def lanes(n):
    """Keys are ordered pairs of endpoints. Values are (one, a, b, step)."""
    out={}
    def add(p,q,a,b,u):
        one=a if adjacent(a,q) else b
        out[p,q]=(one,a,b,u)
        out[q,p]=(one,b,a,u)
    for y in (1,2):
        add((0,y),(0,y+1),(-1,2),(-1,3),LEFT)
    add((0,1),(1,0),(0,0),(1,-1),LEFT)
    for x in (0,1):
        add((x,4),(x+1,4),(x,5),(x+1,5),UP)
    for x in range(1,3+(n==21)):
        add((x,0),(x+1,0),(x,-1),(x+1,-1),DOWN)
    for x in range(2,3+(n==21)):
        add((x,6-x),(x+1,5-x),(x+1,6-x),(x+2,5-x),RIGHT)
    x=3+(n==21)
    for y in range(6-x):
        add((x,y),(x,y+1),(x+1,y),(x+1,y+1),RIGHT)
    return out


@cache
def library(n):
    """One path per realizable exposed-edge mask, found by finite DFS."""
    return enumerate_paths(points(n),0,3,lanes(n))


def enumerate_paths(s,start,end,routes):
    n=len(s)
    nb=[sum(1<<j for j,q in enumerate(s) if adjacent(p,q)) for p in s]
    exposed=[[int((p,q) in routes) for q in s] for p in s]
    out={}
    def visit(i,rem,w,path):
        if not rem:
            if i==end:
                out[w]=path
            return
        if i==end or (not (nb[end]&rem) and rem!=1<<end):
            return
        # Reject disconnected remaining sets periodically to speed up search.
        if len(path)%4==1:
            seen=0
            fringe=rem&-rem
            while fringe:
                bit=fringe&-fringe
                seen|=bit
                fringe=(fringe|nb[bit.bit_length()-1])&rem&~seen
            if seen!=rem:
                return
        avail=nb[i]&rem
        while avail:
            bit=avail&-avail
            j=bit.bit_length()-1
            visit(j,rem-bit,w+(exposed[i][j]<<(len(path)-1)),path+(s[j],))
            avail-=bit
    visit(start,((1<<n)-1)^(1<<start),0,(s[start],))
    return out


@cache
def lookup(n,x,rev):
    if rev:
        x=sum(((x>>i)&1)<<(n-2-i) for i in range(n-1))
    for w,path in library(n).items():
        if w&x==x:
            return path[::-1] if rev else path
    return None


def spaced(runs,distance=4):
    prev=-distance
    for i,m in enumerate(runs):
        if m:
            if i-prev<distance:
                return False
            prev=i
    return True


def panels(s):
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(lead)]
    h=len(runs)+1
    w=[(0,1,i) for i in range(-lead,0)]
    first=z=0
    while first<h:
        for n in (21,18):
            mask=sum(1<<i for i,m in enumerate(runs[first:first+n-1]) if m)
            path=lookup(n,mask,z%2)
            if path:
                break
        else:
            raise ValueError('Unsupported panel pattern')
        for j,(x,y) in enumerate(path[:h-first]):
            i=first+j
            if i and runs[i-1]:
                if j==0:
                    spec=((-1,y,z),(-1,y,z-1),(-1,y,z),(-1,0,0))
                else:
                    one,a,b,u=lanes(n)[path[j-1],path[j]]
                    spec=((*one,z),(*a,z),(*b,z),(*u,0))
                w.extend(gap(runs[i-1],*spec))
            w.append((x,y,z))
        first+=n
        z+=1
    x,y,z=w[-1]
    w.extend((x,y,z+i+1) for i in range(tail))
    # Outside the spacing theorem, consecutive exposed edges can reserve
    # the same polar site. Reject that candidate before it reaches scoring.
    if len(set(w))!=len(w):
        raise ValueError('Intersecting panel detours')
    return w


def solve(s):
    w=previous(s)
    try:
        candidate=panels(s)
    except ValueError:
        if spaced(split(s)[1]):
            raise
        return w
    return max([w,candidate],key=lambda t:score(s,t))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
