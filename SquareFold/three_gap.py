"""S112. Isolated H's three steps into a gap before a double."""
from bilateral import draw
from inserts import plans as original
from hook_pairs import options
from strip import path, link, switch
from swing import schedule


def routes(f,d,e,r,kind):
    """Previous horizontal ends at (0,0),(1,0) or vertical at (0,0),(0,1)."""
    assert d>=4 and e>=6 and d%2==e%2==0 and r==2
    if kind=="three/flat":
        assert f<4
        t = e//2
        x = switch(d-1,3).left+[(1,3)]
        y = path((1,0),(1,2),(2,2),(2,1),(t,1),(t,2),(3,2),(3,3),(2,3))
    elif f==4:
        t = (e-4)//2
        x = path((0,0),(-d//2,0),(-d//2,1),(-2,1),(-2,2))
        y = path((0,1),(-1,1),(-1,2),(t,2),(t,3),(-2,3))
    else:
        assert f<4
        t = (e-2)//2
        x = link(d,4,0).left
        y = path((1,0),(1,3),(t,3),(t,4),(1,4),(1,5),(0,5))
    return x,y


def special(f,d,e,r):
    if d>=4 and d%2==0 and e>=6 and e%2==0 and r==2:
        yield 4,"three/up",3
        if f<4:
            yield 0,"three/flat",3


def moves(w):
    n = len(w)+4+len(w)%2
    def positioned(f,d,e,r,s,i,j):
        yield from options(f,d,e,r,side=True)
        h = (j-3*s)%n
        if h<len(w) and w[h]=="H":
            yield from special(f,d,e,r)
    return positioned


def bonuses(w,n,p,pairs):
    for i in range(1,len(pairs)):
        (a,b),(c,d) = pairs[i-1:i+1]
        if a[0]%2!=p or c[0]%2!=p or len(c)!=1 or len(d)!=2:
            continue
        if i+1<len(pairs):
            x = pairs[i+1][0][0]
            if x%2!=p or (x-c[0])%n<4:
                continue
        h = (b[-1]-3)%n
        if (c[0]-a[-1])%n>=4 and (b[-1]-d[0])%n>=6 and h<len(w) and w[h]=="H":
            yield i


def plans(w,p):
    n = len(w)+4+len(w)%2
    for v,h,pairs in original(w,p):
        t = h+sum(1 for _ in bonuses(w,n,p,pairs))
        yield v+t//2-h//2,t,pairs


def candidate(word):
    v,h,pairs,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                         for p in (0,1) for v,h,ls in plans(w,p)),
                         key=lambda r:r[0],default=(0,0,[],0))
    if not pairs:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(pairs,n,required=h-1,positioned=moves(w))
    path0 = draw(w,steps)
    return path0[::-1] if back else path0
