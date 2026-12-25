"""S114. Extra contacts from a site inside an arbitrary even Y gap."""
from bilateral import draw
from hook_pairs import hooked_arm
from inserts import plans as base
from strip import link, mirror, path
from swing import schedule
import three_gap


def routes(f,d,e,r,kind):
    _,form,value = kind.split("/")
    z = int(value)
    assert f<=4 and d>=4 and d%2==e%2==0 and r in (0,2)
    assert d>=6 or f<4 and form!='flat'
    assert z%2 and 3<=z<=e-3
    if form=="flat":
        assert f<4 and r==2
        if z==3:
            return three_gap.routes(f,d,e,r,"three/flat")
        x = link(d-2,4,0).left+[(0,5),(1,5)]
        t = 1+(z-5)//2
        b = (e-z+3)//2
        y = path((1,0),(1,1),(t,1),(t,2),(1,2),(1,4),(2,4),
                 (2,3),(b,3),(b,4),(3,4),(3,5),(2,5))
        return x,y

    assert form==("up" if r else "single")
    turn = bool(r or f==4 or not f&2)
    y = mirror(hooked_arm(e,z,backward=turn))
    if f==4:
        a = (d-4)//2
        x = path((0,0),(-a,0),(-a,1),(-1,1),(-1,5))
        y = [(u-1,v+1) for u,v in y]
    else:
        x = link(d,4,0).left
    if r:
        i,j = y[-1]
        y += [(i,j+1),(i-1,j+1)]
    return x,y


def special(f,d,e,r,z,short=False):
    if f>4 or d%2 or e%2 or d<4 or (d<6 and (not short or f==4)) or not 3<=z<=e-3 or z%2==0:
        return
    if r==2:
        yield 4,f"span/up/{z}",3
        if f<4 and d>=6:
            yield 0,f"span/flat/{z}",3
    if r==0:
        yield 3 if f<4 and f&2 else 1,f"span/single/{z}",2


def offsets(w,s):
    """Least odd distance at least three to an H in direction -s, on the padded ring."""
    n = len(w)+4+len(w)%2
    ring = w+"P"*(n-len(w))
    table = [n+1]*n
    for i in range(2*n):
        j = (i*s)%n
        table[j] = 3 if ring[(j-3*s)%n]=="H" else min(n+1,table[(j-2*s)%n]+2)
    return table


def moves(w,*,short=False):
    normal = three_gap.moves(w)
    loc = {s:offsets(w,s) for s in (-1,1)}
    def positioned(f,d,e,r,s,i,j):
        yield from normal(f,d,e,r,s,i,j)
        yield from special(f,d,e,r,loc[s][j],short)
    return positioned


def bonuses(w,n,p,pairs,loc):
    """Return the indices and kinds of the simultaneous extra half contacts."""
    older = set(three_gap.bonuses(w,n,p,pairs))
    ready = False
    for i in range(1,len(pairs)):
        (a,b),(c,d) = pairs[i-1:i+1]
        if a[0]%2!=p or c[0]%2!=p:
            ready = False
            continue
        dx,dy = (c[0]-a[-1])%n,(b[-1]-d[0])%n
        if (dx>=6 and loc[b[-1]]<=dy-3 and
            (len(d)==2 or len(c)==1 and ready) and
            (i+1==len(pairs) or pairs[i+1][0][0]%2==p)):
            yield i,"long" if len(d)==2 else "single"
        elif i in older:
            yield i,"three"
        ready = len(c)==1 and (dx>=6 or dy==2)


def plans(w,p):
    loc = offsets(w,1)
    for v,h,pairs in base(w,p):
        price = h+sum(1 for _ in bonuses(w,len(loc),p,pairs,loc))
        yield v+price//2-h//2,price,pairs


def candidate(word):
    goal,h,ls,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                          for p in (0,1) for v,h,ls in plans(w,p)),
                         key=lambda t:t[0],default=(0,0,[],0))
    if not ls:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(ls,n,required=h-1,positioned=moves(w))
    walk = draw(w,steps)
    return walk[::-1] if back else walk
