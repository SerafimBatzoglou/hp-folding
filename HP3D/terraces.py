"""Finite catalogue of FCC paths within a three-row side. See TERRACES.md."""
from functools import cache
from itertools import product

STEP = ((1,0), (-1,0), (0,1), (1,1), (0,-1), (-1,-1))
X,Y,Z = (0,0),(1,0),(2,0)
BAR = tuple(product(range(3),range(2),(0,)))


def add(p,q):
    return p[0]+q[0],p[1]+q[1]


def near(p,q):
    return (p[0]-q[0],p[1]-q[1]) in STEP


def shapes():
    for i in (0,2,4,6,3,12,7,14,15):
        yield i
    for j in (1,2,4,8,16,6,12,14,7,28,15,30,31):
        for i in (6,7,14,15):
            if not j & ~(i|(i<<1)):
                yield i+16*j


def sites(mask):
    return frozenset([X,Y,Z]+[(i,1) for i in range(4) if mask>>i&1]
                     +[(j,2) for j in range(5) if mask>>(4+j)&1])


def routes(h,end=Z):
    """Search for witnesses. Only the returned paths are needed for the proof."""
    outside={p:[add(p,u) for u in STEP if add(p,u) not in h and add(p,u)[1]>0]
             for p in h}

    @cache
    def exits(p,q):
        out=[]
        for a,b in product(outside[p],outside[q]):
            if not near(a,b):
                continue
            one=a if near(a,q) else b if near(b,p) else None
            if one is None:
                continue
            for u in STEP[:4]:
                if not (near(add(a,u),b) or near(add(b,u),a)):
                    continue
                # Cheap search filter. The independent audit checks entire rays.
                occupied=frozenset((x+i*u[0],y+i*u[1]) for x,y in [a,b] for i in range(11))
                if occupied.isdisjoint(h):
                    out.append((occupied,(one,a,b,u)))
        return out

    out={}
    def visit(p,rem,used,path,detours,flags):
        if not rem:
            out[flags]=(path,detours)
            return
        for q in sorted(rem):
            if q==end and len(rem)>1:
                continue
            if near(p,q):
                visit(q,rem-{q},used,path+[q],detours+[None],flags)
            for occupied,spec in exits(p,q):
                if occupied.isdisjoint(used):
                    visit(q,rem-{q},used|occupied,path+[q],detours+[spec],
                          flags|(1<<len(detours)))
    visit(X,h-{X},set(),[X],[],0)
    return out


@cache
def catalogue():
    return [(key,ways) for key in shapes() if (ways:=routes(sites(key)))]


def embed(p,phase,upper,z):
    x,l=p
    if phase:
        x=2-x+l
    return (x-l,1+l,z) if upper else (x,-l,z)


def touch(s,t,dz):
    # In the four-coordinate sum-zero realization, a step has L1 norm two.
    return sum(abs(x-u)+abs(y-v)+abs(dz)+abs(x+y-u-v+dz)==2
               for x,y,_ in s for u,v,_ in t)


@cache
def extras(i,phase,upper):
    return tuple(embed(p,phase,upper,0) for p in sites(catalogue()[i][0]) if p[1])


@cache
def matrix(phase,upper):
    # First index is the new shape. Second index is its predecessor.
    sets=[extras(i,phase,upper) for i in range(len(catalogue()))]
    previous=[extras(i,1-phase,upper) for i in range(len(catalogue()))]
    out=[]
    for q in sets:
        base=11+sum(touch(q,BAR,u) for u in [-1,0,1])+touch(q,q,0)//2-3-len(q)
        out.append([base+touch(q,p,1) for p in previous])
    return out


def write_game(file,upper):
    cat=catalogue()
    print(len(cat),file=file)
    for key,s in cat:
        print(key,3+key.bit_count(),len(s),*sorted(s),file=file)
    for phase in (0,1):
        for row in zip(*matrix(phase,upper)):
            print(*row,file=file)


if __name__=='__main__':
    cat=catalogue()
    print(len(cat),'shapes and',sum(len(ways) for _,ways in cat),'routes')
