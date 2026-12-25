"""Four choices of entry, with up to 41 positive-gap flags of lookahead."""
from functools import cache
from itertools import combinations,product
from fold import gap,split,score
from panels import STEPS,points,adjacent,enumerate_paths,spaced,solve as previous

PORTS=(((0,1),(-1,0)),((1,0),(0,-1)),((4,2),(1,0)),((2,4),(0,1)))
P=points(21)
# Loss, endpoints, deleted sites in alphabetical order of P.
CATALOGUE=(
    (-1,0,2,''),(-1,0,1,''),
    (8,0,2,'E'),(8,0,1,'S'),(8,0,2,'S'),(8,2,3,'S'),(8,0,3,'U'),(8,0,2,'D'),
    (17,0,2,'DS'),(17,1,2,'NR'),(17,0,1,'NR'),(17,0,3,'RU'),
    (21,0,1,'CD'),(21,0,1,'OS'),(21,0,2,'OS'),(21,0,2,'ST'),
    (21,1,2,'AB'),(21,2,3,'ST'),(22,2,3,'AES'),
    (26,0,2,'DES'),(26,0,1,'DIN'),(26,1,2,'ANR'),(26,0,3,'RSU'),
    (26,1,2,'DNR'),(26,1,2,'NRS'),(26,0,3,'STU'),
    (30,1,2,'NOS'),(30,0,1,'DOS'),(34,0,1,'OST'),(34,0,1,'BCD'))
MASK=(1<<20)-1
RESTRICTED={sum(1<<i for i in first+extra) for first,tails in (
    ((1,4,7,10,13),((),(16,),(17,),(18,),(19,),(16,19))),
    ((2,5,8,11,14),((),(17,),(18,),(19,))),
    ((4,7,10,13),((16,),(17,),(16,19))))
    for extra in tails}


def add(p,u):
    return p[0]+u[0],p[1]+u[1]


def separate(r,t):
    def project(p):
        return (*p,sum(p))
    return any((u<=0<=v and a<b) or (v<=0<=u and b<a)
               for a,u,b,v in zip(*map(project,r+t)))


def make_lanes(s,ports):
    """Reserve both join rays. Find mutually compatible exposed edges."""
    fixed=[(p,(0,0)) for p in s]+[(add(p,u),u) for p,u in ports]
    if not all(separate(a,b) for a,b in combinations(fixed,2)):
        raise ValueError('Invalid seam')
    def outside(p):
        return [add(p,d) for d in STEPS if add(p,d) not in s]
    def options(p,q):
        for a,b in product(outside(p),outside(q)):
            if not adjacent(a,b) or not (adjacent(p,b) or adjacent(a,q)):
                continue
            for u in STEPS:
                rays=((a,u),(b,u))
                if (adjacent(add(a,u),b) or adjacent(add(b,u),a)) and separate(*rays):
                    if all(separate(x,y) for x in fixed for y in rays):
                        yield rays
    candidates={e:v for e in combinations(s,2) if adjacent(*e) and (v:=list(options(*e)))}
    order=sorted(candidates,key=lambda e:len(candidates[e]))
    def search(i,old):
        if i==len(order):
            return old
        e=order[i]
        for pair in candidates[e]:
            if all(set(e)&set(f) or all(separate(x,y) for x in pair for y in z)
                   for f,z in old):
                ans=search(i+1,old+[(e,pair)])
                if ans is not None:
                    return ans
    lanes={}
    for (p,q),((a,u),(b,_)) in search(0,[]):
        one=a if adjacent(q,a) else b
        lanes[p,q]=one,a,b,u
        lanes[q,p]=one,b,a,u
    return lanes


@cache
def panel(item):
    _,i,j,cut=item
    s=[p for k,p in enumerate(P) if chr(65+k) not in cut]
    lanes=make_lanes(s,(PORTS[i],PORTS[j]))
    paths=enumerate_paths(s,s.index(PORTS[i][0]),s.index(PORTS[j][0]),lanes)
    return s,lanes,paths


@cache
def match(item,rev,x):
    n=20-len(item[3])
    if rev:
        x=sum(((x>>j)&1)<<(n-1-j) for j in range(n))
    for w,path in panel(item)[2].items():
        if x&w==x:
            return path[::-1] if rev else path


def select(port,flags):
    # Canonical orientation uses entry 0 or 2. Reflect as needed in the walk.
    a=port&~1
    for item in CATALOGUE:
        loss,i,j,cut=item
        if a not in (i,j):
            continue
        n=21-len(cut)
        if 5*loss>29*(flags% (1<<n)).bit_count():
            continue
        b=j if a==i else i
        if b>=2 and ((flags>>n)&MASK) in RESTRICTED:
            continue
        path=match(item,a==j,flags% (1<<(n-1)))
        if path:
            return b^(port&1),item,path
    raise ValueError('No transition')


def corners(s):
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(lead)]
    h=len(runs)+1
    walk=[(0,1,z) for z in range(-lead,0)]
    start=port=z=0
    while start<h:
        flags=sum(1<<k for k,m in enumerate(runs[start:start+41]) if m)
        end,item,path=select(port,flags)
        def plane(p,height=z):
            return (*(p[::-1] if port&1 else p),height)
        for j,p in enumerate(path[:h-start]):
            idx=start+j
            if idx and runs[idx-1]:
                if not j:
                    pt,u=PORTS[port]
                    a=(*add(pt,u),z-1)
                    b=(*add(pt,u),z)
                    spec=(b if port<2 else a,a,b,(*u,0))
                else:
                    one,a,b,u=panel(item)[1][path[j-1],p]
                    spec=plane(one),plane(a),plane(b),plane(u,0)
                walk.extend(gap(runs[idx-1],*spec))
            walk.append(plane(p))
        start+=len(path)
        z+=1
        port=end
    x,y,z=walk[-1]
    walk.extend((x,y,z+i+1) for i in range(tail))
    return walk


def solve(s):
    w=previous(s)
    if spaced(split(s)[1],3):
        return max([w,corners(s)],key=lambda path:score(s,path))
    return w


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
