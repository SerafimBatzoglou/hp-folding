"""Alternating layers with a movable left seam. See DRIFT.md."""
from fold import bridge, gap, score, split
from aligned import solve as previous

# A,B,C,D,E. The upper line may extend one position farther left.
SMALL=(((0,3),(0,3)),((0,4),(0,3)),((0,3),(-1,3)),
       ((0,4),(0,4)),((0,4),(-1,3)))


def bar(i,bars=SMALL):
    return [(x,y) for y,(a,b) in enumerate(bars[i])
            for x in (range(a,b) if not y else reversed(range(a,b)))]


def rectangle(w,m):
    """m even. Leave the first column for the return to the upper port."""
    return ([(0,0)]+[(x,y) for y in range(m) for x in
            (range(1,w) if not y%2 else range(w-1,0,-1))]+
            [(0,y) for y in range(m-1,0,-1)])


def menu(gs):
    classes=[min(2,t) for t in gs]+[0]
    t=1+sum(a!=b for a,b in zip(classes,classes[1:]))
    q=4
    while t*q**3<len(classes):
        q+=2
    out=[bar(i) for i in range(5)]
    for w,m in sorted({(6,6),(8,8),(10,10),(q,q),(q,2)}):
        if w*m<=len(classes):
            out.append(rectangle(w,m))
    return out


def internal(points):
    a=set(points)
    return sum((x+dx,y+dy) in a for x,y in a for dx,dy in ((1,0),(0,1),(1,-1)))


def crossing(a,b):
    """Input paths in traversal order. Return best edge count and translation."""
    prev=set(a)
    base=a[-1][0]-b[0][0]
    return max((sum((x+t+dx,y+dy) in prev for x,y in b
                    for dx,dy in ((0,0),(1,0),(0,1))),t) for t in (base,base-1))


def allowed(path,i,gs):
    # Long gaps are allowed on the first and last step of each row.
    return all(gs[i+a]<=1 for a in range(1,len(path)-2) if
               path[a-1][1]==path[a+2][1])


def prefixes(gs):
    p,l=[0],[0]
    for t in gs:
        p.append(p[-1]+(t>0))
        l.append(l[-1]+(t>=2))
    return p,l


def plan(gs,shapes,bar_count=5):
    """Maximize all geometric H edges with exact terminal prefixes."""
    h,n=len(gs)+1,len(shapes)
    pos,lng=prefixes(gs)
    paths=[shapes,[a[::-1] for a in shapes]]
    inside=list(map(internal,shapes))
    links=[[[crossing(a,b) for b in paths[p]] for a in paths[1-p]] for p in range(2)]
    thick=[max(y for x,y in a)>1 for a in shapes]
    rows=[None]*h
    for i in reversed(range(h)):
        rows[i]=[]
        for p in (0,1):
            opts=[]
            if h-i<6:
                last=paths[p][0][:h-i]
                opts.append((0,h-i,internal(last),[crossing(a,last) for a in paths[1-p]]))
            else:
                for j,a in enumerate(paths[p]):
                    k=len(a)
                    if k>h-i:
                        continue
                    if j<bar_count:
                        if not allowed(a,i,gs):
                            continue
                    else:
                        acc=pos if thick[j] else lng
                        if acc[i+k-1]!=acc[i]:
                            continue
                    value=inside[j]+(rows[i+k][1-p][j][0] if i+k<h else 0)
                    opts.append((j,k,value,[item[j] for item in links[p]]))
            if i==0:
                # No preceding plane.
                rows[i].append([max((v,j,k,0) for j,k,v,_ in opts)])
            else:
                rows[i].append([max((v+c[z][0],j,k,c[z][1]) for j,k,v,c in opts)
                                for z in range(n)])
    planes=[]
    i=z=p=d=0
    while i<h:
        _,j,k,t=rows[i][p][z]
        d+=t
        planes.append((j,[(x+d,y,len(planes)) for x,y in paths[p][j][:k]]))
        i+=k
        z,p=j,1-p
    return rows[0][0][0][0],planes


def route(a,b,m,small=True,first=False):
    """Ladders at a seam or turn, or detours within an exposed row."""
    if not m:
        return []
    x,y,z=a
    v,w,h=b
    if h!=z:
        left,right=(x-1,y,z),(v-1,w,h)
        return gap(m,right if x==v else left,left,right,(-1,0,0))
    if y!=w:
        if y:
            return route(b,a,m)[::-1]
        if x==v:
            return bridge(a,b,m)
        return gap(m,(v+1,w,z),(x+1,y,z),(v+1,w,z),(1,0,0))
    if x>v:
        return route(b,a,m,small,first)[::-1]
    u=2*y-1
    common=(x+1-y,y+u,z)
    if m==1:
        return [common]
    if not small:
        raise ValueError('Long detour inside a narrow single-P route')
    # On the leftmost gap use the slot to the left of the common entrance.
    r=common[0]-int(first)
    return gap(m,common,(r,y+u,z),(r+1,y+u,z),(0,u,0))


def build(lead,gs,tail,planes,bars=SMALL):
    walk=[(0,0,z) for z in range(-lead,0)]
    i=0
    for j,path in planes:
        if i:
            walk.extend(route(walk[-1],path[0],gs[i-1]))
        walk.append(path[0])
        for a,b in zip(path,path[1:]):
            first=False
            if j<len(bars) and a[1]==b[1]:
                # The leftmost gap of a row touches the port. For a truncated
                # last bar the unvisited part still belongs to shape A.
                start=path[0][0]-bars[j][path[0][1]][0]
                first=min(a[0],b[0])==start+bars[j][a[1]][0]
            walk.extend(route(a,b,gs[i],j<len(bars),first))
            walk.append(b)
            i+=1
        i+=1
    x,y,z=walk[-1]
    return walk+[(x,y,z+r+1) for r in range(tail)]


def drift(s):
    lead,gs,tail=split(s)
    if lead==len(s):
        return [(x,0,0) for x in range(lead)]
    _,planes=plan(gs,menu(gs))
    return build(lead,gs,tail,planes)


def solve(s):
    return max([previous(s),drift(s)],key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    path=solve(s)
    print(score(s,path),path)
