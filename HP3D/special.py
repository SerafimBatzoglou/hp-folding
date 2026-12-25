"""Compact H runs and broad two-row layers with matching of adjacent gaps."""
from math import isqrt
from fold import gap, split


def cube_side(n):
    lo,hi=0,1
    while hi**3<n:
        hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if m**3<n:
            lo=m
        else:
            hi=m
    return hi


def compact(s):
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(lead)]
    walk=[(0,0,-i) for i in range(lead,0,-1)]
    z=n=j=0
    for m in runs+[None]:
        n+=1
        if m==0:
            continue
        width=cube_side(n)
        snake=[(x,y) for y in range(width) for x in
               (range(width) if y%2==0 else range(width-1,-1,-1))]
        while n>=2:
            size=min(n//2,len(snake))
            walk.extend((x,y,z) for x,y in snake[:size])
            walk.extend((x,y,z+1) for x,y in reversed(snake[:size]))
            n-=2*size
            z+=2
        if n:
            walk.append((0,0,z))
            n=0
            z+=1
        if m is not None:
            x,y=(-1,0) if j%2==0 else (0,-1)
            walk.extend(gap(m,(x,y,z),(x,y,z-1),(x,y,z),(x,y,0)))
            j+=1
    walk.extend((0,0,z+i) for i in range(tail))
    return walk


def assign(runs):
    # Match lengths >=2 with adjacent zero gaps. The graph is a subgraph of a path.
    lane=[0]*len(runs)
    i=0
    while i+1<len(runs):
        if runs[i]>=2 and runs[i+1]==0:
            lane[i]=1
        elif runs[i]==0 and runs[i+1]>=2:
            lane[i+1]=-1
        else:
            i+=1
            continue
        i+=2
    out=[]
    for length,shift in zip(runs,lane):
        if length>=2 and not shift:
            out.append((0,0))
            out.append((length-1,-1))
        else:
            out.append((length,shift))
    return out


def site(index,w):
    z,j=divmod(index,2*w)
    half,i=divmod(j,w)
    return (i if half==0 else w-1-i),half^(z%2),z


def sheet(s,width=None,balanced=False):
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(i,0,0) for i in range(lead)]
    routes=assign(runs)
    w=max(2,(isqrt(len(routes))+2)//2) if width is None else width
    if balanced:
        if width is None:
            w=max(2,1+isqrt(len(routes)//2))
        complete,rem=divmod(len(routes)+1,2*w)
        final_width=rem//2
    if w<2:
        raise ValueError('Need width at least two')
    walk=[(0,0,-i) for i in range(lead,0,-1)]+[site(0,w)]
    for i,(m,shift) in enumerate(routes):
        x,y,z=walk[-1]
        j=i+1
        if balanced and j>=2*w*complete:
            # Fill two equal shorter rows, then one extra height if odd.
            last=j-2*w*complete
            if last<2*final_width:
                xlast,ylast,_=site(last,final_width)
                q=xlast,ylast^(complete%2),complete
            else:
                level=complete+int(final_width>0)
                q=0,level%2,level
        else:
            q=site(j,w)
        a,b,c=q
        if c!=z:
            detour=gap(m,(-1,y,c),(-1,y,z),(-1,y,c),(-1,0,0))
        elif y!=b:
            turn=x+1
            detour=gap(m,(turn,0,z),(turn,y,z),(turn,b,z),(1,0,0))
        else:
            step=a-x
            dy=2*y-1
            r=x+int(step==1)-y
            left=r-step if shift<0 else r
            detour=gap(m,(r,y+dy,z),(left,y+dy,z),(left+step,y+dy,z),(0,dy,0))
        walk.extend(detour)
        walk.append(q)
    x,y,z=walk[-1]
    walk.extend((x,y,z+i+1) for i in range(tail))
    return walk
