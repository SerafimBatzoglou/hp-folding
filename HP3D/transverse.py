"""Borrow neighboring-plane slots in an FCC sheet without promoted sites."""
from collections import deque
from functools import cache

from fold import STEPS,bridge,gap,move,score,split
from special import site
from zigzag import solve as previous


def across(a,k,w):
    """Slot in the other plane, in that row's own reading order."""
    z,back=divmod(a,2)
    y=back^(z%2)
    return 2*(z+1-2*y)+1-back,w-2-k


def matching(graph):
    """Find distinct representatives. Keys are long gaps, values are slots."""
    owner={}
    chosen={}
    for g in graph:
        queue=deque([g])
        via={g:None}
        while queue:
            i=queue.popleft()
            for slot in graph[i]:
                if slot not in owner:
                    while True:
                        owner[slot]=i
                        old=chosen.get(i)
                        chosen[i]=slot
                        if old is None:
                            break
                        i,slot=via[i],old
                    break
                j=owner[slot]
                if j not in via:
                    via[j]=i
                    queue.append(j)
            else:
                continue
            break
        else:
            return None
    return chosen


def choices(runs,w,t):
    active={}
    for i,m in enumerate(runs):
        if m:
            a,k=divmod(t+i,w)
            if k<w-1:
                active[a,k]=i
    graph={}
    for (a,k),i in active.items():
        if runs[i]>=2:
            graph[i]=[q for q in (across(a,k,w),(a,k-1),(a,k+1)) if q not in active]
            if not graph[i]:
                return None
    return matching(graph)


def lanes(a,k,w,slot):
    x,y,z=site(a*w+k,w)
    s=1-2*(a%2)
    u=2*y-1
    common=(x+int(s>0)-y,y+u,z)
    outward=(0,u,0)
    if slot is None:
        return common,common,common,outward
    if slot[0]==a:
        d=slot[1]-k
        spare=move(common,(d*s,0,0))
        first=d<0
    else:
        assert slot==across(a,k,w)
        spare=move(common,(0,0,-u))
        first=s==u
    return (common,spare,common,outward) if first else (common,common,spare,outward)


def construct(lead,runs,tail,w,t,chosen):
    x,y,z=site(t,w)
    out=[(x,y,z-i) for i in range(lead,0,-1)]+[(x,y,z)]
    for i,m in enumerate(runs):
        q=site(t+i+1,w)
        if m:
            a,k=divmod(t+i,w)
            if k==w-1:
                out.extend(bridge(out[-1],q,m))
            else:
                out.extend(gap(m,*lanes(a,k,w,chosen.get(i))))
        out.append(q)
    x,y,z=out[-1]
    out.extend((x,y,z+i+1) for i in range(tail))
    return out


@cache
def profile(w):
    # All offsets begin in the first row. Precompute interval edges through
    # one length period past 4w. Append one period by inserting two planes.
    index={site(i,w):i for i in range(9*w)}
    data=[[0]*(8*w+1) for _ in range(w)]
    for i,p in enumerate(index):
        earlier=[j for d in STEPS if 0<=(j:=index.get(move(p,d),-1))<i]
        for t in range(max(0,i-8*w+1),min(i+1,w)):
            data[t][i+1-t]=data[t][i-t]+sum(j>=t for j in earlier)
    return data


def edges(h,w,t):
    q,b=divmod(h,4*w)
    if not q:
        return profile(w)[t][h]
    return profile(w)[t][4*w+b]+(q-1)*(18*w-10)


def best_sheet(s,minimum=-1,widths=range(3,49)):
    lead,runs,tail=split(s)
    if lead==len(s):
        return None
    h=len(runs)+1
    lost=len(runs)-sum(m>0 for m in runs)
    options=sorted(((edges(h,w,t)-lost,w,t) for w in widths for t in range(w)),
                   reverse=True)
    for value,w,t in options:
        if value<=minimum:
            break
        chosen=choices(runs,w,t)
        if chosen is not None:
            return construct(lead,runs,tail,w,t,chosen)
    return None


def solve(s):
    best=previous(s)
    if s.count('H')<134:
        return best
    value=score(s,best)
    other=best_sheet(s,value)
    return other if other is not None and score(s,other)>value else best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
