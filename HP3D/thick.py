"""Two or four rows of an FCC sheet according to local H runs."""
from fold import gap,score,split
from panels import spaced
from offsets import solve as previous

WIDTH=512


def columns(runs):
    """List heights, with the corresponding polar gap after each column."""
    heights=[]
    flags=[]
    count=0
    for idx,m in enumerate(runs+[0]):
        count+=1
        if not m and idx<len(runs):
            continue
        if count==2:
            block=[1,1]
        else:
            block=[2]*(count//2)+[1]*(count%2)
        heights.extend(block)
        flags.extend([0]*(len(block)-1)+[m])
        count=0
    return heights,flags


def level(w,i,p):
    """Embed a column and signed local height, including ladder points."""
    z,k=divmod(i,2*w)
    back,x=divmod(k,w)
    r=w-1-x+p if back else x
    return (r-p,1+p,z) if back^(z%2) else (r,-p,z)


def side_gap(m,i,a,b,w):
    """Enter at height a, exit in the next column at height b."""
    if not m:
        return []
    left=level(w,i,a+1)
    right=level(w,i+1,b+1)
    u=tuple(x-y for x,y in zip(level(w,i,a+2),left))
    if a and not b:
        if m==1:
            return [right]
        step=level(w,i+1,2)
        return gap(m-1,step,left,step,u)+[right]
    return gap(m,left if b and not a else right,left,right,u)


def seam(m,i,w):
    x,y,z=level(w,i,0)
    _,v,t=level(w,i+1,0)
    d=1 if x else -1
    a=(x+d,y,z)
    b=(x+d,v,t)
    return gap(m,b if d<0 else (x+1,0,z),a,b,(d,0,0))


def thick(s,w=WIDTH):
    lead,runs,tail=split(s)
    if lead==len(s):
        return [(0,0,i) for i in range(lead)]
    if w<3 or not spaced(runs,2):
        raise ValueError('Need two H residues between internal polar runs')
    heights,flags=prepare(runs,w)
    walk=[(0,0,k) for k in range(-lead,0)]
    for i,size in enumerate(heights):
        outward=i%w==0 or ((i+1)%w and flags[i])
        order=[0] if size==1 else [0,1] if outward else [1,0]
        walk.extend(level(w,i,j) for j in order)
        if flags[i]:
            if (i+1)%w:
                walk.extend(side_gap(flags[i],i,order[-1],heights[i+1]-1,w))
            else:
                walk.extend(seam(flags[i],i,w))
    x,y,z=walk[-1]
    walk.extend((x,y,z+k+1) for k in range(tail))
    return walk


def prepare(runs,w):
    from collections import deque
    q=deque(zip(*columns(runs)))
    heights=[]
    flags=[]
    while q:
        if len(heights)%w==0 and len(q)>1 and q[0]==(2,0):
            if q[1][0]==1:
                q[0],q[1]=(1,0),(2,q[1][1])
            elif q[1][1]:
                q[0],q[1]=(2,0),(1,q[1][1])
                q.appendleft((1,0))
        size,m=q.popleft()
        heights.append(size)
        flags.append(m)
    return heights,flags


def solve(s):
    best=previous(s)
    if spaced(split(s)[1],2):
        return max([best,thick(s)],key=lambda a:score(s,a))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
