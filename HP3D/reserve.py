"""Stage 31. Protect the turn with prefix reserves, or use two variable-width sides."""
from functools import cache
from fold import diff,score,split
from policy import ROOT
from relay import library,row,join
from terraces import BAR,touch
from two_ends import cap,expand,invert,reverse
from transverse import solve as previous

# (A,B,D), index in the 46-shape price file, slack allowed on each side.
JOBS=(((330,-2,0),0,(400,400)),((335,0,50),1,(400,500)),
      ((352,-52,46),3,(500,500)),((340,-12,35),None,None))


@cache
def prices():
    return list(map(int,(ROOT/'paired_labels.txt').read_text().split()))


def reflect(q,linear=False):
    x,y,z=q
    return x+y,int(not linear)-y,z


def side(j,word,z,u):
    path,spec=row(j,word,z%2,z,True)
    if not u:
        return path,spec
    return [reflect(q) for q in path],[
        None if a is None else (*map(reflect,a[:3]),reflect(a[3],True)) for a in spec]


@cache
def extras(j,p,u):
    w,h,_=library(True)[j]
    s={(w-1-x+a if p else x,-a,0) for x,a in h}
    if u:
        s=set(map(reflect,s))
    return tuple(s-set(BAR))


@cache
def matrix(p,u,n):
    lib=library(True)[:n]
    table=[]
    for j,(w,h,_) in enumerate(lib):
        q=extras(j,p,u)
        b=11-len(h)+touch(q,q,0)//2+sum(touch(q,BAR,d) for d in (-1,0,1))
        table.append([None if p and w>v else b+touch(q,extras(i,1-p,u),1)
                      for i,(v,_,_) in enumerate(lib)])
    return table


@cache
def choices(x,n):
    return [(j,len(h)) for j,(_,h,d) in enumerate(library(True)[:n])
            if x%(1<<(len(h)-1)) in d]


@cache
def reserve(job,u,p,x):
    # Input mask here has the earliest bit low, file has it high.
    _,index,delta=JOBS[job]
    if index is None:
        return [0]*113
    start=((2*index+u)*2+p)*46*16+sum(((x>>i)&1)<<(3-i) for i in range(4))
    return [max(0,prices()[start+16*j]-delta[u]) for j in range(46)]


def policy(runs,u,job,weights=None,menu=choices):
    """Maximize the minimum of prefix payment minus the reserve at the stop."""
    (a,b,d),index,_=JOBS[job]
    if weights is not None:
        a,b,d=weights
    n,kmax=(113,14) if index is None else (46,12)
    h=len(runs)+1
    plan=[None]*h
    cost=[[None,None] for _ in range(kmax+1)]
    cost[h%(kmax+1)]=[[-t for t in reserve(job,u,p,0)] for p in range(2)]
    x=0
    for pos in range(h-1,-1,-1):
        x=(2*x+int(pos<h-1 and runs[pos]>0))%(1<<(kmax+1))
        if h-pos>=kmax:
            plan[pos]=bytearray([255])*(2*n)
        for p in range(2):
            threshold=reserve(job,u,p,x%16)
            if plan[pos] is None:
                v=[-y for y in threshold]
            else:
                mat=matrix(p,u,n)
                best=[-10**7]*n
                for j,k in menu(x%(1<<(kmax-1)),n):
                    f=x%(1<<k)
                    base=(100-b)*f.bit_count()+d*(f&~(x>>1)).bit_count()-a*k
                    base+=cost[(pos+k)%(kmax+1)][1-p][j]
                    for i,y in enumerate(mat[j]):
                        if y is not None and base+100*y>best[i]:
                            best[i]=base+100*y
                            plan[pos][p*n+i]=j
                v=[min(-t,y) for t,y in zip(threshold,best)]
            cost[pos%(kmax+1)][p]=v
    return plan


def mask(runs,k):
    return sum(1<<i for i,g in enumerate(runs[:k]) if g)


def bridge(a,b):
    return join(a,b,(1 if b[2]%2 else -1,0,0))


def end_piece(t,z,i,j,words):
    if i<0:
        return cap(t,z)
    a,r=side(i,words[0]%(1<<(len(library(True)[i][1])-1)),z,0)
    b,s=side(j,words[1]%(1<<(len(library(True)[j][1])-1)),z,1)
    middle,m=cap(t-len(a)-len(b),z+1)
    back,v=invert(b,s)
    return (a+middle+back,r+[bridge(a[-1],middle[0])]+m+
            [reverse(bridge(b[-1],middle[-1]))]+v)


@cache
def edges_at_end(t,p,i,j):
    # All new edges apart from interactions with preceding extras.
    words=(0,0) if i<0 else tuple(min(library(True)[q][2]) for q in (i,j))
    h=end_piece(t,p,i,j,words)[0]
    layers={}
    for x,y,z in h:
        layers.setdefault(z,[]).append((x,y,0))
    old=BAR
    total=0
    for z in sorted(layers):
        q=layers[z]
        total+=touch(q,q,0)//2+touch(q,old,1)
        old=q
    return total


def options(t,x):
    m=min(6,(t-1)//2)
    return [(i,k) for i,k in choices(x,46) if k-1<=m]


def finish(t,z,gaps,prev,deep):
    if deep or t<9:
        return cap(t,z)
    p=z%2
    words=(mask(gaps,6),mask(gaps[::-1],6))
    best=edges_at_end(t,p,-1,-1)
    pair=(-1,-1)
    for i,a in options(t,words[0]):
        for j,b in options(t,words[1]):
            if t<a+b+2:
                continue
            v=edges_at_end(t,p,i,j)
            for u,q in enumerate((i,j)):
                v+=touch(extras(q,p,u),extras(prev[u],1-p,u),1)
            if v>best:
                best,pair=v,(i,j)
    return end_piece(t,z,*pair,words)


def construct(s,job,record=None,weights=None,menu=choices,route=None):
    lead,runs,tail=split(s)
    h=len(runs)+1
    deep=JOBS[job][1] is None
    stop,n=(30,113) if deep else (26,46)
    if h<stop:
        raise ValueError('Use earlier algorithm on shorter chains')
    gaps=[runs,runs[::-1]]
    plans=[policy(gs,u,job,weights,menu) for u,gs in enumerate(gaps)]
    paths=[[],[]]
    detours=[[],[]]
    prev=[0,0]
    z=0
    while h-sum(map(len,paths))>=stop:
        for u in (0,1):
            a,r=paths[u],detours[u]
            j=plans[u][len(a)][(z%2)*n+prev[u]]
            k=len(library(True)[j][1])
            internal=gaps[u][len(a):len(a)+k-1]
            x=mask(internal,k-1)
            if route is not None:
                x=route(j,x,internal)
            b,v=side(j,x,z,u)
            if a:
                r.append(bridge(a[-1],b[0]))
            a.extend(b)
            r.extend(v)
            prev[u]=j
            if record is not None:
                record[u].append(j)
        z+=1
    left,right=map(len,paths)
    t=h-left-right
    q,v=finish(t,z,runs[left:left+t-1],prev,deep)
    back,w=invert(paths[1],detours[1])
    specs=(detours[0]+[bridge(paths[0][-1],q[0])]+v+
           [reverse(bridge(back[0],q[-1]))]+w)
    path=paths[0]+q+back
    return ([(0,0,z) for z in range(-lead,0)]+expand(path,specs,runs)+
            [(0,1,-i-1) for i in range(tail)])


def solve(s):
    best=previous(s)
    h=s.count('H')
    for j,(_,index,_) in enumerate(JOBS):
        if h>=(30 if index is None else 26):
            best=max([best,construct(s,j)],key=lambda w:score(s,w))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
