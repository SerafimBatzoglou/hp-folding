"""Switch local routes after inspecting the actual lengths of the positive gaps."""
from functools import cache
from itertools import product
from deep_rows import unfiltered
from fold import score,split
from policy import ROOT
from relay import library,plan,assemble
from terraces import STEP,near,add
from two_ends import expand
from twin import solve as previous


@cache
def switches():
    result={}
    for line in (ROOT/'switch_words.txt').read_text().splitlines():
        j,*words=map(int,line.split())
        result[j]=frozenset(words)
    return result


@cache
def shapes():
    return library()+unfiltered()


@cache
def menu(x):
    result=[]
    for j,(_,h,d) in enumerate(shapes()):
        bits=x%(1<<(len(h)-1))
        if bits in d or bits in switches().get(j,()):
            result.append((j,len(h)))
    return result


@cache
def arcs(j):
    w,h,_=shapes()[j]
    ordered=sorted(h)
    # Use masks of visited H sites and reserved exterior sites during the search.
    index={p:i for i,p in enumerate(ordered)}
    def bit(p):
        return 1<<index.setdefault(p,len(index))
    free={p:[q for d in STEP if (q:=add(p,d)) not in h and q[1]>0] for p in h}
    graph=[[[] for _ in h] for t in range(3)]
    for i,p in enumerate(ordered):
        for n,q in enumerate(ordered):
            if i==n or q==(0,0):
                continue
            if near(p,q):
                graph[0][i].append((n,0,None))
            for a in free[p]:
                if near(a,q):
                    graph[1][i].append((n,bit(a),(a,a,a,(0,0))))
            for a,b in product(free[p],free[q]):
                if not near(a,b):
                    continue
                for u in STEP[:4]:
                    if not (near(add(a,u),b) or near(add(b,u),a)):
                        continue
                    # Search filter only. switch_checks checks the infinite rays.
                    reserved={(x+r*u[0],y+r*u[1]) for r in range(12) for x,y in (a,b)}
                    if reserved.isdisjoint(h):
                        graph[2][i].append((n,sum(bit(z) for z in reserved),(a,a,b,u)))
    return ordered,index[0,0],index[w-1,0],graph


@cache
def typed(j,bits,long):
    """One witness for this exact assignment of single and long gaps."""
    if bits not in switches()[j] or long&~bits:
        raise ValueError('Unlisted switch')
    points,start,end,graph=arcs(j)
    def visit(i,left,used,t):
        if not left:
            return [points[i]],[]
        for n,mask,spec in graph[((bits>>t)&1)+((long>>t)&1)][i]:
            if not left>>n&1 or used&mask or (n==end and left!=1<<end):
                continue
            rest=visit(n,left^(1<<n),used|mask,t+1)
            if rest is not None:
                path,lanes=rest
                return [points[i]]+path,[spec]+lanes
        return None
    witness=visit(start,((1<<len(points))-1)^(1<<start),0,0)
    if witness is None:
        raise ValueError('Missing typed path')
    return witness


def choose(j,bits,long):
    d=shapes()[j][2]
    return d[bits] if bits in d else typed(j,bits,long)


def switched(s):
    lead,runs,tail=split(s)
    if len(runs)<140:
        raise ValueError('Use the earlier walks below 141 H')
    pos=0
    records=[]
    for j,bits in plan(runs,True,menu=menu):
        k=len(shapes()[j][1])
        long=sum(1<<i for i,q in enumerate(runs[pos:pos+k-1]) if q>=2)
        records.append((j,choose(j,bits,long)))
        pos+=k
    h=len(runs)+1
    points,specs=assemble(records,True)
    x,y,z=points[h-1]
    return ([(0,0,z) for z in range(-lead,0)]+expand(points[:h],specs[:h-1],runs)+
            [(x,y,z-i-1) for i in range(tail)])


def solve(s):
    best=previous(s)
    if s.count('H')>=141:
        best=max([best,switched(s)],key=lambda w:score(s,w))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
