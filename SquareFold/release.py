"""S143. Bounds and witnesses for freeing X centers by regrouping Y."""
from dataclasses import dataclass


def clusters(sites):
    groups=[]
    for i in sorted(sites):
        if not groups or i!=groups[-1][-1]+2:
            groups.append([])
        groups[-1].append(i)
    return groups


def units(sites):
    for g in clusters(sites):
        if len(g)%2:
            yield (g[0],)
        for i in range(len(g)%2,len(g),2):
            yield (g[i],g[i+1])


@dataclass(frozen=True)
class Inventory:
    N:int
    L:int
    x:int
    y:int
    E:int
    F:int
    Q:int
    d:int

    @property
    def a(self):
        return self.N-self.x

    @property
    def b(self):
        return self.L-self.y

    def thresholds(self):
        """Lower bounds on initially free centers and two types of releases."""
        a,b=self.a,self.b
        T=max(0,self.E-self.d,a-self.L+self.F)
        D=a-b+(self.F-self.Q+1)//2
        J=a-(self.L-self.F+min(2*(b-self.y),b))//2
        return T,D,J

    def guarantee(self,c):
        """Simultaneous lower bounds on retained units and doubles."""
        assert 0<=c<=self.a
        T,D,J=self.thresholds()
        n=max(0,c-T)
        loss=max(0,c-max(T,D,J))
        sites=min(n+loss,max(n,2*(c-self.a)+self.L-self.F))
        return max(0,self.b-loss),max(0,self.y-sites)


def inventory(X,Y):
    """X,Y are nonempty sets of H indices of opposite parities, before padding."""
    assert X and Y and len({i%2 for i in X})==len({i%2 for i in Y})==1
    assert (min(X)-min(Y))%2
    A=sum(i+2 in X for i in X)
    alpha=sum(i+2 in X and i+1 in Y for i in X)
    beta=sum(i+2 in Y and i+1 in X for i in Y)
    u=sum((i-1 in Y)+(i+1 in Y) for i in X)
    x,y=(sum(len(g)//2 for g in clusters(sites)) for sites in (X,Y))
    d=min(A-alpha,x-(alpha+1)//2)
    # Cut at an X. Each interval between successive X sites is one
    # possible Y run, counted only if it contains an isolated Y.
    start=min(X)
    ring=sorted(X|Y)
    split=ring.index(start)
    Q=0
    for v in ring[split:]+ring[:split]:
        if v in X:
            seen=False
        elif not seen and v-1 not in X and v+1 not in X:
            Q+=1
            seen=True
    return Inventory(len(X),len(Y),x,y,len(X)-u+beta,len(Y)-u+alpha,Q,d)


def witness(X,Y,c):
    """Return all fixed centers and a regrouped Y list with >=c free centers."""
    centers={v for g in clusters(X) for v in g[::2]}
    assert 0<=c<=len(centers)
    hits={v:Y.intersection((v-1,v+1)) for v in centers}
    blocked={v for v in centers if hits[v]}
    n=max(0,c-len(centers)+len(blocked))
    # Two alternative collections of one-hit centers. Do not add them.
    first={g[0] for g in units(Y) if len(g)==2}
    old={v for v in blocked if hits[v]<=first}
    endpoints={next(iter(hits[v])):v for v in blocked if len(hits[v])==1}
    new=set()
    for g in clusters(Y):
        if len(g)%2==0:
            for i in (g[0],g[-1]):
                if i in endpoints:
                    new.add(endpoints[i])
                    break
    chosen=max((old,new),key=len)
    order=sorted(blocked,key=lambda v:(v not in chosen,len(hits[v]),v))
    kept=Y.difference(*(hits[v] for v in order[:n]))
    return centers,list(units(kept))


def strict_score(c,z,w):
    """S63 strict matching and S83 charges, including trivial small counts."""
    assert 0<=w<=z and c>=0
    B,A=sorted((c,z))
    h=B if B<=1 else B-(B*(B-1)+2*A-1)//(2*A)+1
    return (4*h-min(h,z-w))//2
