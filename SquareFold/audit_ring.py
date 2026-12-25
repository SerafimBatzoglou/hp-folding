"""S134. Reconstruct cyclic marks from word indices and validate physical walks."""
from random import Random
from audit_concentration import C,check_walk
from audit_lift import audit
from audit_open_cycle import reference,h,words
from audit_retain import tables
from check_inner_counts import bound
from concentration import RING_TARGETS,improve
from coupled_marks import fold
from open_cycle import enhanced,marked_plans,plans,units
from solve import best
from sparse import ceiling


def credit(X,Y,n):
    # Classify each unit by incoming HH incidences, independent of solver labels.
    owner={v:g for arm in (X,Y) for g in arm for v in g}
    x={v for g in X for v in g}
    y=set(owner)-x
    edges=[(v,(v-1)%n) for v in x if (v-1)%n in y]
    marked={v for e in edges for v in e}
    def inventory(arm,sites,step):
        f=c=i=A=0
        for g in arm:
            if len(g)==2 and g[1] in marked:
                if g[0] in marked:
                    f+=1
                else:
                    i+=1
            elif g[0] in marked:
                if (g[0]-2*step)%n in sites:
                    c+=1
                else:
                    A+=1
        return f,c,i,A
    left,right=inventory(X,x,1),inventory(Y,y,-1)
    q=len(edges)
    z=sum(owner[u][0]!=u and owner[v][0]!=v for u,v in edges)
    starts={g[0] for g in X if len(g)==2 and (g[0]+1)%n in y
            and len(owner[(g[0]+1)%n])==2 and owner[(g[0]+1)%n][0]==(g[0]+1)%n}
    if len(starts)==left[0]==right[0]>0 and not any(left[1::2]+right[1::2]):
        assert any((p-4)%n not in starts for p in starts)
        C["broken orbits"]+=1
    val=bound(q,left,right,z,len(starts))
    assert val is not None
    return max(val,(7*q*q-32*q+15)//16)


def circle(w):
    C["circles"]+=1
    n=len(w)
    m=w.count("H")//2
    walk=enhanced(w)
    v=check_walk(w,walk)
    assert sum(abs(a-b) for a,b in zip(walk[0],walk[-1]))==1
    if n==2*m:
        assert v==m-1
        return
    sets=[{i for i in range(p,n,2) if w[i]=="H"} for p in (0,1)]
    for arm in sets:
        padded=sum(i-2 not in arm for i in arm)
        linear=0
        for i in arm:
            if i-2 not in arm:
                j=i
                while j in arm:
                    j+=2
                linear+=(j-i)//4
        assert padded
        for d in (1,-1):
            ref=reference(arm,n,d)
            assert set(units(arm,n,d))==ref
            assert m-len(ref) in (linear,linear+1)
            C["wrap doubles"]+=sum(len(g)==2 and abs(g[1]-g[0])!=2 for g in ref)
    X,Y=sorted(sets,key=lambda s:-len(reference(s,n,1)))
    a,b=len(reference(X,n,1)),len(reference(Y,n,1))
    u=sum(w[i]==w[i-1]=="H" for i in range(n))
    base=m*m+2*a*b-a-b-2*u
    p=max(0,u-2*(m-a))
    delta=max(0,a+b-(2*a-m)*(2*b-m))
    ordinary=max(row[0] for row in plans(w))
    assert 2*(a+b)*(ordinary-1)>=base+delta+h(p//2,m-a)+h(p-p//2,m-a)
    marked=list(marked_plans(w))
    for step in (1,-1):
        arms=({n-1-i for i in arm} for arm in (X,Y)) if step<0 else (X,Y)
        A,B=arms
        gain=credit(reference(A,n,1),reference(B,n,-1),n)
        best_marked=max((val for val,s,_,_ in marked if s==step),default=0)
        assert 2*(a+b)*max(2,best_marked-1)>=base+gain
        C["readings"]+=1
    assert v>=max(ordinary,max(row[0] for row in marked))
    C["strict plan gains"]+=max(row[0] for row in marked)>ordinary
    if n<=14:
        for val,s,charge,plan in marked:
            draw=fold(w[::s],charge,plan,joined=True)[::s]
            assert check_walk(w,draw)>=val
            C["small marked plans"]+=1


def cycles():
    for w in words():
        if len(w)>14:
            break
        circle(w)
    print("small circles",dict(C),flush=True)
    rng=Random(134)
    for half in (30,31,32,34,38,45,56,72,95,156):
        n=2*half
        for t in range(1 if half==30 else 16):
            H={0,n-1}
            for p in (0,1):
                side=list(range(2-p,n-1,2))
                H.update(rng.sample(side,29) if t else side[:29])
            w="".join("H" if i in H else "P" for i in range(n))
            circle(w)
            step=improve(w,[(i,0) for i in range(n)])
            assert check_walk(w,step)>=22
            C["capacity 61"]+=1
            if not t:
                for variant in (w,"P"+w,w+"P","P"+w+"P"):
                    assert ceiling(variant)==60+int(variant==w)
                    assert check_walk(variant,best(variant))>=21+int(variant==w)
                    C["end tests"]+=1
    assert C["strict plan gains"] and C["wrap doubles"] and C["broken orbits"]
    print("including capacity 61",dict(C),flush=True)


if __name__=="__main__":
    cycles()
    audit(RING_TARGETS,(31,90),134,tuple(RING_TARGETS),(61,62,63,122))
    tables(42)
