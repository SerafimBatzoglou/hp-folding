"""S143. Independent accounting, literal removals and full lattice walks."""
from collections import Counter
from itertools import chain
from random import Random

from audit_concentration import check_walk
from audit_retain import grouping,identify
from audit_rays import check,draw
from release import Inventory,inventory,strict_score,witness
import swing


def count_units(sites):
    # Match greedily from the left end of each remaining chain.
    end=-5
    doubles=0
    for v in sorted(sites):
        if v==end+2:
            doubles+=1
            end=-5
        else:
            end=v
    return len(sites)-doubles,doubles


def check_indices(X,Y,C):
    I={i for i in X|Y if not {i-1,i+1} & (X|Y)}
    labels=identify(X,Y)
    centers=set()
    for i in sorted(X):
        if i-2 not in centers:
            centers.add(i)
    a,x=count_units(X)
    b,y=count_units(Y)
    assert len(centers)==a
    miss=len((I&X)-centers)
    holes={v+1 for v in X if v+2 in X and v+1 not in Y}
    triples={v for v in Y if v-1 in X and v+1 in X}
    d=min(len(holes),x-(len(triples)+1)//2)
    assert miss<=d
    E,F,Q=len(I&X),len(I&Y),len({labels[i] for i in I&Y})
    row=inventory(X,Y)
    assert row==Inventory(len(X),len(Y),x,y,E,F,Q,d)
    T,D,J=row.thresholds()
    t=len(centers&I)
    assert t>=T
    C["orientations"]+=1
    C["better d"]+=d<x-(len(triples)+1)//2
    C["new threshold"]+=J>max(t,D)
    for c in range(t,a+1):
        fixed,groups=witness(X,Y,c)
        kept=set(chain.from_iterable(groups))
        assert kept<=Y and fixed==centers and groups==grouping(kept)
        free={i for i in centers if i-1 not in kept and i+1 not in kept}
        assert len(free)==c and Y-kept=={j for j in Y if j-1 in free or j+1 in free}
        z,w=row.guarantee(c)
        actual,pairs=count_units(kept)
        assert actual>=z and pairs>=w
        C["requests"]+=1
        C["two-hit requests"]+=len(Y-kept)>c-t
        C["unit loss"]+=actual<b
        C["zero loss beyond D"]+=c>max(t,D) and z==b


def short(n=14):
    C=Counter()
    for mask in range(1<<n):
        H={j for j in range(n) if mask>>j&1}
        X={j for j in H if j%2==0}
        if X and H-X:
            check_indices(X,H-X,C)
            check_indices(H-X,X,C)
    print("all words at length",n,dict(C),flush=True)


def abstract(limit=20):
    # Instead of the closed forms, enumerate the unknown initial number free,
    # one- and two-hit centers, and the minimum number of privileged releases.
    checks=0
    for a in range(1,limit+1):
        for T in range(a+1):
            for D in range(T,a+1): # larger of the two thresholds and T
                for budget in range(a-T,2*a+1):
                    for c in range(T+1,a+1):
                        n=c-T
                        loss=max(0,c-D)
                        cap=min(n+loss,max(n,budget-2*(a-c)))
                        worst=worst_units=0
                        for t in range(T,c):
                            privileged=max(0,D-t)
                            for both in range(a-t-privileged+1):
                                if a-t+both>budget:
                                    break
                                # Take the cheapest c-t centers.
                                singles=a-t-both
                                gone=c-t+max(0,c-t-singles)
                                worst=max(worst,gone)
                                worst_units=max(worst_units,c-t-privileged)
                        assert (worst,worst_units)==(cap,loss)
                        checks+=1
    print("abstract maxima",checks,flush=True)


def trial(X,Y,c,rng,target=None):
    data=inventory(X,Y)
    b,y=data.guarantee(c)
    fixed,groups=witness(X,Y,c)
    kept=set(chain.from_iterable(groups))
    assert len(groups)>=b and sum(len(g)==2 for g in groups)>=y
    if target:
        assert (data.N,data.L,data.a)==(27,28,23)
        assert max(data.thresholds()[:2])==12
        assert (b,y)==target
        assert c==13 and b==14 and y>=12
        needed=21
    else:
        needed=strict_score(c,b,min(y,b))
    positions=fixed|kept
    original=X|Y
    length=max(original)+1
    # Restore omitted H sites and sometimes add more H's outside the proof.
    if not target:
        original=original|{i for i in range(length) if rng.randrange(13)==0}
    def word(h):
        return "".join("H" if i in h else "P" for i in range(length))
    weight,plan=swing.search(word(positions))
    assert weight//2>=needed
    walk=swing.fold(word(positions),plan)
    value=check_walk(word(positions),walk)
    full=check_walk(word(original),walk)
    assert full>=value>=weight//2
    return full


def drawings():
    rng=Random(143)
    examples=[]
    for case in (0,1):
        X={20*j for j in range(12)}|{20*j+2 for j in range(4)}
        if not case:
            Y={20*j+k for j in range(14) for k in (5,7)}
            X.update(20*j+8 for j in range(11))
        else:
            Y={20*j+5 for j in range(15)}|{20*j+7 for j in range(13)}
            X.update(20*j+6 for j in [*range(9),13,14])
        examples.append(trial(X,Y,13,rng,(14,13-case)))
    values=[]
    for _ in range(192):
        H={i for i in range(rng.randrange(30,101)) if rng.randrange(7)<4}
        p=rng.randrange(2)
        X={i for i in H if i%2==p}
        Y=H-X
        assert X and Y
        row=inventory(X,Y)
        t=sum(not Y.intersection((v-1,v+1)) for v in witness(X,Y,0)[0])
        c=rng.randint(max(1,min(t+1,row.a)),row.a)
        values.append(trial(X,Y,c,rng))
    print("walks",len(examples)+len(values),"examples",examples,"other contacts",sum(values),flush=True)


def shard_zero():
    failed="2224222422242223222222211111111111111111111222222221"
    base="2222222222222223222222211111111111111111111222222221"
    bounds=check([failed,base])
    assert bounds==[28,31]
    rng=Random(143)
    physical=[list(draw(w,v,rng)) for w,v in zip([failed,base],bounds)]
    print("S110 group 0",bounds,"walks",physical,flush=True)


if __name__=="__main__":
    short()
    abstract()
    drawings()
    shard_zero()
