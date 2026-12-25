"""S132. Check relaxed run choices, retained sites, graph repairs and solver walks."""
from collections import Counter
from itertools import groupby
from random import Random
from subprocess import check_output
from audit_concentration import C,check_walk
from audit_blocked import exercise,matches
from audit_lift import audit
from concentration import RETAIN_TARGETS,improve
from sparse import ceiling
import swing


def tables(limit=34):
    # Convert each raw incidence table into an independent minimum for
    # every allowance on marked doubles and every incidence requirement.
    first=check_output([".scratch/coarse_units",str(limit)],text=True).splitlines()
    second=check_output([".scratch/coarse_edges",str(limit)],text=True).splitlines()
    assert len(first)==len(second)==limit+1
    checked=0
    for q,(l,r) in enumerate(zip(first,second)):
        n,_,*costs=map(int,l.split())
        m,_,*entries=map(int,r.split())
        assert q==n==m
        raw=list(zip(entries[::3],entries[1::3],entries[2::3],strict=True))
        for i,v in enumerate(costs):
            x,p=divmod(i,q+1)
            assert v==min(c for d,t,c in raw if d<=x and t>=q-p)
            checked+=1
    print("common incidence bounds",checked,flush=True)


def grouping(sites):
    out=[]
    for _,items in groupby(enumerate(sorted(sites)),lambda it:it[1]-2*it[0]):
        seq=[v for _,v in items]
        if len(seq)%2:
            out.append((seq.pop(0),))
        out.extend(zip(seq[::2],seq[1::2]))
    return out


def identify(X,Y):
    labels={}
    h=sorted(X|Y)
    k=next(i for i,v in enumerate(h) if (h[i-1]-v)%2)
    for i,(_,part) in enumerate(groupby(h[k:]+h[:k],lambda v:v%2)):
        for v in part:
            labels[v]=i
    return labels


def subsets(sites,labels):
    rows={(0,frozenset())}
    for v in sites:
        rows.update([(n+1,r|{labels[v]}) for n,r in rows])
    return {(n,len(r)) for n,r in rows}


def short(n=13):
    tested=Counter()
    for mask in range(1<<n):
        H={i for i in range(n) if mask>>i&1}
        I={v for v in H if not H.intersection((v-1,v+1))}
        for p in (0,1):
            X={v for v in H if v%2==p}
            Y=H-X
            if not X or not Y:
                continue
            labels=identify(X,Y)
            units=grouping(Y)
            centers=set()
            for v in sorted(X):
                if v-2 not in centers:
                    centers.add(v)
            a,b=len(centers),len(units)
            assert a==len(grouping(X))
            touches={v:Y.intersection((v-1,v+1)) for v in centers}
            p0=sum(map(len,touches.values()))
            u=sum(v+1 in H for v in H)
            designated={g[-1] for g in units}
            blocked=centers-I
            free=centers&I
            candidates={v for v in blocked if not touches[v]&designated}
            assert all(len(touches[v])==1 for v in candidates)
            drop=set().union(*(touches[v] for v in candidates))
            assert len(drop)==len(candidates)
            assert grouping(Y-drop)==[tuple(v for v in g if v not in drop) for g in units]
            assert all(not (Y-drop).intersection((v-1,v+1)) for v in candidates|free)
            tested["orientations"]+=1
            tested["retained"]+=len(candidates)
            for F,Q in subsets(I&Y,labels):
                assert p0<=len(Y)-F
                assert 2*len(X-centers-I)>=u-len(Y)+F
                assert len(designated&I)>=(F-Q+1)//2
                assert len(candidates)+len(free)>=a-b+(F-Q+1)//2
                for E,P in subsets(I&X,labels):
                    assert P-Q<=min(len(Y)-F,b-(F+1)//2)
                    assert Q-P<=min(len(X)-E,a-(E+1)//2)
                    tested["relaxed choices"]+=1
    print("short words",dict(tested),flush=True)


def demotions(rng):
    # Five doubles flanked on both sides, one with a right neighbor,
    # one with a left neighbor. The other 12 centers are free.
    for trial in range(32):
        pos=-7
        X,Y=set(),set()
        def place(parity):
            nonlocal pos
            pos+=rng.choice((7,9,11))
            pos+=(pos-parity)%2
            return pos
        jobs=["both"]*5+["right","left","free","rest"]
        rng.shuffle(jobs)
        for job in jobs:
            if job=="free":
                for _ in range(12):
                    X.add(place(0))
            elif job=="rest":
                # Nine units with a leading singleton.
                base=place(1)
                Y.update(range(base,base+34,2))
                pos+=32
            else:
                base=place(1)
                Y.update((base,base+2))
                if job!="right":
                    X.add(base-1)
                if job!="left":
                    X.add(base+3)
                if job=="left":
                    drop=base
                pos+=3
        assert min(X|Y)>=0 and len(X)==24 and len(Y)==31
        units=grouping(Y)
        assert len(units)==16
        isolated={v for v in Y if not X.intersection((v-1,v+1))}
        labels=identify(X,Y)
        assert 8+(len(isolated)-len({labels[v] for v in isolated})+1)//2>=13
        def free(sites):
            return {v for v in X if not sites.intersection((v-1,v+1))}
        assert len(free(Y))==12
        retained=Y-{drop}
        assert len(free(retained))==13
        assert sorted(map(len,grouping(retained)))==[1]*2+[2]*14
        def word(sites):
            return "".join("H" if v in sites else "P" for v in range(pos+1))
        kept=word(retained|free(retained))
        weight,plan=swing.search(kept)
        assert weight>=46
        walk=swing.fold(kept,plan)
        assert check_walk(word(X|Y),walk)>=check_walk(kept,walk)>=23
        C["demotions"]+=1
    print("demotions",dict(C),flush=True)


def equal_counts():
    # At U=64 all ties have x X doubles and x+1 Y doubles.
    # Fill a prefix with consecutive H and put all other units in
    # random order with gaps. Both ends are on the smaller parity.
    rng=Random(133)
    for x in range(16):
        for prefix in sorted({0,x//2,x}):
            units=([(0,2)]*(x-prefix)+[(0,1)]*(30-2*x)
                   +[(1,2)]*(x+1-prefix)+[(1,1)]*(30-2*x))
            rng.shuffle(units)
            if not prefix and units[0][0]:
                i=next(i for i,t in enumerate(units) if t[0]==0)
                units[i],units[0]=units[0],units[i]
            sites=[set(range(p,4*prefix,2)) for p in range(2)]
            u=4*prefix-1 if prefix else -3
            for parity,size in units+[(0,1)]:
                u+=3
                u+=(u-parity)%2
                sites[parity].add(u)
                if size==2:
                    u+=2
                    sites[parity].add(u)
            w="".join("H" if i in sites[i%2] else "P" for i in range(u+1))
            assert list(map(len,sites))==[31,32] and ceiling(w)==64
            assert all(len(grouping(t))==31-x for t in sites)
            for word in (w,w[::-1]):
                assert check_walk(word,improve(word,[(i,0) for i in range(len(w))]))>=23
                C["tied counts"]+=1
    print("tied counts",dict(C),flush=True)


def graph(rng):
    with open(".scratch/sixteen.words") as source:
        cases=[w.strip() for w in source]
    assert len(cases)==64890
    for w in cases[:3]+["XXXXXYYXXYYXXYXXXXYYYYYYYYYYY"]+rng.sample(cases,20):
        assert not matches(w,12)
        for j in range(5):
            exercise(w,rng,j,12,2,24)
    assert C["need 1"] and C["need 2"] and C["across"] and C["both"] and C["inside"]
    print("graph repairs",dict(C),flush=True)


if __name__=="__main__":
    rng=Random(132)
    tables()
    short()
    demotions(rng)
    graph(rng)
    equal_counts()
    audit(RETAIN_TARGETS,(43,125),132,tuple(RETAIN_TARGETS),(64,65,66,96))
