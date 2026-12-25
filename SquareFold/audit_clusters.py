"""S66. Check the direction choice and counts on entire short flanks."""

from collections import Counter
from random import Random

from check_joined import recount
from check_selection import ok, literal
from hook_pairs import draw, fold, realize
from priced import both, units, blocks, maximum
from selection import eligible, frontier, guaranteed, optimize


def allowed(w,p,joined,c):
    n = len(w) if joined else len(w)+4+len(w)%2
    actual = frontier(w,p,joined)
    target = literal(w,p,joined)
    assert {x:y for x,(y,_) in actual.items()} == target
    for x,(y,trace) in actual.items():
        h = []
        while trace is not None:
            i,trace=trace
            h.append(i)
        h.reverse()
        assert eligible(h,p,n) and ok(h,p,n,True)
        assert len(h)==x+y and sum(i%2==p for i in h)==x
        c["new traces"] += not ok(h,p,n)
    c["subset tables"] += 1


def small(rng,c):
    # Force the rare 3,2,3 triple, sometimes crossing the unpadded seam.
    for k in range(160):
        a = 0 if k%3 else 3
        h = set(range(a,6,2)) if a else {1,3,5}
        h |= {5,8,10,13,15,17}
        h -= {rng.choice([1,3,15,17,-1])}
        h |= set(rng.sample(range(19),rng.randrange(4)))
        if k%2:
            n = 20
            q = rng.choice([5,10,13,15])
            h = {(i-q)%n for i in h} | {0,n-1}
        else:
            n = 19
        w = "".join("H" if i in h else "P" for i in range(n))
        allowed(w,0,k%2,c)
        allowed(w,1,k%2,c)


def word(rng, count, exception):
    # Each tight pair has its own two neighboring clusters, separated
    # from the neighboring example by a gap of at least four on Y.
    h = []
    for j in range(count):
        pos = h[-1]+rng.choice([4,6,10]) if h else rng.randrange(2)
        if j and rng.randrange(2):
            start=pos+1
            h += [start+4*i for i in range(rng.randint(1,6))]
            pos=h[-1]+rng.choice([3,5,7])
        a = 2*rng.randint(1,3)-(exception==2*j)
        b = 2*rng.randint(1,3)-(exception==2*j+1)
        h += [pos+2*i for i in range(a)]
        pos=h[-1]+3
        h += [pos,pos+2]
        h += [pos+5+2*i for i in range(b)]
    p = 1-h[0]%2
    n = h[-1]+1+rng.randrange(2)
    keep = set(h)
    w = "".join("H" if i in keep else "P" for i in range(n))
    return w,h,p


def matching(w,h,p,joined,c,rng):
    n = len(w) if joined else len(w)+4+len(w)%2
    assert eligible(h,p,n) and ok(h,p,n,True) and not ok(h,p,n)
    u = units(h,p)
    x = sum(t=="X" for t,_ in u)
    g = guaranteed(x,len(h)-x)
    total,pairs=maximum("".join(t for t,_ in u))
    best=fold(w,h,p,joined)
    assert len(recount(w,best)) >= g+joined
    c["full matchings"] += 1
    for k in range(2):
        use = pairs if not k else [t for t in pairs if rng.randrange(5)>0]
        if not use:
            continue
        plan = blocks(u,use)
        price = sum(3+("S" in (u[i][0],u[j][0])) for i,j in use)
        assert k or price==total
        target = price - (len(plan)==1)
        legitimate = 0
        for z in both(plan):
            bad = False
            for j,(s,xx,yy) in enumerate(z):
                if j==0 or j+1==len(z) or len(xx)!=2 or s*(xx[1]-xx[0])%n!=2:
                    continue
                l,r = z[j-1][2][-1], z[j+1][2][0]
                if s*(xx[0]-l)%n!=3 or s*(r-xx[-1])%n!=3:
                    continue
                cluster=1
                ys=z[j+1][2]
                while cluster<len(ys) and s*(ys[cluster]-ys[cluster-1])%n==2:
                    cluster+=1
                bad |= cluster%2==1
                c["short exits"] += 1
            value,moves=realize(w,z,joined)
            if not bad:
                legitimate+=1
                assert 2*value >= target
            walk,claims=draw(w,moves,joined)
            actual=recount(w,walk)
            edges={tuple(sorted(e)) for e in claims}
            assert len(edges)==len(claims)==value and edges <= actual
            if joined:
                assert (0,n-1) in actual-edges
            c["drawings"]+=1
            c["claims"]+=value
        assert legitimate
        c["orientation needed by proof"]+=legitimate==1


def main():
    rng=Random(3298359)
    c=Counter()
    small(rng,c)
    print(c,flush=True)
    for i in range(600):
        t=rng.randint(1,7)
        exc=rng.randrange(2*t) if i%3 else -1
        w,h,p=word(rng,t,exc)
        if i%2:
            # Add free ends without selecting either endpoint.
            w="HPP"+w+"P"*(2+len(w)%2)+"H"
            h=[i+3 for i in h]
            p=1-p
            assert not len(w)%2
        matching(w,h,p,bool(i%2),c,rng)
        if i%15==0 and len(w)<=105:
            v,sites,side,seam=optimize(w)
            x=sum(i%2==p for i in h)
            assert v>=guaranteed(x,len(h)-x)+i%2
            assert len(recount(w,fold(w,sites,side,seam)))>=v
            c["optimized words"]+=1
    print(c)
    assert min(c.values())>0


if __name__=="__main__":
    main()
