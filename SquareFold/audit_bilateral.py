"""Independent contact recounts, product checks and adversarial tests of S82."""
from collections import Counter
from itertools import product
from random import Random

import bilateral as b

stats = Counter()


def recount(word,walk):
    assert len(walk)==len(word) and len(set(walk))==len(walk)
    def touches(u,v):
        return abs(u[0]-v[0])+abs(u[1]-v[1])==1
    assert all(touches(u,v) for u,v in zip(walk,walk[1:]))
    h = {p:i for i,p in enumerate(walk) if word[i]=="H"}
    edges = {tuple(sorted((i,h[q]))) for (x,y),i in h.items()
             for q in ((x+1,y),(x,y+1)) if q in h and abs(h[q]-i)>1}
    stats['walks'] += 1
    stats['contacts'] += len(edges)
    return edges


def verify(w,X,Y):
    n = len(w)+4+len(w)%2
    a = b.groups(X)
    c = b.groups(Y[::-1])
    hist = Counter()
    for plan in b.cuts(a,c):
        hist.update(plan)
        if (plan[-1][1][-1]-plan[-1][0][-1])%n in (1,n-1,n-3):
            plan.pop()
        if not plan:
            continue
        promised,steps = b.schedule(plan,n)
        assert 2*promised >= sum(len(p)+len(q)+1+(len(p)==len(q)==2)
                                 for p,q in plan)-2
        edges = recount(w,b.draw(w,steps))
        claim = set()
        for s,x,y,z,kind,out in steps:
            stats[kind] += 1
            if kind not in ('opening','vertical opening'):
                i,j = last if s==1 else last[::-1]
                if kind in ('right','share'):
                    claim.add(tuple(sorted((x,j))))
                elif kind=='left':
                    claim.add(tuple(sorted((i,y))))
            claim.add(tuple(sorted((x,y))))
            claim.add(tuple(sorted((x,z))))
            last = (x,z) if s==1 else (z,x)
        assert len(claim)==promised
        assert len(claim-edges)<=1 and all(i+1==j for i,j in claim-edges)
        stats['schedules'] += 1
    assert hist==Counter(product(a,c))
    stats['ordered pairs'] += len(hist)


def test(w,full):
    X,Y = b.sample(w)
    m = len(X)
    if full:
        verify(w,X,Y)
    result = len(recount(w,b.candidate(w)))
    assert 1500*(result+5)>=1003*m
    if 'HH' not in w:
        assert 100*(result+1)>=69*m
    stats['inputs'] += 1
    if m==0:
        return
    x,y = (
        m-len(b.groups(X)),m-len(b.groups(Y)))
    U,V = m-x,m-y
    z,walk = b.symmetric(w,X,Y)
    assert len(recount(w,walk))>=z
    assert 2*(U+V)*(z+(5 if 'HH' in w else 1))>=3*m*m-2*m*(x+y)+2*x*y
    centers,pairs = b.thin(X,Y)
    assert (len(centers),len(pairs))==(U,y)
    if not pairs:
        return
    sites = {p for g in pairs for p in g}
    adj = [sum(j in sites for j in (i-1,i+1)) for i in centers]
    E,T = adj.count(1),adj.count(2)
    if 55*(x+2*(m-2*y)) < 2*m:
        stats['few adjacent' if 1000*(E+T)<=207*m else 'many adjacent'] += 1
    j = len(w)-1
    results = []
    for word,aa,dd in ((w,centers,pairs),(w[::-1],[j-i for i in centers[::-1]],
                              [(j-z,j-y) for y,z in reversed(pairs)])):
        a,walk = b.marked(word,aa,dd)
        results.append(a)
        assert len(recount(word,walk))>=a
    assert 2*(U+y)*(max(results)+5)>=4*U*y+max(T*T,U*E)


def fixture(m,p,t,h,side=0):
    # m X's and m Y's. t middle X's and h exterior X's near the Y pairs.
    char = ['P']*(14*m+1)
    for i in range(m//2):
        j = 10*i+3
        char[j]=char[j+2]='H'
        if i<t:
            char[j+1]='H'
        elif i<t+h:
            char[j-1 if (side==0 or (side==2 and i%2)) else j+3]='H'
    for i in range(m-t-h):
        char[6*m+4*i-2*min(i,p)]='H'
    return ''.join(char)


def long_arms(rng):
    def arm(k):
        out = []
        i = 0
        for _ in range(k):
            unit = rng.choice(("L","S","T"))
            i += 2 if unit=="T" else rng.choice([4,4,6,10,44])
            out.append((i,) if unit=="L" else (i,i+2))
            i = out[-1][-1]
        return out

    for _ in range(650):
        k = rng.randint(1,65)
        a,c = arm(k),arm(k)
        z = a[-1][-1]+c[-1][-1]+rng.choice([3,5,17])
        c = [tuple(z-i for i in g) for g in c]
        # Open the circular chain in the inner cap, leaving an outer unit edge.
        start = a[0][0]
        end = c[0][0]
        inside = a[-1][-1]+1
        def shift(i):
            return (i-inside)%(end-start+1)
        def convert(arm):
            return [tuple(map(shift,g)) for g in arm]
        plan = list(zip(convert(a),convert(c)))
        hs = {t for pair in plan for g in pair for t in g}
        w = "".join("H" if i in hs else "P" for i in range(end-start+1))
        value,steps = b.schedule(plan,len(w)+4)
        assert 2*value >= sum(b.price(*p) for p in plan)-2
        edges = recount(w,b.draw(w,steps))
        assert len(edges)>=value-1
        stats["long schedules"] += 1


def arithmetic():
    # Check each possible pair inventory, using the extremal real-valued
    # counts of adjacent sites at the boundaries, in integer arithmetic.
    for m in range(1,501):
        for y in range(m//2+1):
            B = m-y
            for x in range(y+1):
                A = m-x
                W = 3*m*m-2*m*(x+y)+2*x*y
                if 50*W < 69*m*(A+B):
                    assert x < y
                    assert 25*(2*A*(3*m-2*y)-4*B*B+(m-2*y)**2)>=69*m*A
                if 55*(x+2*(m-2*y))>=2*m:
                    assert 750*W>=1003*m*(A+B)
                else:
                    a = 1000*A-207*m
                    assert a>1000*y and (3000*y-1003*m)*a >= 1500000*y*y
                    gain = min((175*m)**2,A*32000*m)
                    assert 1500*(4000000*A*y+gain)>=2000000*1003*m*(A+y)
                stats["inventories"] += 1


def main():
    rng = Random(82135)
    for n in range(12):
        for letters in product("HP",repeat=n):
            test("".join(letters),n<=10)
    for i in range(320):
        s = ''.join(rng.choices("HP", weights=(rng.randint(1,7),3), k=rng.randint(7,100)))
        test(s if i%3 else s.replace("H","HP"),i%8==0)
    for m in (28,56,110,160):
        for p in (0,m//28):
            for t,h in ((0,0),(m//4,0),(0,m//4),(m//5,m//8),(m//2,0)):
                for side in range(3):
                    test(fixture(m,p,t,h,side),False)
    long_arms(rng)
    arithmetic()
    print(dict(stats))


if __name__=="__main__":
    main()
