"""S122. Independent eligibility, physical coordinates and short-switch tests."""
from collections import Counter
from itertools import product
from random import Random

from mixed_partners import select
from spare_partners import prepare, fold, improve
from solve import best
from sparse import ceiling

stats = Counter()
rng = Random(1223)


def rating(selected,p):
    if any(v-u<2 for u,v in zip(selected,selected[1:])):
        return 0
    x = {i for i in selected if i%2==p}
    if not x or any(i+2 in x and i+4 in x for i in x):
        return 0
    y = set(selected)-x
    sizes = {}
    for i in sorted(y):
        if i-2 not in y:
            j = i
        sizes[j] = sizes.get(j,0)+1
    if 1 in sizes.values():
        return 0
    # Mark the two endpoints of every 2,2 or 2,3,2 in the periodic list.
    light = set()
    h = list(sizes)
    for i,k in enumerate(h):
        if sizes[k]==2:
            t = (i+1)%len(h)
            if sizes[h[t]]==3:
                t = (t+1)%len(h)
            if sizes[h[t]]==2:
                light.update([k,k+2,h[t],h[t]+2])
    barriers = x|light
    for j,i in enumerate(selected):
        if i in barriers:
            a = 1
            while selected[(j+a)%len(selected)] not in barriers:
                a += 1
            if a%2==0:
                return 0
    return min(len(x),len(y))


def subset(w,p):
    sites = [i for i,c in enumerate(w) if c=="H"]
    ans = 0
    for b in range(1<<len(sites)):
        if b.bit_count()>=2*ans+2:
            ans = max(ans,rating([i for k,i in enumerate(sites) if b>>k&1],p))
    z,pieces = select(w,p,short_exits=True)
    assert rating([i for _,g in pieces for i in g],p)==ans==z,(w,p,ans,z)
    stats["selection optima"] += 1


def verify(w,walk):
    assert len(w)==len(walk)==len(set(walk))
    occ = {}
    score = 0
    for i,(x,y) in enumerate(walk):
        neighbors = ((x-1,y),(x+1,y),(x,y-1),(x,y+1))
        assert not i or walk[i-1] in neighbors
        if w[i]=="H":
            score += sum(q in occ and i-occ[q]>1 for q in neighbors)
            occ[x,y] = i
    return score


def physical(w,p,pieces,z):
    h = [i for _,g in pieces for i in g]
    assert all(w[i]=="H" for i in h) and rating(h,p)==z
    charge,plan,mode = prepare(pieces)
    stats[mode] += 1
    if z<3:
        return
    seq = [i for a,b in plan for i in a]+[j for a,b in reversed(plan) for j in reversed(b)]
    assert len(set(seq))==len(seq) and set(seq)<=set(h)
    assert sum(i>j for i,j in zip(seq,seq[1:]+seq[:1]))==1
    n = len(w)+4+len(w)%2
    for (a,b),(c,d) in zip(plan,plan[1:]):
        if a[0]%2==c[0]%2:
            continue
        stats["changes"] += 1
        # When X is on the first arm, Y is read backwards.
        gap = (b[-1]-d[0])%n if a[0]%2==p else (c[0]-a[-1])%n
        if len(a)==len(b)==2 and mode=="mixed":
            stats["protected exits"] += 1
            assert gap>=5,(w,p,plan,gap)
        if gap==3:
            stats["other short exits"] += 1
    got,walk = fold(w,pieces)
    assert got==charge and 2*charge>=3*(z+1)
    assert 2*verify(w,walk)>=charge
    stats["physical folds"] += 1


def placed(profile):
    # A cut through any part of a Y run can straddle the padding.
    cut = rng.randrange(len(profile))
    pieces = []
    pos = rng.randrange(2)
    for role,k in profile[cut:]+profile[:cut]:
        if pieces:
            before,sites = pieces[-1]
            gap = 3 if (role=="X")!=(before=="X") else 4
            pos = sites[-1]+gap+rng.choice((0,0,0,0,2,6))
        pieces.append((role,tuple(range(pos,pos+2*k,2))))
    h = {i for _,g in pieces for i in g}
    p = next(g[0]%2 for c,g in pieces if c=="X")
    w = "".join("H" if i in h else "P" for i in range(max(h)+1))
    z = min(w[::2].count("H"),w[1::2].count("H"))
    physical(w,p,pieces,z)
    return w,p,z


def random_tests():
    for j in range(480):
        profile = []
        for _ in range(rng.randint(2,7)):
            profile.extend(("X",rng.choice([1,2,2])) for _ in range(rng.randint(1,9)))
            for _ in range(rng.randint(1,2)):
                profile.extend(rng.choice([
                    [("L",2)]*rng.randint(1,4),
                    [("L",2),("H",3),("H",3)],
                    [("H",3),("H",5),("L",2)],
                    [("H",4),("H",2),("H",4)],
                    [("H",3),("H",6),("H",3)],
                ]))
        w,p,z = placed(profile)
        if j<32:
            a,b = select(w,p,short_exits=True)
            assert a==z
            physical(w,p,b,a)
            v = "".join("H" if rng.randrange(18)==0 else c for c in w)
            a,b = select(v,p,short_exits=True)
            assert a>=z
            physical(v,p,b,a)
    for k in range(3,18):
        for s in range((k+1)//2+1):
            # A single heavy pair surrounded by light pairs would be
            # classified light. Large heavy stretches begin at size four.
            if s!=1:
                placed([("X",1)]*k+([("H",2*s)] if s else [])+[("L",2)]*((k+1)//2-s))


def exact_gaps():
    # Repetition with short exits in both readings. First and last pairs
    # light. In a single copy use 10 X sites and 10 Y sites.
    profile = [("X",2),("X",1),("X",2),("X",2),("X",1),("X",2),
               ("L",2),("H",3),("H",3),("L",2)]
    for k in (1,2,3,6,8):
        h = []
        for role,size in profile*k:
            first = h[-1]+(4 if h[-1]%2==(role!="X") else 3) if h else 0
            h.extend(range(first,first+2*size,2))
        w = "".join("H" if i in h else "P" for i in range(h[-1]+1))
        a,b = select(w,0,short_exits=True)
        assert a==10*k and select(w,0)[0]<a
        physical(w,0,b,a)
        if k<=2:
            for word in (w,w[::-1]):
                assert 8*verify(word,best(word))>=3*ceiling(word)
                assert 8*verify(word,improve(word,[(i,0) for i in range(len(word))]))>=3*ceiling(word)
                stats["solver tests"] += 1


if __name__=="__main__":
    for a in product("HP",repeat=10):
        for p in (0,1):
            subset("".join(a),p)
    for _ in range(80):
        h = [0]
        for _ in range(rng.randint(7,12)):
            h.append(h[-1]+rng.choice([1,2,2,2,3,3,4]))
        for p in (0,1):
            subset("".join("H" if i in h else "P" for i in range(h[-1]+1)),p)
    exact_gaps()
    random_tests()
    assert min(stats[q] for q in ("protected exits","heavy","light","mixed","other short exits"))>0
    print(dict(stats))
