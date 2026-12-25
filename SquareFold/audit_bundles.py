"""S75. Check slots, weights, cut accounting, arithmetic and actual drawings."""

from collections import Counter
from itertools import product, combinations
from math import isqrt
from random import Random

from bundles import align, cuts, schedule, bundled
from check_joined import recount
from check_tiles import check
from sparse import realize, ceiling
from boundary_marks import cut_bounds


def brute(a, b, n):
    best = 0
    for k in range(1,min(len(a),len(b))+1):
        for u in combinations(a,k):
            for v in combinations(b,k):
                best = max(best, 2*k+sum(((u[i]-u[i-1])%n==2) == ((v[i-1]-v[i])%n==2)
                                         for i in range(1,k)))
    return best


def local(c):
    def lists():
        for n in range(1,7):
            for seq in product((2,4),repeat=n-1):
                row = [0]
                for d in seq:
                    row.append(row[-1]+d)
                yield row
    for a, b in product(lists(),repeat=2):
        b = [31-z for z in b]
        val, pairs = align(a,b,60)
        assert val == brute(a,b,60)
        assert val == 2*len(pairs)+sum((u-x==2)==(y-v==2) for (x,y),(u,v) in zip(pairs,pairs[1:]))
        c["alignments"] += 1
        c["skip gains"] += val>2*min(len(a),len(b))+sum((u-x==2)==(y-v==2)
                      for (x,y),(u,v) in zip(zip(a,b),zip(a[1:],b[1:])))


def profile(w, arm, sign):
    n = len(w)
    out = {}
    for i, j in zip(arm,arm[1:]+arm[:1]):
        arc = [(i+sign*k)%n for k in range(1,(sign*(j-i))%n or n)]
        inside = tuple(t for t in arc if w[t]=="H" and w[t-1]==w[t+1]=="P")
        long = len(arc)>1
        marks = int(w[arc[0]]=="H")+int(w[arc[-1]]=="H")
        out[i] = long,inside,marks if long else 0,int(not long and marks>0)
    return out


def extra(a,b,n):
    # Independent longest path with all predecessor pairs.
    score = {}
    for i in a:
        for j in b:
            score[i,j] = 2+max([0]+[score[x,y]+(((i-x)%n==2)==((y-j)%n==2))
                           for x,y in score if x!=i and y in b[:b.index(j)]])
    return max(score.values(),default=0)


def examine(word, c, rng):
    hs = [i for i,v in enumerate(word) if v=="H"]
    x,y = sorted(([i for i in hs if i%2==p] for p in (0,1)),key=len,reverse=True)
    a,m,h = len(x),len(y),len(hs)
    if not m:
        return
    y.reverse()
    w = word+"P"*(2+len(word)%2)
    n = len(w)
    left, right = profile(w,x,1),profile(w,y,-1)
    u = sum(w[i+1]=="H" for i in hs)
    r = sum((i-j)%2 for i,j in zip(hs,hs[1:]+hs[:1]))//2
    slots = Counter()
    base = Counter()
    terminals = set()
    total = best = 0
    for shift, pairs in enumerate(cuts(word)):
        basic = [(i,j) for i,j in pairs if i in left]
        base.update(basic)
        if basic:
            terminals.add(basic[-1])
        row = hs[shift:]+hs[:shift]
        assert basic == list(zip([i for i in row[:m] if i in left],
                                 [j for j in reversed(row[m:]) if j in right]))
        indexed = [(i,j) for i,j in pairs if i in right]
        ends = [-1]+[k for k,z in enumerate(pairs) if z in basic]+[len(pairs)]
        for first,last in zip(ends,ends[1:]):
            if last==first+1:
                continue
            i,j = pairs[first+1]
            assert (i,j) in indexed
            aa = next(d[1] for d in left.values() if i in d[1])
            bb = next(d[1] for d in right.values() if j in d[1])
            uu, vv = zip(*pairs[first+1:last])
            assert list(uu)==[i for i in aa if i in uu]
            assert list(vv)==[i for i in bb if i in vv]
            slots[aa,bb] += 1
            c["end insertions" if first<0 or last==len(pairs) else "inner insertions"] += 1
        values = schedule(w,pairs)[0]
        total += sum(values)
        best = max(best,*values)
        c["cuts"] += 1
        if pairs and (h<=14 or rng.randrange(7)==0):
            for t in (0,1):
                values,moves = schedule(w,pairs,trace=t)
                f = 3
                for move in moves:
                    check(move,f)
                    f = move.free
                walk = realize(len(word),pairs,moves)
                edges = recount(word,walk)
                assert len(edges)>=values[t],(word,pairs,t,moves,values,edges)
                c["walks"] += 1
    assert base == Counter(product(x,y))
    assert slots == Counter((b,e) for _,b,_,_ in left.values() if b
                            for _,e,_,_ in right.values() if e)
    if r<2:
        c["one run"] += 1
        return
    assert len(terminals)==h
    p,q = (sum(bool(k[1]) for k in row.values()) for row in (left,right))
    s = min(p,q)
    X,Y = (sum(k[0] for k in row.values()) for row in (left,right))
    A,B = a-X,m-Y
    tx,ty = (sum(k[3] for k in row.values()) for row in (left,right))
    t = min(tx,ty)
    Z = sum(min(len(a1),len(b1)) for a1,b1 in slots)
    W = sum(extra(a1,b1,n) for a1,b1 in slots)
    T = M = 0
    for i,j in product(x,y):
        g,l,b,v = left[i]
        k,o,d,z = right[j]
        if (i,j) in terminals:
            T += (g==k)*(1+int(bool(l or o)))
        else:
            M += (not k)*b+(not g)*d+v*z
    assert T<=min(2*h,2*(X+Y)+2*t)
    assert M>=max(0,B*(u-2*tx-4))+max(0,A*(u-2*ty-4))+max(0,tx*ty-2*t)
    assert W>=2*Z and p*q+W>=3*s*s+2*(m-s-u)
    if not u:
        assert T==2*(X+Y)
    gross = 3*a*m+p*q+p*Y+q*X-m*X-a*Y+2*X*Y+W
    exact = gross-2*u-T+M
    assert total==exact,(word,total,exact,gross,u,T,M,p,q,W,X,Y)
    if max(A,B)>=4:
        assert M-4*u-2*t>=-52
        assert M-2*u-2*t>=-24
        assert total>=3*a*m+3*s*s+(s-2)*(X+Y)-m*X-a*Y+2*X*Y+2*(m-s)-(52 if u else 0)
    assert best>= (total+2*h-1)//(2*h)
    target = (3*ceiling(word)+7)//8
    k = 8 if u else 5
    if m>=17 and (8*s+2*m-k)>0 and (8*s+2*m-k)**2>20*m*m:
        assert total>2*h*(target-1)
        c["density"] += 1
    if m>=17 and 10*s>=3*m+10 and 2*(W-2*p*q)>=s*s:
        assert total>2*h*(target-1)
        c["two layers"] += 1
    if m>=17:
        c["extra certificates"] += total>2*h*(target-1) and max(i[3] for i in cut_bounds(word,hooks=True))<target
        assert len(recount(word,bundled(word)))>=best
    c["identities"] += 1


def arithmetic(c):
    small = {}
    for m in range(17,50001):
        for loss,k in ((0,5),(52,8)):
            low = (isqrt(20*m*m)+k-2*m)//8+1
            for d in (0,1,m,30*m):
                a = m+d
                h = a+m
                g = (3*(2*m+1+(d>0))+7)//8
                for s in (low,m):
                    for x,y in product((s,a),(s,m)):
                        z = 3*a*m+3*s*s+(s-2)*(x+y)-m*x-a*y+2*x*y+2*(m-s)-loss-2*h*(g-1)
                        assert z>0,(m,d,x,y,s,z)
                        if m<100 and d<=1:
                            small[loss,d] = min(small.get((loss,d),(10**9,)),(z,m))
                        c["corners"] += 1
                    if loss:
                        x,y = a-3,m-3
                        z = 3*a*m+3*s*s+s*(x+y)-m*x-a*y+2*x*y-2*h-4*(m-s)-2*h*(g-1)
                        assert z>0
                        c["long"] += 1
    zero = []
    for m in range(17,50001):
        for d in (0,1):
            a = m+d
            target = (3*(2*m+1+d)+7)//8
            s = (3*m+19)//10
            for x,y in product((s,a),(s,m)):
                z = 2*(3*a*m+(s-2)*(x+y)-m*x-a*y+2*x*y-24-2*(a+m)*(target-1))+7*s*s
                assert z>=0
                if not z:
                    zero.append((m,d,s,x,y))
                c["two-layer corners"] += 1
                if m<100:
                    small[24,d] = min(small.get((24,d),(10**9,)),(z/2,m))
    assert zero==[(30,1,10,10,30)]
    print("small minima",small,flush=True)


def main():
    c = Counter()
    rng = Random(750)
    local(c)
    arithmetic(c)
    for n in range(1,12):
        for bits in product("HP",repeat=n):
            examine("".join(bits),c,rng)
    print(c,flush=True)
    for _ in range(160):
        p = rng.uniform(.25,.95)
        examine("".join("H" if rng.random()<p else "P" for _ in range(rng.randrange(25,120))),c,rng)
    for j in range(200):
        r = rng.randrange(3,18)
        m = rng.randrange(18,50)
        sides = []
        for z in (m,m+rng.randrange(3)):
            counts = [1]*r
            for _ in range(z-r):
                counts[rng.randrange(r if j%3 else 2)] += 1
            rng.shuffle(counts)
            sides.append(["H"+"".join(rng.choice(("PH","PPPH")) for _ in range(v-1)) for v in counts])
        w = ""
        for run in (t for pair in zip(*sides) for t in pair):
            w += ("PP" if w and (j%2 or rng.randrange(3)) else "")+run
        examine(w,c,rng)
    print(c)
    # Literal witnesses at the unique zero of the third count test.
    edge = Counter()
    for boundaries in ("PP",None,""):
        runs = []
        for i in range(10):
            runs.extend(["H"+"PH"*(2+(i==0)), "HPPPHPPPH"])
        w = (boundaries.join(runs) if boundaries is not None else
             "".join(runs[:5])+"PP"+"PP".join(runs[5:]))
        assert w[::2].count("H")==31 and w[1::2].count("H")==30
        assert sum(w[k]==w[k+2]=="H" for k in range(len(w)-2))==21
        # The all-HH-boundary variant has just one isolated H
        # inside most runs. The intermediate case retains both layers.
        examine(w,edge,rng)
    print("boundary fixtures", edge)


if __name__=="__main__":
    main()
