"""S124. Independent product and cut replay with physical walks on actual strings."""
from collections import Counter
from itertools import product
from random import Random
from gap_product import costs,stats,bounds,tests
from marked import plan
from sparse import realize
from strip import score

totals = Counter()


def events(h,order,side,n):
    answer = {}
    for k,i in enumerate(order):
        j = order[(k+1)%len(order)]
        d = side*(j-i)%n or n
        hook = any((i+side*t)%n in h for t in range(3,d-2,2))
        mark = d>2 and (j-side)%n in h
        answer[i] = int(d==2),int(hook),int(mark)
    return answer


def direct(word,swap):
    h = [i for i,c in enumerate(word) if c=="H"]
    n = len(word)+2+len(word)%2
    p = int(word[::2].count("H")<word[1::2].count("H"))^swap
    x = [i for i in h if i%2==p]
    y = [i for i in h[::-1] if i%2!=p]
    if not x or not y:
        assert costs(word,swap)==(0,0,0,0)
        return 0
    xt = events(set(h),x,1,n)
    yt = events(set(h),y,-1,n)
    def local(i,j):
        a,f,l = xt[i]
        b,g,r = yt[j]
        u = xt[x[x.index(i)-1]][0]
        v = yt[y[y.index(j)-1]][0]
        bits = a+2*b
        old = u+2*v
        value = ((0,-1,-1,0),(0,-1,0,1),(0,0,-1,1),(-1,-1,-1,1))[old][bits]
        if not bits:
            value += (0,1,5)[f+g]
        if bits in (1,2):
            value += 2*(l+r)
        return value
    lookup = {(i,j):local(i,j) for i in x for j in y}
    used = set()
    full = missing = count = overall = 0
    top = 0
    for k in range(len(h)):
        ring = h[k:]+h[:k]
        a = [s for s in ring[:len(y)] if s%2==p]
        b = [s for s in ring[len(y):][::-1] if s%2!=p]
        assert len(a)==len(b)
        if not a:
            continue
        pairs = list(zip(a,b))
        assert not used.intersection(pairs)
        used.update(pairs)
        count += 1
        term = lookup[pairs[-1]]
        raw = sum(lookup[t] for t in pairs)
        full += raw
        missing += term
        value = 3*len(a)-1+raw-term-2*sum(abs(i-j)==1 for i,j in pairs)
        overall += value
        top = max(top,value)
        totals["nonempty cuts"] += 1
    assert len(used)==len(x)*len(y)
    check = full,missing,count,max(0,-(-overall//(2*len(h))))
    assert check==costs(word,swap),(word,swap,check,costs(word,swap))
    val,pairs,moves = plan(word,hooks=True,swap=swap)
    assert 2*val>=top and val>=check[-1],(word,swap,val,top)
    walk = realize(len(word),pairs,moves)
    assert len(walk)==len(word)==len(set(walk))
    assert all(sum(abs(a-b) for a,b in zip(u,v))==1 for u,v in zip(walk,walk[1:]))
    contacts = sum(j>i+1 and sum(abs(a-b) for a,b in zip(walk[i],walk[j]))==1
                   for i in h for j in h)
    assert contacts==score(word,walk)>=val
    totals["walks"] += 1
    totals["contacts"] += contacts
    return overall


def check(w):
    n,m,a,b,r,u,k = stats(w)
    if not m:
        return
    planned = max(direct(w,False),direct(w,True))
    assert planned>=max(bounds(w)),(w,stats(w),planned,bounds(w))
    if m>=26:
        h = n+m
        need = (3*(2*m+1+(n>m))+7)//8
        for branch in tests(w):
            if branch=="density" and u<=1 and r<5:
                continue  # S118 covers this independent case.
            assert planned>2*h*(need-1),(w,stats(w),branch)
            totals[branch] += 1
    totals["words"] += 1


def stress():
    rng = Random(124)
    for i in range(48):
        # Near the run threshold, with approximately equal numbers of short gaps.
        sizes = [rng.randint(2,5) for _ in range(2*rng.randint(15,22))]
        sites = [0]
        for j,size in enumerate(sizes):
            if j:
                sites.append(sites[-1]+(1 if i%2 and j%7==0 else 3))
            for _ in range(size-1):
                sites.append(sites[-1]+rng.choice((2,4)))
        s = ["P"]*(sites[-1]+1)
        for j in sites:
            s[j] = "H"
        check("".join(s))
    for _ in range(120):
        check("".join(rng.choices("HP",weights=(rng.randint(1,9),3),k=rng.randint(75,156))))
    for i in range(120):
        # Long and short clusters, many parity changes and HH in a single block.
        sites = []
        for j in range(rng.randint(12,24)):
            gap = rng.choice((3,5,7)) if j%4 else 4
            start = sites[-1]+gap if sites else rng.randrange(3)
            sites.extend(range(start,start+2*rng.randint(1,10),2))
        s = ["P"]*(sites[-1]+1+rng.randrange(4))
        for j in sites:
            s[j] = "H"
        if i%3==1:
            s.extend("H"*rng.randint(4,35))
        if i%3==2:
            for t in range(12):
                s.extend("PPHHPHPHPHPH")
        check("".join(s))


if __name__=="__main__":
    for length in range(1,13):
        for word in product("HP",repeat=length):
            check("".join(word))
    print("small",dict(totals),flush=True)
    stress()
    print("total",dict(totals))
