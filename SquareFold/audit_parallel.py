"""Exhaustive S72 objective, direct weight lemma checks and geometric validation."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from check_joined import recount
from discount import search
from hook_pairs import draw, realize


def literal(ring, p, skip, c):
    h = [i for i,t in enumerate(ring) if t=="H" and i not in skip]
    n = len(ring)
    best = 0

    def visit(used):
        nonlocal best

        def weigh(a,b,s0,u,v,due,score):
            nonlocal best
            if b<=a:
                if b==a:
                    c["plans"] += 1
                    best = max(best,score)
                return
            i,j = arc[a],arc[b-1]
            if i%2==j%2:
                return
            s = 1 if i%2==p else -1
            x,y = (i,j) if s==1 else (j,i)
            if s!=s0:
                due = False
                dx,dy = 3,3
            else:
                dx,dy = (x-u)*s%n, (v-y)*s%n
            for paired in (0,1):
                if paired:
                    if b-a<3:
                        continue
                    last = arc[b-2] if s==1 else arc[a+1]
                    if s*(y-last)%n!=2:
                        continue
                else:
                    last = y
                if dy==2 and not paired:
                    if dx!=2:
                        continue
                    penalty,after = 0,due
                else:
                    penalty = due and not any(ring[(u+s*t)%n]=="H"
                                              for t in range(3,dx-2,2))
                    after = dx==2
                weigh(a+1+(s<0)*paired,b-1-(s>0)*paired,s,x,last,after,
                      score+3+paired-penalty)

        for k in range(len(used)):
            arc = used[k:]+used[:k]
            weigh(0,len(arc),0,0,0,False,0)

    def subset(a,i):
        c["subsets"] += 1
        if a and a[0]+n-a[-1]>=3:
            visit(a)
        for j in range(i,len(h)):
            if not a or h[j]-a[-1]>1:
                subset(a+[h[j]],j+1)

    subset([],0)
    return best


def verify(w,p,join,skip,c):
    ring = w if join else w+"P"*(4+len(w)%2)
    total,plan = search(w,p,join,skip,parallel=True)
    expect = literal(ring,p,skip,c)
    assert total==expect,(w,p,join,skip,total,plan,expect)
    old = search(w,p,join,skip)[0]
    assert old<=total
    c["improved weights"] += total>old
    c["improved floors"] += total//2>old//2
    c["optima"] += 1
    if plan:
        v, steps = realize(w,plan,join,turns=True,four=True)
        walk, pairs = draw(w,steps,join)
        edges = recount(w,walk)
        claimed = {tuple(sorted(t)) for t in pairs}
        assert len(claimed)==len(pairs)==v and claimed<=edges
        assert v>=total//2
        if join:
            assert (0,len(w)-1) in edges-claimed
        c["claims"] += v


def weights(c):
    # The integral partner bound. Enumerate the first matched position
    # and its mate on every linear cut, with no circular compression.
    @lru_cache(None)
    def optimum(t):
        if len(t)<2:
            return 0
        ans = optimum(t[1:])
        for j in range(1,len(t)):
            if bool(t[0])!=bool(t[j]):
                ans = max(ans,t[0]+t[j]+optimum(t[1:j]))
        return ans

    for n in range(2,12):
        for t in product(range(4),repeat=n):
            if t[0] or sum(t)<2 or t.count(0)*2<n:
                continue
            if any(t[i:]+t[:i]<t for i in range(1,n)):
                continue
            value = max(optimum(t[j:]+t[:j]) for j in range(n))
            assert 2*value>sum(t)+1
            c["weighted circles"] += 1
        optimum.cache_clear()


def groups(rng,c):
    for i in range(72):
        t = rng.randrange(3,10)
        b = rng.randrange(3,10)
        a = b+rng.randrange(3)
        types = list("X"*a+"Y"*b)
        rng.shuffle(types)
        h = []
        previous = None
        for tag in types:
            if not h:
                h.append(int(tag=="Y"))
            else:
                h.append(h[-1]+(3 if tag!=previous else rng.choice((4,6))))
            previous = tag
            if tag=="X":
                for _ in range(t-1):
                    h.append(h[-1]+2)
            else:
                budget = rng.randrange(t)
                while budget>0:
                    cost = 2 if budget>1 and rng.randrange(3)==0 else 1
                    h.append(h[-1]+(2 if cost==1 else 4))
                    budget -= cost
        w = "".join("H" if k in h else "P" for k in range(h[-1]+1))
        y = w[1::2].count("H")
        v,m = search(w,0,parallel=True)
        assert v>=3*(y//2+1+(y%2!=0))
        old = search(w,0)[0]
        c["groups improved"] += v>old
        score, steps = realize(w,m,turns=True,four=True)
        walk,claims = draw(w,steps)
        edges = recount(w,walk)
        assert 8*len(edges)>=8*score>=8*(v//2)>=3*(2*y+2)
        assert len(set(claims))==score and {tuple(sorted(z)) for z in claims}<=edges
        c["group folds"] += 1


def main():
    rng = Random(7272)
    c = Counter()
    for n in range(1,11):
        for w in map("".join,product("HP",repeat=n)):
            for p in (0,1):
                verify(w,p,False,(),c)
                if n>=4 and n%2==0 and w[0]+w[-1]=="HH":
                    for skip in ((0,n-1),(0,1),(n-2,n-1)):
                        verify(w,p,True,skip,c)
    print(c,flush=True)
    for k in range(180):
        n = rng.randrange(8,19)*2
        h = set(rng.sample(range(n),rng.randrange(6,13)))
        w = "".join("H" if i in h else "P" for i in range(n))
        for p in (0,1):
            verify(w,p,False,(),c)
    print(c,flush=True)
    weights(c)
    print(c,flush=True)
    groups(rng,c)
    print(c)


if __name__=="__main__":
    main()
