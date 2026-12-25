"""Independent checks of the S71 interval optimizer, hooks and physical schedules."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from discount import fold, search
from hook_pairs import draw, realize


def losses(xs, sign, ring):
    n = len(ring)
    return sum((b-a)*sign % n == 2 and
               not any(ring[(b+sign*d)%n]=="H"
                       for d in range(3,(c-b)*sign % n - 2,2))
               for a,b,c in zip(xs,xs[1:],xs[2:]))


def evaluate(ring, plan, p):
    if not plan:
        return 0
    n = len(ring)
    left, right = [], []
    value = 0
    for s, x, y in plan:
        assert x and y
        assert all(i%2==p for i in x) and all(j%2!=p for j in y)
        (left if s==1 else right).extend(x)
        (right if s==1 else left).extend(y)
        units = 0
        k = 0
        while k<len(y):
            last = k+1
            while last<len(y) and s*(y[last-1]-y[last])%n==2:
                last += 1
            units += (last-k+1)//2
            k = last
        assert len(x)==units
        value += 2*len(x)+len(y)-losses(x,s,ring)
    h = left+right[::-1]
    assert all(ring[i]=="H" for i in h) and len(set(h))==len(h)
    gaps = [(j-i)%n for i,j in zip(h,h[1:]+h[:1])]
    assert min(gaps)>=2 and sum(gaps)==n
    assert min(h)+n-max(h)>=3
    return value


def brute(ring, p, forbidden, c):
    # Enumerate the actually used sites and every cut with no unit omitted.
    # Cluster size fixes the number of paired units even in reverse order.
    h = [i for i,v in enumerate(ring) if v=="H" and i not in forbidden]
    best = 0
    def rec(a,start):
        nonlocal best
        c["subsets"] += 1
        for t in range(start,len(h)):
            if not a or h[t]-a[-1]>=2 and a[0]+len(ring)-h[t]>=3:
                rec(a+[h[t]],t+1)
        if len(a)<2:
            return
        seq = []
        for i in a:
            if i%2==p:
                seq.append((1,i))
            elif seq and seq[-1]==(3,i-2):
                seq[-1] = (4,i)
            else:
                seq.append((3,i))
        k = len(seq)//2
        if 2*k!=len(seq) or sum(t==1 for t,i in seq)!=k:
            return
        pay = sum(t for t,i in seq)-k
        for j in range(2*k):
            left, right = [], []
            for r in range(k):
                x, y = seq[(j+r)%(2*k)], seq[j-1-r]
                if (x[0]==1)==(y[0]==1):
                    break
                if x[0]==1:
                    left.append(x[1])
                else:
                    right.append(y[1])
            else:
                # Two separate same-arm lists suffice. A change of block
                # leaves intervening Y's, providing the missing hook.
                best = max(best,pay-losses(left,1,ring)-losses(right,-1,ring))
                c["cuts"] += 1
    rec([],0)
    return best


def check_word(w,c,exact=True):
    for joined in (False,True):
        if joined and (len(w)<4 or len(w)%2 or w[0]+w[-1]!="HH"):
            continue
        n = len(w)
        ring = w if joined else w+"P"*(4+n%2)
        for p in (0,1):
            for omit in (((0,1),(0,n-1),(n-2,n-1)) if joined else ((),)):
                total,plan = search(w,p,joined,omit)
                if exact:
                    assert brute(ring,p,omit,c)==total,(w,p,joined,omit,total,plan)
                    c["optima"] += 1
                assert total==evaluate(ring,plan,p)
                assert not any(i in omit for s,x,y in plan for i in x+y)
                if plan:
                    val,moves = realize(w,plan,joined,turns=True,four=True)
                    walk,claimed = draw(w,moves,joined)
                    found = recount(w,walk)
                    edges = {tuple(sorted(t)) for t in claimed}
                    assert val==len(edges)==len(claimed) and edges<=found
                    if joined:
                        assert (0,n-1) in found-edges
                    assert val>=total//2
                    c["claims"] += val
                assert len(recount(w,fold(w,total,plan,joined)))>=total//2+joined
                c["searches"] += 1


def physical(c):
    rng = Random(31071)
    for i in range(700):
        arms = [[],[]]
        plan = []
        for b in range(rng.randrange(1,6)):
            s = (-1)**b
            x,y = arms[::s]
            xs,ys = [],[]
            for j in range(rng.randrange(2,16)):
                x.append((x[-1]+(3 if not j else rng.choice([2,2,2,4,6,8]))) if x else 0)
                xs.append(x[-1])
                gap = 3 if not j else rng.choice([4,4,6,8])
                y.append(y[-1]+gap if y else 0)
                ys.append(y[-1])
                if rng.randrange(3):
                    y.append(y[-1]+2)
                    ys.append(y[-1])
            plan.append((s,xs,ys))
        n = arms[0][-1]+arms[1][-1]+4
        h = set(arms[0]) | {n-1-j for j in arms[1]}
        w = "".join("H" if i in h else "P" for i in range(n))
        plan = [(s,x,[n-1-i for i in y]) if s>0 else
                (s,[n-1-i for i in x],y) for s,x,y in plan]
        total = evaluate(w+"PPPP",plan,0)
        v,m = realize(w,plan,turns=True,four=True)
        walk,cl = draw(w,m)
        claims = {tuple(sorted(t)) for t in cl}
        assert v>=total//2 and len(claims)==len(cl)==v and claims<=recount(w,walk)
        c["plans"] += 1
        c["plan claims"] += v

    # Old three-site buffer loses the certificate on the long close run.
    for k in range(8,45):
        n = 3+6*(k-1)+2+3+2*(k-1)+4
        x = [n-4-2*i for i in range(k)]
        y = [3+6*i+j for i in range(k) for j in (0,2)]
        h = {0,n-1,*x,*y}
        w = "".join("H" if i in h else "P" for i in range(n))
        plan = [(1,[0],[n-1]),(-1,x,y)]
        target = evaluate(w+"PPPP",plan,0)//2
        old = realize(w,plan,turns=True)[0]
        v,moves = realize(w,plan,turns=True,four=True)
        assert v>=target and len(recount(w,draw(w,moves)[0]))>=v
        c["buffer gains"] += old<target
    assert c["buffer gains"]


def main():
    c = Counter()
    for n in range(1,11):
        for w in map("".join,product("HP",repeat=n)):
            check_word(w,c)
    print(c,flush=True)
    rng = Random(71)
    for k in range(180):
        n = rng.randrange(9,22)*2
        h = set(rng.sample(range(n),rng.randrange(8,14)))
        if k%2:
            h.update([0,n-1])
        w = "".join("H" if i in h else "P" for i in range(n))
        check_word(w,c)
    print(c,flush=True)
    physical(c)
    for i in range(50):
        a = sorted(rng.sample(range(2,50),8))
        w = "".join(("H" if rng.randrange(2) else "P")+"P"*rng.choice([1,2,4,105])
                    for _ in a)
        check_word(w,c)
    print(c)


if __name__=="__main__":
    main()
