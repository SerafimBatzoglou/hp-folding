"""S89 rank, directed adjacency, order and physical audits."""
from collections import Counter
from itertools import product
from random import Random
from switch_ends import row, alignment, split, ends, fold, candidate
from audit_restore import grouping
from audit_unit_switch import physical,stats
from unit_switch import costs

counts = Counter()


def run_pair_tests(limit):
    # Any singleton or double at every rank. Flags are arbitrary at both ends.
    runs = [(seq,flag) for i in range(1,limit+1) for seq in product((1,2),repeat=i)
            for flag in (False,True)]
    for V,f in runs:
        for U,g in runs:
            rebate = loss = recovery = 0
            v,u = len(V),len(U)
            for priority in (0,1):
                for i,x in enumerate(V,1):
                    for j,y in enumerate(U,1):
                        # Against a baseline deduction of four, this is the
                        # saving on the partner discarded at the smaller rank.
                        rebate += (x if i<j or i==j and not priority else y)==1
                if f:
                    for j,y in enumerate(U,1):
                        loss += y==1 and (j-1<v or j-1==v and priority==1)
                if g:
                    for i,x in enumerate(V,1):
                        loss += x==1 and (i-1<u or i-1==u and priority==0)
                supply_V = v<u or v==u and not priority
                recovery += int(f if supply_V else g)*(1+int(g if supply_V else f))
            assert rebate+recovery>=loss,(V,U,f,g)
            counts["run pairs"] += 1
            counts["need recovery"] += rebate<loss


def independent_row(K,y,sign):
    # Repeated cyclic deletion, no height minimum or matching stack.
    tokens = sorted([(j,) for j in K]+grouping(y[::sign]),key=lambda g:g[-1]*sign)
    active = tokens[:]
    while len(active)>2*len(K)-len(tokens):
        i = next(i for i,g in enumerate(active) if g[0] not in K and active[i-1][0] in K)
        del active[i]
        del active[i-1]
    start = tokens.index(active[0])
    cells = []
    X = []
    k = 0
    for t in tokens[start:]+tokens[:start]:
        if t in active:
            assert not X
            k = 0
            cells.append((t,(),0))
        elif t[0] in K:
            X.append(t)
        else:
            k += 1
            cells.append((X.pop(0),t,k))
    assert not X
    data = row(K,y,sign)
    j = next(i for i,(a,b,r,f) in enumerate(data) if a==active[0])
    for i,cell in enumerate(cells):
        a,b,r,f = data[(j+i)%len(data)]
        assert cell==(a,b,r)
        c,_,s = cells[(i+1)%len(cells)]
        assert f==bool(b and not s and c[0]-b[-1]==sign)
    return data


def inspect(w,n,K,part,show):
    val,h,plan = ends(part,n)
    seq = [t for x,y in plan for t in x]+[t for x,y in plan[::-1] for t in y[::-1]]
    if seq:
        assert len(seq)==len(set(seq)) and sum(x>y for x,y in zip(seq,seq[1:]+seq[:1]))==1
    for i,(x,y,paid) in enumerate(part[:len(plan)]):
        left = x[0] in K
        A,B = (x,y) if left else (y,x)
        assert len(A)==1 and B[0]%2!=A[0]%2 and paid<=2+len(B)
        if i==0:
            continue
        oldx,oldy,_ = part[i-1]
        d,e = (x[0]-oldx[-1])%n,(oldy[-1]-y[0])%n
        if not left:
            d,e = e,d
        if not d%2:
            assert d>=4 and e>=(4 if len(B)==1 else 2)
        else:
            assert e>=3
            if len(B)==1:
                assert paid<=(2 if d==1 else 1 if e==3 else 3)
                counts["discounted unit switches"] += d==1
    if show and plan:
        fold(w,h,plan)
        physical(w,plan,True)
    return val


def check(w,x,y,draw):
    n = len(w)+4+len(w)%2
    K = [g[-1] for g in grouping(x)]
    # Last in a singleton-first grouping gives an equally valid spaced subset.
    a,b = len(K),len(grouping(y))
    if a<=b or b==0:
        return
    p = sum(abs(z-j)==1 for z in K for j in y)
    A,B = [independent_row(K,y,s) for s in (1,-1)]
    total = lost = value = 0
    for tie in (0,1):
        seen = set()
        for shift in range(a):
            pairs = alignment(A,B,shift,tie)
            basic = sum(i[2]+j[2]>0 for i,j in zip(A,B[shift:]+B[:shift]))
            for pos,(X,Y,price) in enumerate(pairs):
                if X[0] in K:
                    z,g,s = X[0],Y,1
                else:
                    z,g,s = Y[0],X,-1
                assert (z,g,s) not in seen or not any(abs(j-z)==1 for j in g)
                seen.add((z,g,s))
                if price==1:
                    assert len(g)==1 and abs(z-g[0])!=1
            counts["alignments"] += 1
            counts["insertions"] += len(pairs)-basic
            v = sum(cost for _,_,cost in pairs)
            total += v
            for part in split(pairs,n):
                val = inspect(w,n,K,part,draw)
                value = max(value,val)
                _,raw,plan = ends(part,n)
                lost += sum(cost for _,_,cost in part)-raw+2*costs(plan,n)
    target = 2*a*(len(y)+2*b)-4*b*b
    assert total>=2*target and lost<=8*p
    assert 4*a*value>=target-4*p-2*a
    counts["selections"] += 1


def main():
    run_pair_tests(7)
    for size in range(4,12):
        for letters in product("HP",repeat=size):
            w = ''.join(letters)
            x,y = [[i for i in range(j,size,2) if w[i]=="H"] for j in (0,1)]
            for A,B in ((x,y),(y,x)):
                check(w,A,B,True)
    rng = Random(8917)
    for t in range(380):
        n = rng.randrange(10,115)
        w = ''.join(rng.choice("HHHHP") for _ in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.9] for j in (0,1)]
        for A,B in ((x,y),(y,x)):
            check(w,A,B,t%39==0)
        candidate(w)
    print(counts)
    print(stats)


if __name__=="__main__":
    main()
