"""S95 adversarial replay. Literal slot, rank, column, matching and physical tests."""
from collections import Counter
from itertools import product
from random import Random
from split_centers import build, make_row, align, plans
from audit_swing import verify, stats
from audit_restore import grouping
from swing import search

count = Counter()


def validate(tokens,result):
    slots,sponsors = result
    opens = {g for _,g in sponsors}
    x = sum(len(g)==2 for g,y in tokens)
    assert len(sponsors)==len(opens)==x//2
    covered = [g for pair in sponsors for g in pair]
    assert len(set(covered))==len(covered) and all(len(g)==2 for g in covered)
    ranks = {v:r for v,y,r in slots}
    assert all(ranks[g,0]<=ranks[h,1] for g,h in sponsors)
    tape = []
    for g,y in tokens:
        tape.append((g,0) if g else y)
        if g in opens:
            tape.append((g,1))
    # Each run starts on a center. Read until exactly the advertised
    # center and partner lists have been seen, testing the ballot condition.
    p = tape.index(slots[0][0])
    tape = tape[p:]+tape[:p]
    a = b = 0
    while a<len(slots):
        j = a+1
        if slots[a][2]:
            assert slots[a][2]==1
            while j<len(slots) and slots[j][2]>1:
                assert slots[j][2]==j-a+1
                j += 1
        vals = [e for v,y,r in slots[a:j] for e in ([v,y] if y else [v])]
        keys = {v for v,y,r in slots[a:j]}
        part = tape[b:b+len(vals)]
        assert [t for t in part if t in keys]==[v for v,y,r in slots[a:j]]
        assert [t for t in part if t not in keys]==[y for v,y,r in slots[a:j] if y]
        balance = 0
        for t in part:
            balance += 1 if t in keys else -1
            assert balance>=0
        a,b = j,b+len(vals)
    assert b==len(tape)
    count["rows"] += 1
    count["split pairs"] += x//2


def masks(limit):
    for n in range(1,limit+1):
        for letters in product("XDY",repeat=n):
            if 2*letters.count("Y")>=n:
                continue
            tokens = [((),(3*j,)) if c=="Y" else
                      ((3*j,3*j+2) if c=="D" else (3*j,),()) for j,c in enumerate(letters)]
            validate(tokens,build(tokens))


def check(word,x,y,draw,dp):
    P,Q = grouping(x),grouping(y)
    a,b = len(P),len(Q)
    if not a>b>0:
        return
    n = len(word)+4+len(word)%2
    pairs = []
    for d in (1,-1):
        X = [g[::d] for g in P[::d]]
        Y = [g[::d] for g in Q[::d]]
        raw = sorted([(g,()) for g in X]+[((),g) for g in Y],key=lambda v:d*(v[0] or v[1])[0])
        data = make_row(x,y,d)
        validate(raw,data)
        pairs.append(data[0])
    A,B = pairs
    m = len(A)
    t = len(x)-a
    k = 2*b-len(y)
    assert m==len(B)==a+t//2
    rhs = 2*m*(len(y)+2*b)-4*b*b+k*k-2*(t//2)*k
    for side in [0,1]:
        score = 0
        for delta in range(m):
            aligned = align(A,B,delta,side)
            for row,d in [(0,1),(1,-1)]:
                sites = [d*i for v in aligned for i in v[row]]
                assert len(sites)==len(set(sites))
                assert len(sites)<=1 or sum(i>j for i,j in zip(sites,sites[1:]+sites[:1]))==1
            for g,h,v in aligned:
                assert v==2+len(g)*len(h)
                score += v
            count["alignments"] += 1
        assert score>=rhs,(word,x,y,score,rhs)
    best = total = 0
    for charge,plan in plans(x,y,n):
        best = max(best,charge)
        total += charge
        p = [i for a,b in plan for i in a]+[i for a,b in reversed(plan) for i in reversed(b)]
        assert len(set(p))==len(p) and sum(i>j for i,j in zip(p,p[1:]+p[:1]))==1
        if draw:
            verify(word,False,plan)
        count["nested"] += 1
    assert total>=2*rhs and best*2*m>=rhs
    if dp:
        assert search(word)[0]>=best
        count["interval optima"] += 1
    count["orders"] += 1


def examples():
    rng = Random(95147)
    for n in range(3,9):
        for w in product("XYD",repeat=n):
            if "D" not in w or "Y" not in w or w[0]!="D":
                continue
            idx = 0
            x,y = [],[]
            for t in w:
                if (idx%2)!=(t=="Y"):
                    idx += 1
                (y if t=="Y" else x).append(idx)
                if t=="D":
                    idx += 2
                    x.append(idx)
                idx += 4
            sites = set(x+y)
            word = "".join("H" if j in sites else "P" for j in range(idx))
            check(word,x,y,n<=6,n<=7)
    for t in range(400):
        n = rng.randrange(15,180)
        w = "".join(rng.choice("HHHPP") for _ in range(n))
        x = [i for i in range(0,n,2) if w[i]=="H"]
        y = [i for i in range(1,n,2) if w[i]=="H" and i+1 not in x and i-1 not in x]
        if t%2:
            y = [i for i in range(1,n,2) if w[i]=="H"]
            x = [i for i in x if i+1 not in y and i-1 not in y]
        if len(grouping(x))<len(grouping(y)):
            x,y = y,x
        check(w,x,y,t%30==0,t%3==0)


def removed(x,y):
    from audit_matched_edges import classify
    from matched_edges import bonus
    if not x or not y:
        return
    left = [p for p in x if p+1 not in y and p-1 not in y]
    h = len(x)-len(left)
    doubles = len(x)-len(grouping(x))
    delta = doubles-len(left)+len(grouping(left))
    E2 = 2*h-delta
    gross_sum = degrees = 0
    for d in [1,-1]:
        X,Y = grouping(x[::d]),grouping(y[::-d])
        marks = {p for p in x if p-d in y}
        A = Counter(classify(X,marks,d).values())
        B = Counter(classify(Y,{p-d for p in marks},-d).values())
        q = len(marks)
        r = sum(A[i] for i in range(3,10))
        lam = B[3]+B[4]+B[8]
        assert lam==sum(p+d not in y for p in marks)
        assert lam<=r and 0<=q-r<=delta<=h
        gross = sum(bonus(i,j)*a*b for i,a in A.items() for j,b in B.items())
        assert 16*gross>=max(7*q*q,16*lam*r)+16*lam*max(0,min(r,doubles-r))
        assert 128*gross>=3*min(2*(q+r+2*lam),3*doubles)**2
        gross_sum += gross
        degrees += q+lam
    assert degrees==2*h
    assert 128*gross_sum>=3*min(8*E2**2,9*doubles**2)
    count["deletions"] += 1


def deletion_tests():
    rng = Random(95273)
    for n in list(range(2,13))+[rng.randrange(20,401) for _ in range(300)]:
        masks = product([0,1],repeat=n) if n<=12 else [[rng.randrange(5)>0 for _ in range(n)]]
        for mask in masks:
            x = [p for p in range(0,n,2) if mask[p]]
            y = [p for p in range(1,n,2) if mask[p]]
            removed(x,y)
            removed(y,x)


if __name__=="__main__":
    masks(11)
    print(count,flush=True)
    examples()
    deletion_tests()
    print(count,stats)
