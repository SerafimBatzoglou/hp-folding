"""Adversarial audit of S86 drawings, DP, cyclic pairing and edge charges."""
from functools import lru_cache
from itertools import product
from random import Random
from audit_unit_switch import physical, row, split, stats
from bilateral import draw
from hook_pairs import unit_options
from long_entry import candidate, search, charge
from strip import score
from swing import schedule
from unit_switch import costs


def direct(w,p):
    # Enumerate inner pairs on actual sites with no gap compression or flags.
    n = len(w)+4+len(w)%2
    h = [i for i,c in enumerate(w) if c=="H"]
    sites = set(h+[i+n for i in h])

    def take(i,j):
        best = 0
        for size in (1,2):
            left = i%2==p
            l = i+2*(size-1)*(not left)
            r = j-2*(size-1)*left
            if l>=r or l not in sites or r not in sites:
                continue
            penalty = int(r==l+1)+int(i+n==j+1)
            best = max(best,2*(size+1)-3*penalty+inner(l,r))
        return best

    @lru_cache(None)
    def inner(a,b):
        best = 0
        for i in sites:
            if not a<i<b or i-a<(3 if a%2==p else 1):
                continue
            for j in sites:
                if not i<j<b or b-j<(3 if b%2==p else 1) or not (i-j)%2:
                    continue
                left = i%2==p
                gap,previous = (b-j,b) if left else (i-a,a)
                if gap>=(5 if previous%2==p else 4):
                    best = max(best,4-3*(j==i+1)+inner(i,j))
                l,r = (i,j-2) if left else (i+2,j)
                if l<r and l in sites and r in sites:
                    best = max(best,6-3*(r==l+1)+inner(l,r))
        return best
    return max([0]+[take(i,j) for i in h for j in sites if i<j<i+n and (i-j)%2])


def inspect(w,p,plan):
    if not plan:
        return
    n = len(w)+4+len(w)%2
    for (a,b),(u,v) in zip(plan,plan[1:]):
        for old,new,d in ((a,u,1),(b,v,-1)):
            gap = d*(new[0]-old[-1])%n
            need = (3 if old[0]%2==p else 1)
            if new[0]%2!=p and len(new)==1:
                need = 5 if old[0]%2==p else 4
            assert gap>=need,(w,p,plan,old,new,gap,need)
    value,steps = schedule(plan,n,choices=unit_options,required=2*(charge(plan)//3))
    assert score(w,draw(w,steps))>=value-costs(plan,n)
    physical(w,plan,True)
    stats["bonus plans"] += sum(len(a)+len(b)==2 for a,b in plan)>=3


def rows(w,p,x,y,top):
    n = len(w)+4+len(w)%2
    centers = []
    for t in x:
        if not centers or t>=centers[-1]+4:
            centers.append(t)
    # Independently pair from the END of each respective reading.
    def units(seq):
        parts = []
        for t in seq:
            if parts and len(parts[-1])==1 and abs(parts[-1][0]-t)==2:
                parts[-1] = tuple(sorted((parts[-1][0],t)))
            else:
                parts.append((t,))
        return parts
    first,last = units(y[::-1]),units(y)
    assert len(first)==len(last)
    a,b = len(centers),len(first)
    if not b or a<b:
        return
    A,B = row(centers,first,1),row(centers,last,-1)
    seen = set()
    loss = total = 0
    stats["different partitions"] += set(first)!=set(last)
    for shift in range(a):
        pairs = []
        for (u,g,i),(v,h,j) in zip(A,B[shift:]+B[:shift]):
            if not i and not j:
                continue
            l,r = (u,h) if a==b or (j and i<=j) else (g,v)
            assert (l,r) not in seen
            seen.add((l,r))
            pairs.append((l,r[::-1]))
        total += charge(pairs)
        stats["alignments"] += 1
        for plan in split(pairs):
            raw = charge(plan)
            incident = sum(abs(i-j)==1 for l,r in plan for i in l for j in r)
            if plan:
                l,r = plan[-1]
                if (r[0]-l[0])%n==1 and len(l)+len(r)>2:
                    plan.pop()
                    stats["overlaps"] += 1
            seq = [i for l,r in plan for i in l]+[i for l,r in reversed(plan) for i in reversed(r)]
            if seq:
                assert len(set(seq))==len(seq)
                assert sum(i>j for i,j in zip(seq,seq[1:]+seq[:1]))==1
            net = charge(plan)-3*costs(plan,n)
            assert raw-net<=3*incident and top>=net
            loss += raw-net
            if len(w)<12 or (shift==0 and len(w)<100):
                inspect(w,p,plan)
    assert loss<=6*sum(abs(i-j)==1 for i in centers for j in y)
    ell = 2*b-len(y)
    assert total>=3*(2*a*len(y)-2*b*b+ell*ell)+ell*(2*a-len(y))
    assert 2*a*top>=total-loss
    stats["row tests"] += 1


def check(w,brute):
    for p in (0,1):
        x,y = [[i for i,c in enumerate(w) if c=="H" and i%2==q] for q in (p,1-p)]
        if not x or not y:
            continue
        k,plan = search(w,p)
        assert k==charge(plan)-3*costs(plan,len(w)+4+len(w)%2)
        if brute:
            assert k==direct(w,p),(w,p,k,plan,direct(w,p))
            stats["direct optima"] += 1
        inspect(w,p,plan)
        rows(w,p,x,y,k)


if __name__=="__main__":
    rng = Random(860)
    for n in range(1,12):
        for letters in product("HP",repeat=n):
            check("".join(letters),True)
    for i in range(360):
        word = "".join(rng.choices("HHHP" if i%2 else "HP",k=rng.randrange(15,86)))
        check(word,False)
    for i in range(100):
        check("".join("H"+"P"*rng.choice([0,0,1,1,2,3,4,7,20,43]) for _ in range(10)),True)
    for m in (17,18,22,24,89,90,108,127,128,129):
        for n in (m,m+1,(127*m+99)//100+11,2*m):
            for side in (0,1):
                s = [side]*m+[1-side]*n
                rng.shuffle(s)
                w = []
                for q in s:
                    if len(w)%2!=q:
                        w.append("P")
                    w.append("H")
                score("".join(w),candidate("".join(w)))
                stats["large examples"] += 1
    print(dict(stats))
