"""Literal S73 verification of alignment coverage, mark accounting and physical folds."""

from collections import Counter
from itertools import groupby,product
from random import Random

from boundary_marks import block_counts, count_bound, cut_bounds
from check_joined import recount
from ledger import optimize, draw
from marked import plan, product_bound
from sparse import ceiling, realize


def audit(word,counts,physical=False):
    sites = [i for i,s in enumerate(word) if s=="H"]
    x,y = sorted(([i for i in sites if i%2==p] for p in (0,1)),
                 key=len,reverse=True)
    y.reverse()
    h,a,m = len(sites),len(x),len(y)
    if not m:
        assert count_bound(word)==0 and not any(t[3] for t in cut_bounds(word))
        return
    n = len(word)+2+len(word)%2
    hs = set(sites)
    labels,marks,over = {},{},[set(),set()]
    t,iso,credit = [],[],[]
    for group,sign in ((x,1),(y,-1)):
        total = double = alone = 0
        for i,j in zip(group,group[1:]+group[:1]):
            first,last = (i+sign)%n,(j-sign)%n
            if first==last:
                code = 4+(first in hs)
                double += first in hs
                marks[i] = 0
            else:
                code = (first in hs)+2*(last in hs)
                marks[i] = (first in hs)+(last in hs)
                total += marks[i]
            labels[i] = code
            alone += {i-2,i+2}.isdisjoint(hs)
        t.append(double)
        iso.append(alone)
        credit.append(total-alone)
        for cap in (1,2):
            c = 0
            for lap in range(5):
                for i in group:
                    c = max(0,c-1) if labels[i]>=4 else c+1
                    if c>cap:
                        c -= 1
                        if lap==4:
                            over[cap-1].add(i)
    b = sum(len(list(items))>1 for tag,items in groupby(word) if tag=="H")
    j = 2*b-sum(iso)
    u = sum(i+1 in hs for i in sites)
    assert (b,sum(iso))==block_counts(word)
    assert u==b+sum(t) and sum(credit)==j
    assert b-m<=credit[1] and credit[0]<=min(b+t[0],b+t[1]-t[0])
    recovered = max(0,t[0]*t[1]-2*min(t))
    assert credit[1]>=max(b+t[0]-m,(j-m+1)//2)

    def term(i,k,mode):
        base = marks[i]+marks[k]+(labels[i]==labels[k]==5)
        nbad = (i in over[mode])+(k in over[mode])
        if mode==0:
            return base-(nbad>0)
        return base-(sorted((labels[i],labels[k]))==[0,3])-(nbad==1)

    seen = set()
    omitted = [0,0]
    extra = [0,0]
    keep_marks = tt = due = nonempty = raw = seen_unit = 0
    for pos in range(h):
        arc = sites[pos:]+sites[:pos]
        left = [i for i in arc[:m] if i%2==x[0]%2]
        right = [i for i in arc[m:][::-1] if i%2==y[0]%2]
        q = len(left)
        assert len(right)==q
        if not q:
            continue
        nonempty += 1
        z = list(zip(left,right))
        assert seen.isdisjoint(z) and len(set(z))==q
        seen.update(z)
        unit = sum(abs(i-k)==1 for i,k in z)
        seen_unit += unit
        tags = [(labels[i],labels[k]) for i,k in z[:-1]]
        gain,codes = optimize(tags)
        actual = q-unit+gain
        net = [sum(term(i,k,mode) for i,k in z[:-1]) for mode in range(2)]
        for mode in range(2):
            assert 2*actual>=3*q-1-2*unit+net[mode],(word,z,mode)
            omitted[mode] += term(*z[-1],mode)
            extra[mode] += net[mode]
        cost = sum({i-2,i+2}.isdisjoint(hs) for arm in (left,right) for i in arm[1:-1])
        paid = sum(marks[i]+marks[k] for i,k in z[:-1])
        shared = tags.count((5,5))
        assert 2*actual>=3*q-1-2*unit+paid+shared-cost
        raw += 3*q-1-2*unit+paid+shared-cost
        keep_marks += paid
        tt += shared
        due += cost
        counts["cuts"] += 1
        if physical:
            path = [draw((p-i)%n,(k-r)%n,code)
                    for ((i,k),(p,r)),code in zip(zip(z,z[1:]),codes)]
            edges = recount(word,realize(len(word),z,path))
            assert actual<=len(edges)
            counts["cut walks"] += 1

    assert len(seen)==a*m and u==seen_unit
    checks = cut_bounds(word)
    for j0 in (0,1):
        total = 3*a*m-nonempty-2*u+extra[j0]
        assert checks[j0]==(extra[j0]+omitted[j0],omitted[j0],nonempty,(total+2*h-1)//(2*h))
    if m>=2:
        slots = m*sum(marks[i] for i in x)+a*sum(marks[k] for k in y)
        assert keep_marks>=slots-2*b-2*h+2*sum(t)
        assert tt>=recovered
        assert due<=(m-2)*iso[0]+(a-2)*iso[1]
        assert raw>=3*a*m-3*h+(m-2)*j+(a-m)*credit[1]+recovered
        assert (raw+2*h-1)//(2*h)>=count_bound(word)
    if m>=17 and j>=8:
        assert 8*count_bound(word)>=3*ceiling(word)
        counts["J theorem"] += 1
    best = max(count_bound(word),checks[0][3],checks[1][3])
    value,pairs,moves = plan(word)
    assert value>=best
    if pairs:
        assert value<=len(recount(word,realize(len(word),pairs,moves)))
        counts["optimizer walks"] += 1
    old = product_bound(word)
    counts["better lower bound"] += best>old
    counts["new product passes"] += 8*best>=3*ceiling(word)>8*old
    counts["negative correction"] += any(r[1]<0 for r in checks)
    counts["rungs"] += a*m
    counts["words"] += 1


def main():
    c = Counter()
    for n in range(1,14):
        for chars in product("HP",repeat=n):
            audit("".join(chars),c,n<=11)
    print(c,flush=True)
    rng = Random(73073)
    for k in range(420):
        f = rng.uniform(0.15,0.96)
        w = "".join("H" if rng.random()<f else "P" for i in range(rng.randrange(65,165)))
        audit(w,c,k<30)
    print(c,flush=True)
    for k in range(60):
        chunks = ["HPHHPH"]*(4+k%12)+["HPH"]*8+["H"]*(k%6)
        rng.shuffle(chunks)
        w = chunks[0]
        for a in chunks[1:]:
            w += "P"*rng.randrange(2,7)+a
        audit(w,c,k<10)
    print(c)


if __name__=="__main__":
    main()
