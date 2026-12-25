"""Audit both offset signs on actual circular lists, then test the two cuts."""

from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random

from bundles import schedule
from chain import plan
from check_joined import recount
from check_recover import cyclic
from offsets import align, coefficient, groups, kernel, split, terms
from sparse import realize


def run_ids(pos):
    h = len(pos)
    which = {}
    runs = {}
    for i,t in enumerate(pos):
        if (t-pos[i-1])%2:
            sites = [i]
            while (pos[(sites[-1]+1)%h]-t)%2==0:
                sites.append((sites[-1]+1)%h)
            runs[i] = sites
            which.update((k,i) for k in sites)
    return runs,which


def check(pos,word,L,stats,draw):
    h = len(pos)
    runs,which = run_ids(pos)
    if not runs:
        return
    r = len(runs)//2
    a,m = sorted((sum(i%2 for i in pos),sum(i%2==0 for i in pos)),reverse=True)
    info = terms(pos,L)
    chosen = set(pos)
    ring = "".join("H" if i in chosen else "P" for i in range(len(word)+2+len(word)%2))
    # Count the product using the actual two boundaries of each expansion.
    gross = Counter()
    costs = Counter()
    debit = Counter()
    hits = Counter()
    best = paid = raw = charge = 0
    for s in range(h):
        pairs,payment,add,loss = align(pos,s,L)
        seq = groups(pos,s,L)
        assert cyclic([i for i,j in pairs],1) and cyclic([j for i,j in pairs],-1)
        assert all((pos[i]-pos[j])%2 for i,j in pairs)
        whole = len(pairs)
        for g in seq:
            if not g.k:
                continue
            f = (g.start+g.size*g.forward)%h
            b = (s-g.start-g.size*(not g.forward)+1)%h
            assert f in runs and b in runs
            gross[f,b] += g.k
            stats["positive" if g.size else "zero"] += g.k
        for left,right in zip(seq[-1:]+seq[:-1],seq):
            if left.color!=right.color:
                continue
            start = (left.start+left.size)%h
            stop = right.start
            size = (stop-start)%h
            x,y = which[start],which[(s-start)%h]
            assert pos[x]%2==pos[y]%2
            # The shorter run coincides with the common piece.
            assert min(len(runs[x]),len(runs[y]))==size
            assert len(runs[x])!=len(runs[y])
            over = left.k+right.k-size
            costs[x,y] += max(0,over+1)
            if size>=2:
                debit[pos[x]%2] += max(0,over)
            stats["contested"] += over>0
        if L==2:
            # Read every lost hook directly from the final rung sequence.
            # The skipped run is on the side opposite the one short gap.
            for (a0,b0),(a1,b1) in zip(pairs[-1:]+pairs[:-1],pairs):
                for arm,i,j,u,v in ((0,a0,a1,b1,b0),(1,b1,b0,a0,a1)):
                    if pos[j]-pos[i]!=2 or (v-u)%h<=1:
                        continue
                    start = (u+1)%h
                    assert start in runs and len(runs[start])==(v-u)%h-1
                    assert which[i]==which[j] and len(runs[which[i]])>len(runs[start])
                    if len(runs[start])>=2:
                        hits[arm,i,start] += 1
                        assert hits[arm,i,start]<=2
                        stats["short charges"] += 1
        stats["trimmed"] += sum(g.k+g.size for g in seq)-whole
        raw += add
        charge += loss
        paid += payment-4
        subtotal = 0
        pieces = split(h,pairs)
        assert sorted(sum(pieces,[]))==sorted(pairs)
        for part in pieces:
            if not part:
                continue
            order = [i for i,j in part]+[j for i,j in reversed(part)]
            assert len(order)==len(set(order)) and cyclic(order,1)
            ranks = [(pos[i],pos[j]) for i,j in part]
            values = schedule(ring,ranks)[0]
            subtotal += sum(values)
            best = max(best,*values)
            if draw:
                for t in (0,1):
                    moves = schedule(ring,ranks,trace=t)[1]
                    edges = recount(word,realize(len(word),ranks,moves))
                    assert all(tuple(sorted(e)) in edges for e in ranks)
                    assert len(edges)>=values[t]
                    stats["walks"] += 1
        assert subtotal>=payment-4,(pos,L,s,payment,subtotal,pairs)
        stats["alignments"] += 1
    assert raw==info["raw"]==sum(gross.values())
    assert charge<=sum(costs.values())
    assert paid>=2*info["guarantee"],(pos,L,paid,info)
    for i,j in product(runs,repeat=2):
        if (pos[i]-pos[j])%2:
            # Endpoints i,j are the first sites on forward runs.
            assert gross[i,j]==min(L,len(runs[which[(i-1)%h]]),len(runs[which[(j-1)%h]]))*min(
                L,len(runs[i]),len(runs[j])), (pos,L,i,j,gross[i,j])
        else:
            assert costs[i,j]<=kernel(len(runs[i]),len(runs[j]),L)
    if L==2:
        for p in (0,1):
            t = Counter(len(row) for i,row in runs.items() if pos[i]%2==p)
            assert debit[p]<=2*t[2]*t[3]
        z = sum(len(row)==1 for row in runs.values())
        if 2*z<=r:
            value = Fraction(89,14)*r*r-13*r*z+5*z*z-Fraction(9,56)*r*max(0,5*r-m)
            assert info["guarantee"]-info["base"]>=value
    if min(map(len,runs.values()))>=L and L>=2:
        c = coefficient(L)
        if L==2:
            c -= max(0,5*r-m)*Fraction(9,56*r)
        assert info["guarantee"]-info["base"]>=c*r*r
        stats["minimum size"] += 1
    if draw:
        assert best<=plan(word,extended=True)[0]
        stats["search"] += 1
    stats["cases"] += 1


def main():
    stats = Counter()
    for h in range(2,10):
        for gaps in product((2,3,4),repeat=h-1):
            pos = [0]
            for gap in gaps:
                pos.append(pos[-1]+gap)
            w = "H"+"".join("P"*(g-1)+"H" for g in gaps)
            for L in (1,2,3,5):
                check(pos,w,L,stats,h<=6)
    print("short",stats,flush=True)
    rng = Random(7907)
    for j in range(480):
        L = rng.choice([2,2,2,3,4,5,6])
        r = rng.randint(1,6)
        pos = [rng.randrange(2)]
        for i in range(2*r):
            if i:
                pos.append(pos[-1]+rng.choice((3,3,5,7)))
            for _ in range(rng.randint(1 if j%3==0 else L,L+4)-1):
                pos.append(pos[-1]+rng.choice((2,2,4,6) if (i+j//4)%2 else (2,2,2,4)))
        use = set(pos)
        word = "".join("H" if i in use or (j%2 and rng.randrange(12)==0)
                       else "P" for i in range(pos[-1]+1))
        check(pos,word,L,stats,j<90)
    print("all",stats)


if __name__=="__main__":
    main()
