"""S122. Direct tests on the original circular token positions."""
from collections import Counter
from itertools import product
from random import Random

from recover import rows, pattern, runs
from spare_partners import halves, match
from surplus import shifts


stats = Counter()


def check_row(w,row,d):
    n = len(w)
    assert len(row)==len(set(row))
    if len(row)<2:
        return
    steps = [(d*(j-i))%n for i,j in zip(row,row[1:]+row[:1])]
    assert sum(steps)==n
    for i,t,j in zip(row,steps,row[1:]+row[:1]):
        if w[i]!="X" or w[j]=="X":
            continue
        k = 0
        while w[(j+d*(k+1))%n]!="X":
            k += 1
        free = sum(w[(i+d*h)%n]=="X" for h in range(1,t))
        assert free>=k,(w,row,d,i,j,k,free)
        stats["transitions"] += 1
        stats["positive obligations"] += bool(k)
        stats["sharp positive"] += 0<k==free


def price(w,pairs):
    return sum(3+("S" in (w[i],w[j])) for i,j in pairs)


def inspect(w,both):
    x,s,l = map(w.count,("X","S","L"))
    b = s+l
    lengths = [[q for _,q in runs(pattern(w,r))] for r in rows(w)]
    flip = max(lengths[0])>max(lengths[1])
    c = sum(min(j,k) for j in lengths[0] for k in lengths[1])
    for reverse in ((flip,not flip) if both else (flip,)):
        total = recoveries = best = 0
        for pairs,events in shifts(w,reverse):
            assert all((w[i]=="X")!=(w[j]=="X") for i,j in pairs)
            for arm in (0,1):
                check_row(w,[t[arm] for t in pairs],1-2*arm)
            total += price(w,pairs)
            recoveries += len(events)
            stats["shared slots"] += sum(shared for _,_,shared in events)
            stats["shifts"] += 1
            best = max(best,price(w,pairs))
            if both:
                a,z = halves(w,pairs)
                assert price(w,a)+price(w,z)==price(w,pairs)
                for part in (a,z):
                    used = [i for i,_ in part]+[j for _,j in reversed(part)]
                    assert len(used)==len(set(used))
                    if used:
                        assert sum(i>j for i,j in zip(used,used[1:]+used[:1]))==1
                    for i in range(1,len(part)):
                        pos = pairs.index((part[i][1],part[i][0]))
                        assert pairs[(pos+1)%len(pairs)]==part[i-1][::-1]
        assert recoveries==c
        if reverse==flip:
            assert total>=2*x*(4*b-l)-4*b*b+l*l+3*c+s
            if both:
                high,_ = match(w)
                assert 2*high>=best
                if 2*s+l in (x,x+1):
                    assert 2*high>=3*(x+1)
        stats["readings"] += 1


if __name__=="__main__":
    for n in range(3,16):
        for w in product("XS",repeat=n):
            if w.count("X")>w.count("S")>0:
                inspect("".join(w),False)
    print("binary",dict(stats),flush=True)
    stats.clear()
    for n in range(3,10):
        for w in product("XSL",repeat=n):
            if 2*w.count("X")>n and "L" in w and "S" in w:
                inspect("".join(w),True)
    rng = Random(122)
    for _ in range(160):
        a = rng.randint(9,70)
        s = rng.randint(2,a//2-1)
        w = list("X"*a+"S"*s+"L"*(a+a%2-2*s))
        rng.shuffle(w)
        inspect("".join(w),True)
    print("weighted",dict(stats))
