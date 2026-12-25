"""S80. Actual lattice walks, independent index counts and S77 certificate checks."""

from collections import Counter
from itertools import product
from random import Random

from between_centers import certificate
from check_joined import recount
from reflect_runs import plans,runs
from run_slides import block,draw,plan


def grouping(sites,n):
    groups = runs(sites)
    def gaps(a):
        return [(v-u)%n for u,v in zip(a,a[1:])]
    return groups, [gaps(a) for a in groups]


def rank_test(sites,groups,gaps,stats):
    for parity in (0,1):
        yp = [i for i,a in enumerate(groups) if a[0]%2!=parity]
        if any(len(groups[i]) in (2,3) for i in yp):
            continue
        info = certificate(sites,parity)
        if not info:
            continue
        gain = info["before_cost"]-info["base"]
        s = info["s"]
        f = sum(len(groups[i])==4 and gaps[i][0]==gaps[i][2]==2 for i in yp)
        b = sum(gaps[i].count(2) for i in yp)
        assert 2*s>=b+f
        h = min(s,info["a"]-info["b"])
        assert gain*56**2>=6*max(7*h,8*(h-f))**2
        stats["four"] += 1
        if not any(len(groups[i])==4 for i in yp):
            assert 1904*gain>=271*h*h
            stats["five"] += 1


def test(sites,w,stats,one=False):
    n = len(w)+2+len(w)%2
    groups,gaps = grouping(sites,n)
    r = len(groups)//2
    if not r:
        return
    rank_test(sites,groups,gaps,stats)
    summed = 0
    for _,pairs in plans(groups):
        z,trace = plan(n,pairs)
        actual = recount(w,draw(w,pairs,trace))
        assert len(actual)>=z
        stats["walks"] += 1
        summed += z
        lower = 4*r-2
        for a,b in pairs:
            x = [(v-u)%n for u,v in zip(a,a[1:])]
            y = [(u-v)%n for u,v in zip(b,b[1:])]
            def choices(f):
                sol = block(x,y,{f:(0,None)})
                return max(v-1 for v,_ in sol.values()),sol.get(3,(-99,None))[0]-1
            l,c = choices(0)
            h,d = choices(3)
            lower += max(c+h,l+d)
            stats["blocks"] += 1
        assert 2*z>=lower
        if one:
            return
    totals = []
    for p in range(2):
        x = [t for g in gaps[p::2] for t in g]
        totals.append((len(x),x.count(2)))
    (x,a),(y,b) = totals
    assert 252*(summed-r*(2*r-1)) >= 28*x*y+9*(a*b+(x-a)*(y-b))
    stats["words"] += 1


def word_of(sites,n):
    w = ["P"]*n
    for i in sites:
        w[i] = "H"
    return "".join(w)


def main():
    rng = Random(7820691)
    stats = Counter()
    for k in range(1,9):
        for gaps in product((2,3,4),repeat=k):
            sites = [k%2]
            for d in gaps:
                sites.append(sites[-1]+d)
            test(sites,word_of(sites,sites[-1]+1),stats)
    print("short",stats,flush=True)
    for j in range(450):
        sizes = [rng.choice([1,1,4,5,6,7,8,9,10]) for _ in range(2*rng.randint(1,7))]
        sites = [rng.randrange(4)]
        for i,k in enumerate(sizes):
            if i:
                sites.append(sites[-1]+rng.choice((3,5,17)))
            for _ in range(k-1):
                sites.append(sites[-1]+rng.choice((2,2,2,4,6,20)))
        w = list(word_of(sites,sites[-1]+rng.randint(1,6)))
        if j%2:
            for i in range(len(w)):
                if rng.randrange(7)==0:
                    w[i] = "H"
        test(sites,"".join(w),stats)
    print("through random",stats,flush=True)
    # Exact threshold sizes and skew parity gaps. Replay one physical reflection
    # and compute all-shifts S77 terms by rank, without a quadratic optimizer.
    for r in (500,4000):
        x = [10]*(3*r//8)+[1]*(r-3*r//8)
        y = x[:]
        if r==4000:
            y = [4]*(3*r//8)+[10]*(r//4)+[1]*(3*r//8)
        rng.shuffle(x)
        rng.shuffle(y)
        sites = [0]
        for i,(u,v) in enumerate(zip(x,y)):
            if i:
                sites.append(sites[-1]+3)
            for j in range(u-1):
                sites.append(sites[-1]+(2 if j==1 and i%11==0 else 4))
            sites.append(sites[-1]+3)
            for _ in range(v-1):
                sites.append(sites[-1]+2)
        test(sites,word_of(sites,sites[-1]+1),stats,one=True)
        info = certificate(sites,0)
        target = (6*min(sum(x),sum(y))+6+7)//8
        assert info["lower"]//2>=target
        print("r, lower, target",r,info["lower"]//2,target,flush=True)
    print("all",stats)


if __name__=="__main__":
    main()
