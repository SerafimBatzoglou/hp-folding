"""Exercise S65 at short turns, long hooks, skipped partners and free ends."""

from collections import Counter
from random import Random

from check_joined import recount
from check_selection import ok
from hook_pairs import draw, eligible, fold, realize
from priced import both
from selection import guaranteed, optimize


def make(rng, specs, noise):
    # A block describes a sequence of X components and the partner units
    # facing it. A component of type A or B is a two-step pair. Its three
    # step join is on the way in (A) or on the way out (B). The letter X
    # gives just one center. Insert an actual Y between successive parts.
    left, right = [], []
    side = 1
    order = []
    total = 0

    def long():
        return rng.choice([5, 5, 5, 7, 9, 15])

    def odd():
        return rng.choice([3, 3, 3, 5, 9])

    def put(arm, gap):
        arm.append((arm[-1]+gap) if arm else 0)
        return len(arm)-1

    for j,(parts,units) in enumerate(specs):
        xs, ys = (left,right) if side==1 else (right,left)
        ix, iy = [], []
        for k,t in enumerate(parts):
            if k:
                put(xs, 3 if parts[k-1]=="B" else long())
            ix.append(put(xs, 3 if t=="A" else long() if t=="B" else odd()))
            if t!="X":
                ix.append(put(xs,2))
        assert len(ix)==len(units)
        for t in units:
            if iy:
                gap = 2 if t=="T" else rng.choice([4,4,6,8,12])
            elif j:
                last = specs[j-1][0][-1]
                gap = 3 if last=="B" else long() if last=="A" else odd()
            else:
                gap = 0
            iy.append(put(ys,gap))
            if t!="L":
                iy.append(put(ys,2))
            total += 3+(t!="L")
        order.append((side,ix,iy))
        side = -side
    end = left[-1]+right[-1]+long()
    right = [end-i for i in right]
    h = sorted(left+right)
    word = ["P"]*(end+1)
    for i in h:
        word[i] = "H"
    if noise:
        for i in range(len(word)):
            if rng.randrange(8)==0:
                word[i]="H"
    plan = []
    for sign,ix,iy in order:
        a,b = (left,right) if sign==1 else (right,left)
        plan.append((sign,[a[k] for k in ix],[b[k] for k in iy]))
    return "".join(word),h,plan,total


def exercise(rng, specs, count, noise=False, full=False):
    w,h,plan,cost = make(rng,specs,noise)
    n = len(w)+4+len(w)%2
    assert ok(h,0,n) and eligible(h,0,n,one_sided=True)
    count["outside old test"] += not eligible(h,0,n)
    for order in both(plan):
        value,moves = realize(w,order)
        assert 2*value >= cost - (len(order)==1)
        v,claims = draw(w,moves)
        actual = recount(w,v)
        distinct = {tuple(sorted(e)) for e in claims}
        assert len(distinct)==value==len(claims) and distinct<=actual
        count["drawings"] += 1
        count["claims"] += value
        count["horizontal hook doubles"] += sum(isinstance(kind,int) and r>0
                                                 for *_,r,kind,_ in moves)
        k = 0
        for _,xs,ys in order:
            k += len(xs)
            z = moves[k-1][3]
            unused = len(ys)-ys.index(z)-1
            assert 0 <= unused <= 2
            count["two unused"] += unused==2
    if full:
        x = sum(i%2==0 for i in h)
        y = len(h)-x
        g = guaranteed(x,y)
        assert len(recount(w,fold(w,h,0))) >= g
        count["optimal plans"] += 1
        if min(x,y)>=3:
            assert g >= (6*min(x,y)+13)//8
        if len(w)<145:
            val,keep,p,joined = optimize(w)
            assert val>=g
            assert len(recount(w,fold(w,keep,p,joined)))>=val
            count["two-parity optimizations"] += 1


def main():
    rng = Random(7771244)
    c = Counter()
    for _ in range(75):
        for even in (False,True):
            first = ("XX","LL") if even else ("X","L")
            exercise(rng,[first,("AB","SSSS"),("X","L")],c)
            exercise(rng,[first,("B","SS"),("X","L")],c)
    print(c,flush=True)
    for k in range(1000):
        specs = []
        for _ in range(rng.randint(2,6)):
            parts = "".join(rng.choices("XAB",k=rng.randint(1,3)))
            m = len(parts)*2-parts.count("X")
            units = rng.choice("LS")+"".join(rng.choices("LSST",k=m-1))
            specs.append((parts,units))
        exercise(rng,specs,c,k%3==1,k%5==0)
    print(c)
    assert min(c.values()) > 0


if __name__=="__main__":
    main()
