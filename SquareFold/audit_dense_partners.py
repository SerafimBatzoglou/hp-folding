"""S120. Independent subset, cyclic order, count and physical score tests."""
from collections import Counter
from itertools import product
from random import Random

from audit_coupled_marks import inspect
from bilateral import draw
from capacity import match
from dense_partners import allocate, select
from sharpen import count
from solve import best
from sparse import ceiling
from swing import schedule

rng = Random(120)
stats = Counter()


def sizes(h,p):
    out = []
    for i in h:
        if i%2==p:
            if i-2 in h:
                out[-1] += 1
            else:
                out.append(1)
    return out


def legal(h,p,mode):
    if any(j-i<2 for i,j in zip(h,h[1:])):
        return False
    x,y = sizes(h,p),sizes(h,1-p)
    if mode=="A":
        if max(x,default=0)>2 or min(y,default=2)<2:
            return False
        for j,n in enumerate(y):
            if n==2:
                after = y[j+1:]+y[:j+1]
                if sum(after[:after.index(2)])<4:
                    return False
        return True
    if max(x,default=0)>3 or min(y,default=3)<3:
        return False
    return all(n!=3 or all(x[(j+d)%len(x)]==1 for d in (-2,-1,1,2))
               for j,n in enumerate(x))


def rating(h,p):
    x = sum(i%2==p for i in h)
    return count(2*x,len(h)-x)


def audit_selection(w,p,mode,expected):
    value,h = select(w,p,mode)
    assert legal(h,p,mode) and all(w[i]=="H" for i in h)
    assert value==rating(h,p)==expected,(w,p,mode,expected,value,h)
    stats["selection optima"] += 1


def subsets(n):
    for p,mode in product((0,1),"AB"):
        choices = []
        for mask in range(1<<n):
            if not mask&(mask<<1):
                h = [j for j in range(n) if mask>>j&1]
                if legal(h,p,mode):
                    choices.append((mask,rating(h,p)))
        for s in range(1<<n):
            w = "".join("PH"[s>>j&1] for j in range(n))
            optimum = max(v for mask,v in choices if s&mask==mask)
            audit_selection(w,p,mode,optimum)


def planted():
    # Longer than the exhaustive small words, stressing the cyclic joins.
    prng = Random(1201)
    patterns = [(2,3,2),(2,2,4),(2,4,2,3),(3,1,1,2,1),(2,3,3),(2,4,4),
                (3,1,1,3,1,1),(2,1,1,3,1,1),(3,1,2,1,1),(2,4,2,4)]
    for sizes0 in patterns:
        for j in range(len(sizes0)):
            sites = []
            for size in sizes0[j:]+sizes0[:j]:
                a = sites[-1]+4 if sites else 0
                sites.extend(range(a,a+2*size,2))
            sites.extend(range(sites[-1]+3,sites[-1]+9,2))
            sites += prng.sample(sorted(set(range(sites[-1]))-set(sites)),2)
            sites.sort()
            w = "".join("H" if i in sites else "P" for i in range(sites[-1]+1))
            for p,mode in product((0,1),"AB"):
                high = 0
                for mask in range(1<<len(sites)):
                    h = [v for k,v in enumerate(sites) if mask>>k&1]
                    if rating(h,p)>high and legal(h,p,mode):
                        high = rating(h,p)
                audit_selection(w,p,mode,high)


def random_word(mode):
    # Near the two spacing thresholds, in both orientations. Cuts may split runs.
    k = rng.randint(2,8)
    if mode=="A":
        xc = [rng.choice((1,1,2)) for _ in range(3*k)]
        yc = sum((rng.choice(([2,3,3],[2,4],[3,5],[4,7],[2,9])) for _ in range(k)),[])
    else:
        xc = sum((rng.choice(([3,1,1],[2,2,1,1],[3,1,1,2,1,1])) for _ in range(k)),[])
        yc = [rng.choice((3,3,4,5,7)) for _ in range(k+1)]
    labels = [0]*len(xc)+[1]*len(yc)
    rng.shuffle(labels)
    seq = [(t,(xc if t==0 else yc).pop()) for t in labels]
    h = []
    for t,c in seq:
        first = (rng.choice((0,1)) if not h else
                 h[-1]+rng.choice((4,4,6,12) if old==t else (3,3,5,11)))
        h.extend(range(first,first+2*c,2))
        old = t
    p = (h[0]+seq[0][0])%2
    w = "".join("H" if i in h else "P" for i in range(h[-1]+rng.randint(1,5)))
    assert legal(h,p,mode)
    return w,p,h


def physical(w,p,h,pairs):
    plan = allocate(h,p,pairs)
    order = [i for a,b in plan for i in a]+[i for a,b in plan[::-1] for i in b[::-1]]
    assert len(order)==len(set(order)) and set(order)<=set(h)
    assert sum(a>b for a,b in zip(order,order[1:]+order[:1]))==1
    price = sum(len(a)+len(b)-1 for a,b in plan)
    assert price>=len(pairs)
    n = len(w)+4+len(w)%2
    value,steps = schedule(plan,n,required=2*price)
    path = draw(w,steps)
    assert inspect(w,path)>=value>=price
    stats["folds"] += 1
    stats["strict gains over token count"] += int(price>len(pairs))
    old = None
    for a,b in plan:
        stats["changes"] += int(old is not None and old!=a[0]%2)
        old = a[0]%2
        stats["singles"] += int(len(a)+len(b)==2)
        g = a if len(a)==2 else b
        stats["long internal gaps"] += int(len(g)==2 and abs(g[0]-g[1])>2)


def structured():
    for mode in "AB":
        for t in range(150):
            w,p,h = random_word(mode)
            bound = rating(h,p)
            pairs = match(h,p)
            assert len(pairs)>=bound
            physical(w,p,h,pairs)
            # Arbitrary deletions can leave one copy, split a cluster or erase a block.
            selected = [v for v in pairs if rng.randrange(3)]
            if selected:
                physical(w,p,h,[(b,a) for a,b in selected[::-1]])
            if t<10:
                audit_selection(w,p,mode,bound)
                dense = "".join("H" if c=="H" or rng.randrange(3)==0 else "P" for c in w)
                val,g = select(dense,p,mode)
                assert val>=bound and legal(g,p,mode)
                shadow = "".join("H" if i in g else "P" for i in range(len(dense)))
                physical(shadow,p,g,match(g,p))
            if t<3:
                assert 8*inspect(w,best(w))>=3*ceiling(w)
                stats["full solver"] += 1


def obstruction():
    # Eight centers with every token matched. A partner remains unused.
    h = [0,2,6,8,12,14,18,20,23,25,29,31,35,37,41,43,47,49,51,55,57,61,63,67,69]
    w = "".join("H" if i in h else "P" for i in range(70))
    assert sizes(h,1)==[2,2,2,2,3,2,2,2]
    pairs = list(zip([i for i in h[:8] for _ in range(2)],h[8:][::-1]))
    plan = allocate(h,0,pairs)
    assert len(pairs)==16 and len(plan)==8
    for ls in (plan,[(b[::-1],a) for a,b in plan[::-1]]):
        v,steps = schedule(ls,74,required=0)
        assert v==inspect(w,draw(w,steps))==15
    stats["fixed plans missing one contact"] += 2
    for omit in h[8:]:
        yy = [j for j in h[:7:-1] if j!=omit]
        plan = [((v,),tuple(yy[2*i:2*i+2])) for i,v in enumerate(h[:8])]
        v,steps = schedule(plan,74,required=0)
        assert v==inspect(w,draw(w,steps))==15+(omit in (55,57,61,63))
        stats["repaired by one omission"] += v==16


def arithmetic():
    for m in range(7,10001):
        for x,y in ((m,m),(m,m+1),(m+1,m)):
            assert 8*count(2*x,y)>=3*(2*m+1+(x!=y))
            stats["rounding tests"] += 1


if __name__=="__main__":
    arithmetic()
    for n in range(12):
        subsets(n)
    structured()
    planted()
    obstruction()
    print(dict(stats))
