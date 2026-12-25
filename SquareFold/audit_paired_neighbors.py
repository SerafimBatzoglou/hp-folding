"""S123. Independent physical score, subset, nesting and reversal tests."""
from collections import Counter
from itertools import combinations, product
from random import Random

from bilateral import draw
from paired_neighbors import choose,embed,fold,schedule,both,penalty
from cluster_pairs import maximum
from sharpen import count

stats = Counter()


def inspect(w,walk):
    assert len(walk)==len(w)==len(set(walk))
    def neighbors(i,j):
        return sum(abs(u-v) for u,v in zip(walk[i],walk[j]))==1
    assert all(neighbors(i,i+1) for i in range(len(w)-1))
    h = [i for i,c in enumerate(w) if c=="H"]
    s = sum(neighbors(i,j) for i,j in combinations(h,2) if i+1<j)
    stats["physical walks"] += 1
    stats["contacts"] += s
    return s


def word(h,n):
    s = ["P"]*n
    for i in h:
        s[i] = "H"
    return "".join(s)


def local(gaps):
    # Make two real arms with outside length seven and inside length three.
    a,b = [0],[0]
    for d,e in gaps:
        a.append(a[-1]+d)
        b.append(b[-1]+e)
    n = a[-1]+b[-1]+10
    b = [n-7-i for i in b]
    pairs = list(zip(a,b))
    w = word(a+b,n-5)  # odd length, hence five padding sites
    possible = 0
    for i in range(1,len(a)-1):
        if len({a[j]%2 for j in (i-1,i,i+1)})!=1:
            continue
        xs = min(a[i]-a[i-1],a[i+1]-a[i])
        ys = min(b[i-1]-b[i],b[i]-b[i+1])
        possible += min(xs,ys)==2<max(xs,ys)
    need = (3*len(pairs)-max(0,possible-1))//2
    best = 0
    for j,order in enumerate((pairs,[(y,x) for x,y in reversed(pairs)])):
        earned,steps = schedule(order,n)
        assert inspect(w,draw(w,steps))>=earned
        if not j and earned<need:
            stats["needed reversal"] += 1
        best = max(best,earned)
    assert best==both(pairs,n)[0]>=need
    stats["gap lists"] += 1


def value(h):
    x = sum(i%2==0 for i in h)
    iso = sum(not any(abs(i-j)==2 for j in h) for i in h)
    return 3*count(x,len(h)-x)-max(0,iso-1)


def audit_selection(w):
    z,h = choose(w)
    assert all(w[i]=="H" for i in h) and all(j-i>=2 for i,j in zip(h,h[1:]))
    avail = [i for i,c in enumerate(w) if c=="H"]
    expected = 0
    for k in range(len(avail)+1):
        for sub in combinations(avail,k):
            if all(j-i>=2 for i,j in zip(sub,sub[1:])):
                expected = max(expected,value(sub))
    assert z==expected==value(h),(w,z,h,expected)
    earned,walk = fold(w,h)
    assert inspect(w,walk)>=earned>=z//2
    stats["subset optima"] += 1


def nested(h,pairs):
    if not pairs:
        return
    p = embed(h,pairs)
    assert len(p)==len(pairs) and all(i%2!=j%2 for i,j in p)
    flat = [i for i,j in p]+[j for i,j in reversed(p)]
    assert len(set(flat))==len(flat)
    assert sum(a>b for a,b in zip(flat,flat[1:]+flat[:1]))==1
    for j in (0,1):
        arm = [i[j] for i in p]
        if j:
            arm.reverse()
        for a,b in zip(arm,arm[1:]):
            if a%2==b%2:
                t = h.index(a)
                assert next(v for v in h[t+1:]+h[:t] if v%2==a%2)==b
    n = max(h)+1
    w = word(h,n)
    val,steps = both(p,n+4+n%2)
    assert inspect(w,draw(w,steps))>=val>=(3*len(p)-penalty(h))//2
    stats["matched lists"] += 1
    stats["reassigned"] += int(p!=[(h[i],h[j]) for i,j in pairs])


def all_lists():
    # Every cut, every nested sublist, all circular color words up to eight.
    for t in range(2,9):
        for colors in product(range(2),repeat=t):
            h = [colors[0]]
            for b in colors[1:]:
                h.append(h[-1]+(3 if h[-1]%2!=b else 2+2*(len(h)%3==0)))
            for k in range(1,t//2+1):
                for sub in combinations(range(t),2*k):
                    for a in range(2*k):
                        q = sub[a:]+sub[:a]
                        pairs = list(zip(q[:k],reversed(q[k:])))
                        if all(colors[i]!=colors[j] for i,j in pairs):
                            nested(h,pairs)


def stress(rng):
    for k in range(300):
        # Long runs of arbitrary odd and even clusters, then exceptional singletons.
        h = []
        for t in range(rng.randint(4,31)):
            size = rng.randint(1 if k%3==2 else 2,10)
            if k%3==1 and t==1:
                size = 1
            i = h[-1]+rng.choice((3,4,5,6,7,10)) if h else rng.randrange(4)
            h.extend(range(i,i+2*size,2))
        w = word(h,h[-1]+rng.randint(1,5))
        f,pairs = maximum([i%2 for i in h],[i%2 for i in h])
        nested(h,pairs)
        val,walk = fold(w,h)
        x = sum(i%2 for i in h)
        m = min(x,len(h)-x)
        assert inspect(w,walk)>=val>=(3*f-penalty(h))//2
        if k%3!=2 and m>=2:
            assert 4*val>=3*(m+1)
            stats["dense or one exception"] += 1


if __name__=="__main__":
    rng = Random(123)
    for k in range(6):
        for gaps in product(((2,2),(2,4),(4,2),(4,4),(3,3)),repeat=k):
            local(gaps)
    for _ in range(250):
        local([rng.choice([(2,2),(2,10),(8,2),(6,14),(5,3),(3,11)])
               for _ in range(rng.randint(5,40))])
    for k in range(12):
        for w in product("HP",repeat=k):
            audit_selection("".join(w))
    print(dict(stats),flush=True)
    all_lists()
    stress(rng)
    print(dict(stats))
