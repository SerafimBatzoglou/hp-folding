"""Build projected cyclic matchings directly, compare the counts and the optimum."""

from collections import Counter
from itertools import product
from random import Random

from check_balance import optimal
from check_recover import cyclic
from priced import maximum
from ranks import statistics
from recover import rows
from stretch import bounds, counts, stretch


def expand(word,row,add):
    # Each plain slot carries a pointer to the real ordered list of centers
    # for the entire stretch. A marked slot carries its original positions.
    a = len(row)
    plain = [word[t[-1]]=="X" for t in row]
    starts = []
    for j in range(a):
        if plain[j] and not plain[j-1]:
            k = 1
            while plain[(j+k)%a]:
                k += 1
            starts.append((k,j))
    extension = {i:k for (_,i),k in zip(sorted(starts,reverse=True),add)}
    groups = [None]*a
    for t,j in starts:
        group = tuple(row[(j+r)%a][0] for r in range(t))
        for r in range(t):
            groups[(j+r)%a] = group
    return [(g,t) for j,(g,t) in enumerate(zip(groups,row))
            for _ in range(1+extension.get(j,0))]


def size_losses(w,u,v,add):
    left,right = expand(w,u,add),expand(w,v,add)
    n = len(left)
    assert n==len(right)
    def one(a,b):
        demand = Counter(g for (g,_),(h,_) in zip(a,b) if g and not h)
        return sum(max(0,c-len(g)) for g,c in demand.items())
    return [one(left,z)+one(z,left) for s in range(n) for z in [right[s:]+right[:s]]]


def projected(w,left,right):
    n = len(left)
    def double(j):
        return left[j%n][0] is None and right[j%n][0] is None
    first = next(i for i in range(n) if not double(i))
    out = []
    usage = Counter()
    lost = overlap = 0
    j = first
    while j<first+n:
        a,x = left[j%n]
        b,y = right[j%n]
        if double(j):
            k = j
            while double(j):
                j += 1
            overlap += j-k
            flip = not left[(k-1)%n][0]
            src,dst = (right,left) if flip else (left,right)
            pool = [i for r in range(k,j) for i in src[r%n][1][:-1]]
            for r in range(k,j):
                i,h = pool[r-k],dst[r%n][1][-1]
                out.append((h,i) if flip else (i,h))
        else:
            if bool(a)!=bool(b):
                g = a or b
                key = bool(a),g
                usage[key] += 1
                if usage[key]>len(g):
                    lost += 1
                else:
                    out.append((key,y[-1]) if a else (x[-1],key))
            j += 1
    # Assign the used slots of each plain run to the real X's in order.
    # The arbitrary linear cut may pass through one such run.
    pairs = []
    for side in (0,1):
        line = [p[side] for p in out]
        for key in set(q for q in line if type(q)==tuple):
            g = key[1]
            pos = [i for i,q in enumerate(line) if q==key]
            # If cut inside the run, rotate the X assignments, too.
            if len(pos)<len(line) and pos[0]==0 and pos[-1]==len(line)-1:
                t = next(i for i,k in enumerate(pos) if i!=k)
                pos = pos[t:]+pos[:t]
            for i,h in zip(pos,g):
                line[i] = h
        pairs.append(line)
    # Cyclic order is automatic unless an overfull plain run was split at
    # the cut and the two pieces were assigned in the wrong order.
    assert cyclic(pairs[0],1) and cyclic(pairs[1],-1)
    assert all((w[i]=="X")!=(w[j]=="X") for i,j in zip(*pairs))
    val = sum(4-("L" in (w[i],w[j])) for i,j in zip(*pairs))
    return len(out),val,lost,overlap


def audit(w,c,brute):
    a,l,s = w.count("X"),w.count("L"),w.count("S")
    b = l+s
    if not a>b>0:
        return
    u,v = rows(w)
    best = stretch(w,3)
    assert not any(counts(w,best))
    if brute:
        for add in product(range(4),repeat=len(best)):
            if not any(size_losses(w,u,v,add)):
                assert all(x<=y for x,y in zip(add,best))
            c["fixed point comparisons"] += 1
    f0 = optimal(w.replace("S","Y").replace("L","Y"))
    w0 = maximum(w)[0]
    _,m,_ = statistics(w)
    c["circles"] += 1
    c["can stretch"] += any(best)
    for add in (best,[3]*len(best)):
        n = a+sum(add)
        k = counts(w,add)
        assert k==size_losses(w,u,v,add)
        x,y = expand(w,u,add),expand(w,v,add)
        value = 0
        for j,z in enumerate(k):
            num,val,loss,d = projected(w,x,y[j:]+y[:j])
            assert loss==z and 2*f0>=num==2*b-d-loss
            assert 2*w0>=val
            value += val
            c["shifts"] += 1
            c["dropped"] += z
        assert value>=2*n*(4*b-l)-4*b*b+l*l+m-4*sum(k)
        f,vv = bounds(w,add)
        assert f<=f0 and vv<=w0


if __name__=="__main__":
    c = Counter()
    rng = Random(85361)
    for n in range(3,10):
        for w in map("".join,product("XSL",repeat=n)):
            audit(w,c,True)
    print(c,flush=True)
    for _ in range(300):
        a = rng.randrange(8,57)
        v = ["X"]*a+rng.choices("SL",k=rng.randint(1,a-1))
        rng.shuffle(v)
        audit("".join(v),c,False)
    print(c)
