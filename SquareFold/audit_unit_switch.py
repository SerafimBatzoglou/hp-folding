"""S85 adversarial audit. Literal contacts, direct search and two physical readings."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from bilateral import draw, groups, price
from hook_pairs import unit_options
from swing import schedule
from unit_switch import search, symmetric, candidate, costs, lists

stats = Counter()


def physical(w,plan,unit):
    if not plan:
        return
    n = len(w)+4+len(w)%2
    if unit:
        req = sum(len(a)+len(b)-1 for a,b in plan)
        count,moves = schedule(plan,n,choices=unit_options,required=2*req)
    else:
        count,moves = schedule(plan,n)
        req = sum(price(*p) for p in plan)//2
    pts = draw(w,moves)
    assert len(w)==len(pts)==len(set(pts))

    def dist(i,j):
        return sum(abs(a-b) for a,b in zip(pts[i],pts[j]))
    assert all(dist(i,i+1)==1 for i in range(len(w)-1))
    claims = set()

    def add(i,j):
        edge = tuple(sorted((i,j)))
        assert w[i]==w[j]=="H" and dist(i,j)==1 and edge not in claims
        claims.add(edge)
    last = None
    for s,x,y,z,kind,out in moves:
        if last:
            i,j = last if s>0 else last[::-1]
            if kind=="unit":
                assert min(s*(x-i)%n,s*(j-y)%n)==1
                if s*(x-i)%n==1:
                    add(j,y)
                else:
                    add(i,x)
            if kind=="square":
                add(i,x)
                add(j,y)
            if kind in ("right","share"):
                add(x,j)
            if kind=="left":
                add(i,y)
        add(j if kind=="side" else x,y)
        if y!=z:
            add(x,z)
        stats[kind] += 1
        last = (x,z) if s==1 else (z,x)
    true = sum(b>a+1 for a,b in claims)
    assert len(claims)==count and true>=req-costs(plan,n)
    stats["caps"] += count-true
    stats["drawings"] += 1
    stats["noncovalent"] += true


def direct(w,p):
    """Brute force on the original H indices with no compression."""
    n = len(w)+4+len(w)%2
    h = [i for i,ch in enumerate(w) if ch=="H"]
    hh = h+[i+n for i in h]

    @lru_cache(None)
    def go(a,b):
        val = 0
        for i in hh:
            if not a<i<b or i-a<(3 if a%2==p else 1):
                continue
            for j in hh:
                if not i<j<b or b-j<(3 if b%2==p else 1) or (j-i)%2==0:
                    continue
                val = max(val,feed(i,j))
        return val

    def feed(i,j):
        result = 1+max(-int(j-i==1),go(i,j) if j-i>1 else -1)
        if j-i>=3:
            a,b = (i,j-2) if i%2==p else (i+2,j)
            if a in hh and b in hh:
                result = max(result,2+(go(a,b) if b-a>1 else -1))
        return result
    return max([0]+[feed(i,j)-int(i+n-j==1) for i in h for j in hh
                    if i<j<i+n and (i-j)%2])


def row(centers,units,sign):
    # Explicit parenthesis cancellation by repeated cyclic deletion.
    # In both readings X precedes a Y wrapping around it.
    tokens = [(x,) for x in centers]+units
    tokens.sort(key=lambda t:(sign*sum(t)/len(t),t[0] not in centers))
    rem = tokens[:]
    while any(t[0] not in centers for t in rem):
        k = next(i for i,t in enumerate(rem) if t[0] not in centers and rem[i-1][0] in centers)
        del rem[k]
        del rem[k-1]
    if not rem:
        return [(x,g,i) for i,(x,g) in enumerate(zip(
            [t for t in tokens if t[0] in centers],
            [t for t in tokens if t[0] not in centers]),1)]
    shift = tokens.index(rem[0])
    tokens = tokens[shift:]+tokens[:shift]
    slots = []
    rank = 0
    pending = []
    for t in tokens:
        if t in rem:
            assert not pending
            slots.append((t,None,0))
            rank = 0
        elif t[0] in centers:
            pending.append(t)
        else:
            rank += 1
            slots.append((pending.pop(0),t,rank))
    assert not pending
    return slots


def nested(part):
    chain = [a[0] for a,b in part]+[b[0] for a,b in reversed(part)]
    return not chain or (len(set(chain))==len(chain) and
                         sum(x>y for x,y in zip(chain,chain[1:]+chain[:1]))==1)


def split(pairs):
    for i in range(len(pairs)):
        p = pairs[i:]+pairs[:i]
        if nested(p):
            return [p,[]]
        for j in range(1,len(p)):
            if nested(p[:j]) and nested(p[j:]):
                return [p[:j],p[j:]]
    raise AssertionError(pairs)


def check_rows(w,x,y,opt):
    n = len(w)+4+len(w)%2
    centers = []
    for i in x:
        if not centers or i-centers[-1]>=4:
            centers.append(i)
    units = groups(y)
    a,b = len(centers),len(units)
    if not b or a<b:
        return
    forward,reverse = [row(centers,units,s) for s in (1,-1)]
    seen = set()
    total = loss = 0
    for shift in range(a):
        pairs = []
        for (u,g,i),(v,h,j) in zip(forward,reverse[shift:]+reverse[:shift]):
            if not i and not j:
                continue
            l,r = (u,h) if a==b or (j and i<=j) else (g,v)
            assert (l,r) not in seen
            seen.add((l,r))
            total += len(l)+len(r)-1
            pairs.append((l,r))
        stats["alignments"] += 1
        for p in split(pairs):
            removed = 0
            net = sum(len(l)+len(r)-1 for l,r in p)
            incidences = sum(abs(i-j)==1 for l,r in p for i in l for j in r)
            while p and any(l[0] in centers and r[0]<l[0]<r[-1] or
                            r[0] in centers and l[0]<r[0]<l[-1] for l,r in [p[0],p[-1]]):
                for j in (0,-1):
                    if p:
                        l,r = p[j]
                        if r[0]<l[0]<r[-1] or l[0]<r[0]<l[-1]:
                            p.pop(j)
                            removed += 2
            p = [(l,r[::-1]) for l,r in p]
            seq = [i for l,r in p for i in l]+[i for l,r in reversed(p) for i in reversed(r)]
            if seq:
                assert len(set(seq))==len(seq)
                assert sum(i>j for i,j in zip(seq,seq[1:]+seq[:1]))==1
            for (u,v),(g,h) in zip(p,p[1:]):
                assert (g[0]-u[-1])%n >= (3 if u[0] in centers else 1),(w,x,y,forward,reverse,shift,p,pairs)
                assert (v[-1]-h[0])%n >= (3 if v[0] in centers else 1),(w,x,y,forward,reverse,shift,p,pairs)
            charged = removed+costs(p,n)
            assert charged<=incidences and opt>=net-charged
            loss += charged
    adj = sum(abs(i-j)==1 for i in centers for j in y)
    assert loss<=2*adj
    assert total>=2*a*len(y)-2*b*b+(2*b-len(y))**2
    assert 2*a*opt>=total-loss
    stats["touching losses"] += loss
    stats["row tests"] += 1


def random_plans(rng):
    for k in range(600):
        p = q = 0
        left = True
        hits = []
        for i in range(rng.randint(2,32)):
            if i:
                if rng.random()<.6:
                    step = rng.choice((1,1,3,5)),rng.choice((3,5,7))
                    left = not left
                else:
                    step = rng.choice((4,6,8)),rng.choice((2,4,6))
                d,e = step if left else step[::-1]
                p,q = p+d,q+e
            extra = rng.randrange(2)
            x,y = (p,),(q,)
            if extra:
                if left:
                    q += 2
                    y += (q,)
                else:
                    p += 2
                    x += (p,)
            hits.append((x,y))
        # A unit closing cap in half the tests.
        end = p+q+rng.choice((1,3))
        plan = [(x,tuple(end-i for i in y)) for x,y in hits]
        used = {i for pair in plan for arm in pair for i in arm}
        word = ''.join('H' if i in used or rng.random()<.3 else 'P' for i in range(end+1))
        physical(word,plan,True)


def check(w,brute):
    h = lists(w)
    for p in (0,1):
        x,y = h[p],h[1-p]
        if not x or not y:
            continue
        k,plan = search(w,p)
        if brute:
            assert k==direct(w,p),(w,p,k,plan)
            stats["direct optima"] += 1
        physical(w,plan,True)
        check_rows(w,x,y,k)
        f,t = symmetric(w,x,y)
        physical(w,t,False)
        a,b = len(groups(x)),len(groups(y))
        edges = sum(abs(i-j)==1 for i in x for j in y)
        assert (2*f+1)*(a+b)+2*edges>=len(x)*len(y)+2*a*b
    if not brute:
        candidate(w)


if __name__=="__main__":
    rng = Random(851)
    random_plans(rng)
    for n in range(1,12):
        for s in product('HP',repeat=n):
            check(''.join(s),True)
    for j in range(240):
        check(''.join(rng.choices('HHP',k=rng.randrange(15,86))),False)
    for m in (17,18,22,53,54,98,99,127,128,129):
        for n in (m,m+1,(283*m+215)//216+10,2*m):
            # Full-length HH and interleaved patterns on both parities.
            for side in (0,1):
                s = [side]*m+[1-side]*n
                rng.shuffle(s)
                pos = -1
                w = []
                for parity in s:
                    pos += 1
                    if pos%2!=parity:
                        w.append("P")
                        pos += 1
                    w.append("H")
                candidate("".join(w))
                stats["large inputs"] += 1
    print(dict(stats))
