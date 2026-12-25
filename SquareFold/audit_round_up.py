"""Independent interval, shift-count and physical checks of the rounding theorem."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from check_recover import cyclic
from priced import maximum, both, optimize, draw, fold, units, blocks
from ranks import statistics
from recover import rows, alignment, pattern
from round_up import varied, spare, raise_score
from sparse import ceiling


def independent(w):
    # Keep a separate optimum for each of the four orientation sets on
    # each linear interval. The algorithm instead rewards switch counts.
    n = len(w)
    low = [{0:0} for _ in w]
    now = low
    for k in range(2,n+1):
        nxt = []
        for i in range(n):
            j = (i+k-1)%n
            v = now[i].copy()
            for mask,num in now[(i+1)%n].items():
                v[mask] = max(v.get(mask,0),num)
            if (w[i]=="X")!=(w[j]=="X"):
                for mask,num in low[(i+1)%n].items():
                    key = mask|(1 if w[i]=="X" else 2)
                    v[key] = max(v.get(key,0),num+3+("S" in (w[i],w[j])))
            nxt.append(v)
        low,now = now,nxt
    return max((v,k==3) for t in now for k,v in t.items())


def available(w,h):
    for i in range(len(w)):
        x = 0
        s,l = w.count("S"),w.count("L")
        for t in w[i:]+w[:i]:
            x += t=="X"
            s -= t=="S"
            l -= t=="L"
            for j in range(s+1):
                z = h+3-4*j
                if z>=6 and z%6==0 and z//3<=l and j+z//3-1<=x:
                    return True
    return False


def test(w,c):
    a = w.count("X")
    l = w.count("L")
    b = len(w)-a
    if not a>b>0:
        return
    h,pairs = varied(w)
    assert h==maximum(w)[0]
    sides = {w[i]=="X" for i,j in pairs}
    assert independent(w)==(h,len(sides)>1)
    assert sum(3+("S" in (w[i],w[j])) for i,j in pairs)==h
    arc = spare(w,h) if h%2 else None
    if h%2:
        assert bool(arc)==available(w,h)
        c["relevant spare windows"] += bool(arc)
    if arc:
        x,y = arc
        assert cyclic(x+y[::-1],1) and all(w[i]=="X" for i in x)
        assert all(w[i]!="X" for i in y) and len(x)+1==len(y)
        assert sum(3+(w[i]=="S") for i in y)==h+3
    if h%2 and (arc or len(sides)>1):
        # Exercise the actual witness search with the original tie convention.
        # Consecutive S units form one tight cluster. S,L may do the same.
        old,at = "",0
        sites = []
        for ch in w:
            if old:
                at += 3 if (ch=="X")!=(old=="X") else 2 if old=="S" else 4
            sites.append(at)
            if ch=="S":
                at += 2
                sites.append(at)
            old = ch
        p = 0 if w[0]=="X" else 1
        us = units(sites,p)
        assert "".join(k for k,_ in us)==w
        word = "".join("H" if j in sites else "P" for j in range(at+1))
        original = blocks(us,maximum(w)[1])
        walk = raise_score(word,us,h,original)
        assert 2*len(recount(word,walk))>=h+1
        c["physical optima"] += 1
        c["changed blocks"] += len(original)==1 and len(sides)>1
        c["spare used"] += len(sides)==1
    goal = (h+int(len(sides)>1 or bool(arc)))//2
    e,m,_ = statistics(w)
    lower = 2*a*(4*b-l)-4*b*b+l*l+m+2*e-(a-b)
    assert lower<=a*(4*goal+1)
    c["circles"] += 1
    c["multi"] += len(sides)>1 and h%2
    c["new integer credit"] += (lower+3*a-1)//(4*a) > (lower+e+a-b+2*a-1)//(2*a)//2
    if not (h%2 and len(sides)==1 and not arc):
        return
    # Reverse the two rows when calling the old alignment routine so that
    # the first reading keeps the partner when two marked runs start together.
    u,v = rows(w)
    U = pattern(w,u)
    plain = set()
    charged = 0
    for d in range(a):
        z = v[d:]+v[:d]
        ps,k = alignment(w,z,u)
        val = sum(3+("S" in (w[i],w[j])) for j,i in ps)
        assert val<=2*h
        c["shifts"] += 1
        if val<2*h:
            continue
        charged += 1
        if k:
            continue
        left = [i for j,i in ps if w[i]!="X"]
        right = [j for j,i in ps if w[j]!="X"]
        assert left and set(left)==set(right)
        # Check the switching token, then compare with the actual shift.
        changes = [(i,y) for (_,i),(y,j) in zip(ps,ps[1:]+ps[:1])
                   if w[i]!="X" and w[j]=="X"]
        assert len(changes)==1 and changes[0][0]==changes[0][1]
        partner = changes[0][0]
        start = next(j for j,s in enumerate(u) if s[-1]==partner)
        end = next(j for j,s in enumerate(z) if s[-1]==partner)
        length = (end-start)%a
        assert length and all(not U[(start+i)%a] for i in range(1,length+1))
        assert end not in plain
        plain.add(end)
        c["plain slot charges"] += 1
    assert charged<=e+a-b


def geometric(clusters,c,rng,shorten):
    # Build the two arms separately, including the shortest odd joins.
    p,q = 3,29998
    plan = []
    for j,sizes in enumerate(clusters):
        sign = (-1)**j
        if j:
            p,q = q+sign*rng.choice([3,3,5]),p-sign*rng.choice([3,3,5])
        nx = sum((g+1)//2 for g in sizes)-shorten
        xs,ys = [p],[]
        for _ in range(nx-1):
            p += sign*rng.choice([4,4,6,10])
            xs.append(p)
        for g in sizes:
            if ys:
                q -= sign*rng.choice([4,4,6,10])
            ys.append(q)
            for _ in range(g-1):
                q -= 2*sign
                ys.append(q)
        plan.append((sign,xs,ys))
    # The right arm is read downward in index space. Translate it to make
    # the inside cap small, then rotate to exercise both seam orientations.
    bottom = min(p,q)
    top = max(p,q)
    delta = top-bottom-5
    n = 30002-delta
    offset = rng.randrange(n)
    def shift(i):
        return (i-(delta if i>15000 else 0)+offset)%n
    plan = [(s,list(map(shift,x)),list(map(shift,y))) for s,x,y in plan]
    h = {i for s,x,y in plan for i in x+y}
    assert n%2==0 and len(h)==sum(len(x)+len(y) for _,x,y in plan)
    w = "".join("H" if i in h else "P" for i in range(n))
    val = sum(4*(g//2)+3*(g%2) for t in clusters for g in t)
    goal = (val+1)//2-shorten
    v,moves = max((optimize(g,n+4,triples=True) for g in both(plan)),key=lambda t:t[0])
    assert v>=goal,(clusters,v,goal)
    walk,claimed = draw(w,moves)
    edges = {tuple(sorted(z)) for z in claimed}
    assert len(edges)==len(claimed)==v and edges<=recount(w,walk)
    c["drawings"] += 1
    c["shortened"] += shorten
    c["claims"] += v
    old = max(optimize(g,n+4)[0] for g in both(plan))
    c["helped by triples"] += old<goal


def physical(c):
    rng = Random(972132)
    for k in range(2000):
        if k%2:
            cluster = rng.choices(range(1,10),k=rng.randint(1,14))
            cluster += [1,3] if sum(cluster)%2==0 else [3]
            geometric([cluster],c,rng,1)
        else:
            clusters = [rng.choices(range(1,8),k=rng.randint(1,4))
                        for _ in range(rng.randint(2,6))]
            geometric(clusters,c,rng,0)
    # Previously troublesome short-join example, including both orientations.
    for _ in range(350):
        geometric([[1,1],[2,2,1,2,2],[1,1]],c,rng,0)
    for _ in range(320):
        m = 4*rng.randint(4,15)+3
        seq = list("X"*(m-1)+"Y"*m)
        rng.shuffle(seq)
        seq = ["X"]+seq
        sites = [0]
        for a,b in zip(seq,seq[1:]):
            sites.append(sites[-1]+(rng.choice([3,5]) if a!=b else
                         rng.choice([4,6]) if a=="X" else rng.choice([2,2,4,6])))
        w = "".join("H" if i in sites else "P" for i in range(sites[-1]+2))
        v = fold(w,sites,0)
        assert 8*len(recount(w,v))>=3*ceiling(w)
        c["balanced"] += 1


def arithmetic():
    tested = 0
    for m in range(19,601):
        # u,v are the two surplus counts. For v>0 use all residues and
        # both sides of the transition v*v=3*m.
        q = int((3*m)**0.5)
        for d in (-m,-q-1,-q,-q+1,-3,-2,-1,0,1,2,3,4,m):
            x,y = m+max(0,d),m+max(0,-d)
            for s in range(max(y-m+5,1),y//2+1):
                b,l = y-s,y-2*s
                p = x-b
                e = p*b//(x-1)+1
                rhs = 2*x*(4*b-l)-4*b*b+l*l+2*e-p
                assert rhs>x*(4*((3*m+3)//4)-3)
                g = (3*m+6)//4
                if m%4==3 or d<0 and d*d>=3*m or (
                       d>0 and d>=1+m%4 and 2*s<y):
                    assert rhs>x*(4*g-3)
                tested += 1
    print(tested,"count checks",flush=True)


def spare_fixture():
    w = "SXXSLLSXXXXXXXLLS"
    c = Counter()
    for t in (w,w[::-1]):
        for i in range(len(t)):
            test(t[i:]+t[:i],c)
    assert c["spare used"]==2*len(w)
    print("spare fixture",c,flush=True)


if __name__=="__main__":
    arithmetic()
    spare_fixture()
    c = Counter()
    for n in range(3,12):
        for w in map("".join,product("XSL",repeat=n)):
            test(w,c)
    print(c,flush=True)
    physical(c)
    print(c)
