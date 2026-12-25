"""S121. Test the selector by subsets, match order by explicit walks and S83 limits."""
from collections import Counter
from itertools import product
from random import Random

from audit_coupled_marks import inspect
from mixed_partners import allocate, fold, improve, maximum, select, tokens
from replay_swing import continuations
from solve import best
from sparse import ceiling

stats = Counter()
rng = Random(121)


def legal(h,p):
    if any(j-i<2 for i,j in zip(h,h[1:])):
        return False
    xs = [i for i in h if i%2==p]
    if not xs or any(j-i==4 for i,j in zip(xs,xs[2:])):
        return False
    y = [i for i in h if i%2!=p]
    clusters = []
    for i in y:
        if i-2 not in y:
            clusters.append([])
        clusters[-1].append(i)
    if any(len(c)<2 for c in clusters):
        return False
    starts = [y.index(c[0]) for c in clusters if len(c)==2]
    light = set()
    for a,b in zip(starts,starts[1:]+[len(y)+starts[0]] if starts else []):
        if b-a<6:
            light.update((y[a],y[a+1],y[b%len(y)],y[b%len(y)+1]))
    if any(abs(i-j)<5 for i in xs for j in light):
        return False
    j = h.index(xs[0])
    odd = False
    for i in h[j:]+h[:j]:
        if i%2==p or i in light:
            if odd:
                return False
        else:
            odd = not odd
    return not odd


def subset(word,p):
    h = [i for i,c in enumerate(word) if c=="H"]
    top = 0
    for bits in range(1<<len(h)):
        if bits.bit_count()<2*top+2:
            continue
        u = [i for j,i in enumerate(h) if bits>>j&1]
        x = sum(i%2==p for i in u)
        z = min(x,len(u)-x)
        if z>top and legal(u,p):
            top = z
    z,pieces = select(word,p)
    v = [i for _,s in pieces for i in s]
    assert z==top and (not z or legal(v,p)),(word,p,z,top,v)
    stats["subset optima"] += 1


def planted():
    for _ in range(60):
        h = [0]
        for k in range(rng.randint(7,12)):
            h.append(h[-1]+rng.choice([1,2,2,2,3,4,5]))
        w = "".join("H" if i in h else "P" for i in range(h[-1]+1))
        for p in (0,1):
            subset(w,p)


def verify(word,p,pieces,z):
    h = [i for _,s in pieces for i in s]
    assert all(word[i]=="H" for i in h) and legal(h,p)
    assert z==min(sum(i%2==k for i in h) for k in (0,1))
    data = tokens(pieces)
    price,pairs = maximum(data[0],data[0])
    assert z<3 or 2*price>=3*(z+1)
    charge,plan = allocate(data,pairs)
    seq = [i for a,b in plan for i in a]+[i for a,b in plan[::-1] for i in b[::-1]]
    assert len(seq)==len(set(seq)) and set(seq)<=set(h)
    assert sum(a>b for a,b in zip(seq,seq[1:]+seq[:1]))==1
    assert charge>=price
    assert all(i%2!=j%2 for a,b in plan for i in a for j in b)
    value,walk = fold(word,pieces)
    assert value==price and 2*inspect(word,walk)>=charge
    stats["folds"] += 1
    stats["cross-cluster pairs"] += sum(abs(a[0]-a[1])>2 for pair in plan
        for a in pair if len(a)==2 and a[0]%2!=p)
    stats["two-center groups"] += sum(len(a)==len(b)==2 for a,b in plan)
    stats["changes"] += sum(a[0][0]%2!=b[0][0]%2 for a,b in zip(plan,plan[1:]))


def draw_tests():
    for j in range(210):
        seq = []
        for _ in range(rng.randint(1,6)):
            seq.extend(("X",rng.randint(1,2)) for _ in range(rng.randint(1,12)))
            seq.extend(rng.choice([
                [("H",3),("H",3),("L",2),("L",2)],
                [("L",2),("H",3),("H",5)],
                [("H",4),("H",2),("H",4)],
                [("H",rng.choice([4,6,8,10]))],
                [("L",2)]*rng.randint(1,4),
                [("H",3),("H",4),("H",3)],
            ]))
        # The seam can split a Y run or an odd cluster pair.
        cut = rng.randrange(len(seq))
        pieces = []
        for role,size in seq[cut:]+seq[:cut]:
            if not pieces:
                start = rng.randrange(2)
            else:
                last,s = pieces[-1]
                delta = 4 if "L" in (last,role) else 2 if last==role=="H" else 3
                delta += (delta+(last=="X")+(role=="X"))%2
                start = s[-1]+delta+rng.choice([0,0,0,2,6])
            pieces.append((role,tuple(range(start,start+2*size,2))))
        h = {i for _,s in pieces for i in s}
        p = next(s[0]%2 for role,s in pieces if role=="X")
        w = "".join("H" if i in h else "P" for i in range(max(h)+1))
        z = min(w[p::2].count("H"),w[1-p::2].count("H"))
        verify(w,p,pieces,z)
        if j<32:
            a,b = select(w,p)
            assert a==z
            verify(w,p,b,a)
            w = "".join("H" if rng.randrange(15)==0 else c for c in w)
            a,b = select(w,p)
            assert a>=z
            verify(w,p,b,a)
    assert min(stats[k] for k in ("cross-cluster pairs","two-center groups","changes"))>0


def small_solver():
    for tail in ("","P","PP"):
        for rev in (False,True):
            sites = [0,2,6,10,14,16,20,22,26,30,33,35,37,41,43,45,49,51,55,57]
            word = "".join("H" if i in sites else "P" for i in range(58))+tail
            if rev:
                word = word[::-1]
            assert 8*inspect(word,best(word))>=3*ceiling(word)
            assert inspect(word,improve(word,[(i,0) for i in range(len(word))]))>=9
            stats["solver tests"] += 1


def skips():
    # Physical replay. Masks 6 and 7 are vertical. Start anywhere.
    row = {(0,0),(0,1),(2,0),(6,0),(6,1)}
    sizes = [len(row)]
    for d in [2,4,2,4,2,4,2]:
        out = set()
        for f,p in row:
            # Positive index jumps of 1,2,3 represent all parity/shortness
            # possibilities for each of the two gaps.
            y = tuple(2 if (p+i)%2 else 4 for i in range(6))
            for (i,j,g),v in continuations((d,),y,f).items():
                if v==4:
                    out.add((g,(p+j)%2))
        row = out
        sizes.append(len(row))
    assert sizes==[5,4,4,2,2,1,1,0],sizes
    print("saturated states by center",sizes)


def vertical():
    # Both odd advances vary independently. Draw and inspect every vertex.
    for a,b in product(range(33),repeat=2):
        x = [1j,2j]+[i+2j for i in range(1,a+1)]
        x += [i+3j for i in range(a,-2,-1)]+[-1+4j,-2+4j]
        y = [-i for i in range(b+2)]
        y += [-i+1j for i in range(b+1,0,-1)]+[-1+2j,-2+2j,-2+3j]
        assert len(x)==2*a+6 and len(y)==2*b+6
        assert len(x+y)==len(set(x+y))
        assert all(abs(u-v)==1 for arm in (x,y) for u,v in zip(arm,arm[1:]))
        assert all(z.imag>1 or z.real<0 and z.imag>=0 for z in x[1:]+y[1:])
        assert all(z.imag<=4 and (z.imag<3 or z.real>=-2) for z in x+y)
        assert sum(abs(u-v)==1 for u in x[-3::2] for v in y[-3::2])==3
        stats["vertical joins"] += 1


if __name__=="__main__":
    vertical()
    skips()
    for a in product("PH",repeat=10):
        for p in (0,1):
            subset("".join(a),p)
    planted()
    draw_tests()
    small_solver()
    print(dict(stats))
