"""Reproduce the four gap deductions of Corollary 7 with exact fractions.

The reductions, geometric estimates, SAT gap and spectral theorem are inputs.
The final small enumerations exercise local claims on finite examples only.
Run with Python 3.10+ and the standard library.
"""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import defaultdict, Counter, deque
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O for all checks.")


def compare(name, upper, gap):
    assert upper < gap, name
    # Round up to the next 0.001 percent for display only.
    a = 100_000 * upper / gap
    k = -(-a.numerator // a.denominator)
    print(f"{name} consumes at most {k//1000}.{k%1000:03d}% of the no-case bound.")


def source():
    assert 2*5**2 < Q(64,9)**2
    assert 2**20 == 1024**2 and 1-Q(7,8)-Q(1,200) == Q(3,25)
    inflation = Q(1025, 1024)**2
    assert 1 + 12*inflation < Q(131, 10)
    assert 1 + 3*(4-Q(4, 1024)) > 12
    assert 3*inflation*Q(4, 1024) < 1
    assert Q(3, 25)*Q(2, 9)/Q(131, 10) > Q(1, 500)
    # All partial choices of a cycle with four arc slots, with or without
    # one occurrence. Choices 1/0 use the current/successor second-part site.
    for n in (4, 5):
        for choices in product((None, 0, 1), repeat=n):
            ys = [(i + 1 - bit) % n for i, bit in enumerate(choices) if bit is not None]
            if len(set(ys)) != len(ys):
                continue
            pins = choices[:4]
            missing = choices.count(None)
            value = int(pins.count(1) >= pins.count(0))
            assert sum(x != value for x in pins) <= 2 * missing
            if not missing:
                assert all(bit == value for bit in choices)
    # If a clause chooses position j, its two unused tokens can be assigned
    # in order. Conversely the special pair needs a satisfying token.
    for sat in product((0, 1), repeat=3):
        options = [
            p
            for p in permutations(range(3))
            if sat[p[0]] and p[1] in (0, 1) and p[2] in (1, 2)
        ]
        assert {p[0] for p in options} == {i for i in range(3) if sat[i]}
    assert (8 - 4 * Q(23, 100)) ** 2 > 2 * 5**2
    assert Q(3, 25) / (1 + 2 / Q(23, 100)) > Q(1, 81)
    v = 3 * Q(1025, 1024) ** 2
    m, q = 8 * v + 17, 4 * v + 6
    assert 40 * m - 15 * q == 260 * v + 590 < 1372
    assert 27 * m + 6 * q < 1219 and 1 / (81 * Q(3, 2) * 1219) > Q(6, 10**6)


def square():
    smin = 2**45
    # Normalize by the number s of replicated three-literal clauses.
    lo, hi = 3*33*1370, 3*(39+33*1372)
    A = 171
    cap = 2*(10*(5*hi+1)+4*A+2*hi)
    assert cap < 14_200_000
    delta = Q(2, 10**12)*14_200_000
    assert 672*delta < 1
    missing = 1 + (2*A+2*delta)/lo
    assert 5 > 2*(1+Q(2*A, lo))+3*delta/lo
    assert 5-missing > 2*(missing+Q(A+2, lo))
    assert 1+missing+(2*A+10*delta)/lo < Q(5, 2)
    # In units of g, moves at 0 and 19, next block begins at 33.
    nonnumbers = [33*j+i for j in range(3) for i in (0, 19, 21, 23, 29, 31)]
    assert min(z-x for x,z in zip(nonnumbers,nonnumbers[2:])) >= 4
    assert min(y-x for x,y in zip(nonnumbers,nonnumbers[1:])) >= 2
    assert 33*(3-1)-36 >= 3 and 33 > 1
    # Square radii after subtracting rho. Use t < 10^-6 and
    # lambda <= 10^-14 to cover all labels simultaneously.
    t, lam = Q(1, 10**6), Q(1, 10**14)
    rho = lam/10**5
    a, b, c, cover = (Q(i, 1000) for i in (12999, 10999, 11999, 8499))
    assert 13-t/2-lam-rho > a and 11-rho > b and 12-20*t-rho > c
    assert Q(17, 2)-rho > cover
    assert 4*(2*a*a+2*b*b+c*c) > 2800 and 4*30*cover**2 > 8400
    assert 101*4001 <= 145*2800 and 101*689 <= 25*2800
    compare("Square", 23*(Q(56,3)*delta + Q(10**6, smin))+Q(145,smin), Q(1,81))


def triangular():
    # Units of one hundredth for positions and delays. Include the
    # allowed error beyond [0,1] in the extreme obstacle positions.
    eps, c, tau = Q(1,10**8), Q(1,10**6), Q(1,10**5)
    assert eps+tau+4*c < Q(1,1000)
    assert 22+88+22 == 132 and 4*eps < Q(22,100) and tau < Q(22,100)
    for lo, hi, offset, gmin, gmax in [(-22,22,-25,0,50), (-22,22,25,50,100),
                                       (22,110,115,98,100)]:
        assert hi-lo <= 88
        assert Q(offset-hi-gmax,100)-eps >= Q(-986,1000)
        assert Q(offset-lo-gmin,100)+eps <= Q(-14,1000)
    assert -1+4*eps+Q(88,100)+4*c < Q(-11,100)
    # Enumerate polarities, assignments and all choices of a true phase.
    for k in (2, 3):
        for bits in product((0,100), repeat=k):
            for offsets in product((-25,25), repeat=k):
                for choice in range(k):
                    if (bits[choice] == 100) != (offsets[choice] == -25):
                        continue
                    for j in range(k):
                        x = offsets[j] + 132*(j-choice)
                        margin = 25 if j==choice else 7
                        assert x <= bits[j]-100-margin or x >= bits[j]+margin
                        if j+1 < k:
                            x = 115 + 132*(j-choice)
                            assert x <= -15 or x >= 115
    # Count the alphabet, entropy estimates, tag length, and ceiling.
    B = Q(27, 4)
    alpha = B * (Q(8, 7) ** 3) / 96
    assert (Q(2, 3) * alpha) / (1 - alpha) < Q(1, 8)
    assert (B**2 * Q(8, 7) ** 3 / 96) ** 3 < Q(1, 2)
    assert Q(1, 3) + (Q(5, 2) + Q(3, 2)) / 3 == Q(5, 3)
    # Every off-diagonal increasing matching on a gap of at most 9 indices.
    # Opposite-direction runs must occupy disjoint intervals.
    for n in range(1, 10):
        for k in range(1, n + 1):
            for left, right in product(combinations(range(n), k), repeat=2):
                if any(a == b for a, b in zip(left, right)):
                    continue
                i = length = 0
                while i < k:
                    split = right[i]
                    a, b = (left, right) if left[i] < split else (right, left)
                    j = i + 1
                    while j < k and a[j] < b[i]:
                        j += 1
                    assert a[j - 1] < b[i] and b[j - 1] >= b[i]
                    length += b[j - 1] - a[i] + 1
                    i = j
                assert length <= 2 * n
    # An external edge of either page spanning r at distance >= 2
    # interleaves a surviving intervening turn, unless a local turn failed.
    for a, b in combinations(range(1, 17), 2):
        if a % 2 != b % 2:
            continue
        for parity in (0, 1):
            assert any(t % 2 == parity for t in (a, a + 1) if t < b)
            assert any(t % 2 == parity for t in (b - 2, b - 1) if t >= a)
    # Use the real anchor order. The last pair of a disk can depend on
    # the next anchor even when its own anchor survives. Include turn 0.
    for n in range(1, 13):
        for bad in product((False, True), repeat=n+1):
            marked = sum(bad[i] or bad[i+1] for i in range(n))
            loose = sum(6*bad[i]+2*bad[i+1] for i in range(n))
            assert marked <= 2*sum(bad[:n])+bad[-1]
            assert loose <= 8*sum(bad[:n])+2*bad[-1]
        left = [100*j+1 for j in range(1,n+1)]
        right = left[1:]+[100*(n+2)+30]
        for i,j in combinations(range(n), 2):
            assert (j-i)%6 or left[j]-right[i] >= 500
    assert 2 * 240 + 1 < 5 * 100 and 229 + 6 + 1 < 240
    assert 8 + 2 * (2 + Q(1, 12) + Q(1, 100) + 2 * Q(2, 1000)) < 13
    local = 88 + 4 * 6 + 4 * 5 * 2
    wall = local + 2 * 6 * 96

    def cost(i):
        return 4 * i + 6

    assert Q(44, 1000) * cost(88) + 13 * cost(wall) + 66 * cost(local) < 120000
    delta = Q(120000, 10**11)
    assert 44 * delta < Q(1, 1000) and 42 * delta < Q(1, 1000)
    assert 5 <= 14*Q(1,2)
    assert 3*(1+Q(1,12)+Q(1,4)) == 4
    assert 4 + 4 + 3*Q(1,12) == Q(33,4)
    assert 22*8*(Q(1,8000)+Q(1,2**45)) <= Q(44,1000)
    compare("Triangular", 24*3*14*delta, Q(1,500))


r = 64
P, w = 2**(8192+96), 736
root_g = 10**1500
flags = Q(2,10**10)
packing_gap = Q(6,10**6)


def terminal_code():
    # Constant-size last table. N inputs, d ports, 2^w labels.
    # For any a <= 2^582 inputs the per-collision union factor is <= 2^-10.
    d, eps = 2**96, Q(1, 2**46)
    assert 54 * (2**192) ** 3 <= 2**582
    assert 4 * 2**84 + 2 * 2**84 * d <= 2**192
    assert 4 * 2**192 + 2 * 2**84 * 2 ** (3 * 4096) <= 2 ** (5 * 4096)
    assert 4 * 2**582 * d / eps <= 2 ** (w - 10)
    assert 10 * eps * d - 2**48 > 1
    assert 2 ** (8192 + 96) > 10**2400
    assert 324 * 36 * eps + Q(648 * 36, 2**4096) < flags
    assert r**8 == 2**48 and 2**96 * 2**8192 <= 2**(3*4096)


def cubic():
    assert 20*r**9 <= 2**r and (r+1)**9 <= 2*r**9
    assert w == 736 and w <= r**4
    assert 54*2**(15*r) <= 2**(20*r)
    assert 4*2**(2*r)+2*2**84*2**(3*r) <= 2**(5*r)
    assert P > 10**2400
    K = 6*w+4
    assert 12 < K < 10**6 and 2000*K <= 2**84
    assert 10**7*(Q(1,root_g)+Q(1,K*P))/2 < Q(2,10**22)
    nominal = 2*(6*w+1)
    idle = 3*(K*P+1)+2*nominal*P
    data = idle+2*4*w*P
    supply = 9*(K*P+1)+2*((3*(nominal-2*4*w)+2*4*w)*P+2*(4*w*P+1))
    assert 3*idle+2*data+supply == (336*w+128)*P+28 <= 56*K*P
    for a,b,c,x,y,z in product((0,1), repeat=6):
        def events(i,j,k):
            return [(i,2+j),(3-j,4+k),(i,2,3,4+k)]
        for i,(left,right) in enumerate(zip(events(a,b,c),events(x,y,z))):
            limit = 8 if i==2 else 12
            assert max(10+min(right)-max(left),5+min(left),6-max(right)) <= limit
    assert 2*300*8 + 32*30 + 1000 < 8192
    assert 20 + 4*8 + 4 + 32 < 96
    V = 3*(2*8192+1)*(2*96+1)**2
    compare("Simple cubic", flags + Q(4,P) + 9*V*(Q(8*56*K,10**22)+Q(36,P)), packing_gap)


def fcc():
    q = 216*w
    assert q % 36 == 0 and q == 158_976
    # Marker pairs of arbitrary phase and either reading orientation.
    pairs = {}
    for i in range(36):
        for sign in (-1,1):
            pair = ((i-1)%36, i) if sign == 1 else (i,(i-1)%36)
            assert pair not in pairs
            pairs[pair] = (i,sign)
            assert (i+2)%36 != (i-2)%36
    # For every phase try a two-spacing window away from the pin, at the
    # first label, and at the wrap. Other windows are periodic copies.
    def width(index):
        i = index % q
        return 5000 + i%36 + 36*(i == 0)
    for i, sign in product(range(36), (-1,1)):
        windows = set()
        for base in (0,36,q-36):
            a = base+i
            first,second = width(a-1),width(a)
            assert 5000 <= first <= 5500 and 5000 <= second <= 5500
            assert first != second
            arms = (first,second) if sign == 1 else (second,first)
            assert pairs[tuple((u-5000)%36 for u in arms)] == (i,sign)
            assert (second == 5036) == (a == 0)
            start = a if sign == 1 else a-1
            windows.add((width(start),width(start+sign)))
        for u,v,d1,d2 in product(windows,windows,range(-1,2),range(-1,2)):
            assert 5500 < sum(u)+d2-d1 < 3*5000
            if sum(u)+d2-d1 == sum(v):
                assert u == v and d1 == d2
        assert len(windows) == 1 + (i in ((0,35) if sign==1 else (1,2)))
    M, C, e = 10144, 6*10**6, 87
    assert 2*5036 <= M and 2*10001 >= M
    assert 2*10**8*q*M <= 2**84
    assert 10*Q(3,2)*(2*M+1) <= 50*M and 20*(2*M+1) <= 100*M
    assert Q(3*q,2)*(2*M+1) <= 5*q*M
    side = 2*(5*7+2) + 2*7*11*5
    assert side <= 1000
    assert 13*15*(2*M+1)*max(2*1000,4*56) <= 10**8*M
    assert 10**8*(Q(1,root_g)+Q(1,q*P))/4 < Q(6,10**e)
    assert 2*(4+M*(M+6)+2*(M+2)+2)+2 < 4*M*M
    F = 10**8*q*M
    A = 10**6*M
    T = 10**4*M*A
    assert 2*(M-2)**2-M*M > M*M//2
    assert (M*M//2)*10000 > 2*(8*M+1)**2
    assert T//(1000*M) >= 4*A and T >= 100*A
    assert A//200 == 5000*M and 2*10**5*M+2*10**4*M < A
    assert 4*F+10**5*M+A+10**5*(101*T)+2 < 2*C*T
    assert 4*F+1000*M < 2*C*T
    assert 2*(2*C*T+10*q*M)+1 <= 5*C*T
    assert 2*(2*F+5*q*M)+1 <= 5*F
    assert Q(100,q*P) < Q(2,10**e)
    assert 2*M+10*M+2*(M+2)+2*M+10 < 30*M < 100*M
    assert 2*M+1+2*M+10 < 10*M
    # Independent local checks of margins and the two-parity interval
    # count. Gaps between blocked *integer* t values can be odd or even.
    assert 4*F + 2*(100*M+2) < 2*C*T
    assert 5*F < C*T and 1000*M+2*(M+2) < A//200
    assert 36*(2*M+1)+2*(M+2) < 10**4*M
    for n in range(1,12):
        for bits in product((0,1), repeat=n):
            blocked = [i for i,b in enumerate((1,)+bits+(1,)) if b]
            seen = set()
            for a,b in zip(blocked,blocked[1:]):
                # One right endpoint per nonempty interval, even if
                # only alternate axial positions can support a middle.
                line = list(range(a+1,b))
                if line:
                    assert b not in seen
                    seen.add(b)
                    assert all(next(j for j in blocked if j>i) == b for i in line)
                    assert abs(len([i for i in line if i%2])*2-len(line)) <= 1
    E = 48*(200*M+1)**2*10*M**2
    D = 200*(5*C*T)**3*Q(50,10**e)
    L = 200*(5*F)**3*E*Q(50,10**e)
    compare("FCC", 4*(flags+D+L), packing_gap)


def quotient(a, b, c):
    def norm(pt):
        x, y = pt
        return (x - (y // c) * b) % a, y % c

    def tr(p, r):
        return norm((p[0] + r[0], p[1] + r[1]))

    v = list(product(range(a), range(c)))
    steps = [(1, 0), (0, 1), (1, -1)]
    es = {tuple(sorted((p, tr(p, d)))) for p in v for d in steps}

    def adj(x, y):
        return tuple(sorted((x, y))) in es

    shells = [(0, 0), (1, 0), (2, 0), (1, 1), (0, 2), (0, 1)]
    holes = {p: tuple(tr(p, x) for x in shells) for p in v}

    def good(p):
        h = holes[p]
        return len(set(h)) == 6 and sum(adj(x, y) for x, y in combinations(h, 2)) == 9

    def sep(p, d):
        return not set(holes[p]) & set(holes[d]) and not any(
            adj(x, y) for x in holes[p] for y in holes[d]
        )

    return v, es, holes, good, sep


def inspect(a, b, c, centers):
    v, es, holes, good, sep = quotient(a, b, c)
    assert all(good(p) for p in centers) and all(
        sep(x, y) for x, y in combinations(centers, 2)
    )
    ring = set()
    rims = []
    for p in centers:
        h = holes[p]
        rim = {tuple(sorted((h[i - 1], h[i]))) for i in range(6)}
        rims.append(rim)
        ring |= rim
        for e in combinations(h[1::2], 2):
            es.remove(tuple(sorted(e)))
    n = len(v)
    assert len(es) == 3 * n - 9

    def adj(x, y):
        return tuple(sorted((x, y))) in es

    faces = {
        tuple(sorted((x, y, z))) for x, y in es for z in v if adj(x, z) and adj(y, z)
    }
    inc = {e: [] for e in es}
    for f in faces:
        for e in combinations(f, 2):
            inc[e].append(f)
    if not all(len(t) == (1 if e in ring else 2) for e, t in inc.items()):
        return
    links = defaultdict(list)
    for e, t in inc.items():
        if e in ring:
            continue
        f, h = t
        links[f].append(h)
        links[h].append(f)
    seed = inc[min(ring)][0]
    sign = {seed: 1}
    todo = [seed]
    while todo:
        f = todo.pop()
        for k in links[f]:
            if k not in sign:
                sign[k] = -sign[f]
                todo.append(k)
            if sign[k] != -sign[f]:
                return
    if len(sign) != len(faces) or any(sign[inc[e][0]] != 1 for e in ring):
        return
    assert all(len({(x + 2 * y) % 3 for x, y in f}) == 3 for f in faces)
    assert Counter(sign.values()) == {1: 33, -1: 27}
    assert Counter(map(len, inc.values())) == {1: 18, 2: 81}
    assert Counter((x + 2 * y) % 3 for x, y in v) == {0: 12, 1: 12, 2: 12}
    for rim in rims:
        assert len(rim) == 6
        colors = Counter(tuple(sorted((x + 2 * y) % 3 for x, y in e)) for e in rim)
        assert sorted(colors.values()) == [2, 2, 2]
    return links, rims, sign, inc


def mincut(arcs, s, t):
    cap = defaultdict(int)
    nbr = defaultdict(set)
    for i, j, c in arcs:
        cap[i, j] += c
        nbr[i].add(j)
        nbr[j].add(i)
    orig = dict(cap)
    value = 0
    while True:
        pred = {s: None}
        q = deque([s])
        while q and t not in pred:
            i = q.popleft()
            for j in nbr[i]:
                if cap[i, j] > 0 and j not in pred:
                    pred[j] = i
                    q.append(j)
        if t not in pred:
            break
        cur = t
        delta = 10**9
        while cur != s:
            i = pred[cur]
            delta = min(delta, cap[i, cur])
            cur = i
        cur = t
        while cur != s:
            i = pred[cur]
            cap[i, cur] -= delta
            cap[cur, i] += delta
            cur = i
        value += delta
    X = set(pred)
    assert value == sum(c for (a, b), c in orig.items() if a in X and b not in X)
    for i in nbr:
        net = 0
        for j in nbr[i]:
            sent = orig.get((i, j), 0) - cap[i, j]
            assert sent == cap[j, i] - orig.get((j, i), 0)
            assert -orig.get((j, i), 0) <= sent <= orig.get((i, j), 0)
            net += sent
        assert net == (value if i == s else -value if i == t else 0)
    return value, X


def test(H, K):
    links, rims, sign, inc = H
    v = [i for i, j in sign.items() if j == 1]
    A = []
    for f in v:
        for u in links[f]:
            A.extend([(f, u, 10000), (u, f, K)])
    for rim in rims:
        for e in rim:
            A.append(("s", inc[e][0], 1))
    values = []
    for rim in rims:
        for three in combinations(sorted(rim), 3):
            b, X = mincut(A + [(inc[e][0], "t", 10000) for e in three], "s", "t")
            # Translate the residual cut into a packing and recompute
            # both deficits on the actual graph, not on the flow network.
            packed = {f for f, kind in sign.items() if (f in X) == (kind == 1)}
            counts = {edge: sum(f in packed for f in incident)
                      for edge, incident in inc.items()}
            assert max(counts.values()) <= 1 and not any(counts[e] for e in three)
            p = sum(counts[e] for ring in rims for e in ring)
            e = sum(counts[t] == 0 for t, faces in inc.items() if len(faces) == 2)
            assert b == 18-p+K*e
            values.append((b,p,e))
    return values


def torus():
    gadget = inspect(6, 0, 6, ((0, 0), (2, 2), (4, 4)))
    trials = test(gadget, 3)
    assert [b for b, _, _ in trials] == [18] * 60
    controls = test(gadget, 2)
    assert min(b for b, _, _ in controls) == 15
    assert (15, 15, 6) in controls
    print("Torus verified. All 60 capacity-three flows pass. Capacity two fails.")
    verify_table(gadget)


def verify_table(gadget):
    # Verify the printed weights without using the flow algorithm. Read
    # the source when present. In the archive read the same rows from Lean.
    links, rims, sign, inc = gadget

    def name(i, j):
        return str(i % 6) + str(j % 6)

    def face(i, j, step):
        return tuple(sorted(((i, j), ((i+step) % 6, j), (i, (j+step) % 6))))

    def faces(step):
        return {name(i, j): face(i, j, step) for i, j in product(range(6), repeat=2)
                if sign.get(face(i, j, step)) == -step}

    U, V = faces(1), faces(-1)
    assert len(U) == 27 and len(V) == 33
    inverse = {v: k for k, v in V.items()}
    rimsets = [{inverse[inc[e][0]] for e in r} for r in rims]
    boundary = set.union(*rimsets)
    assert len(boundary) == 18
    root = Path(__file__).resolve().parent
    lean = (root/"GapBounds.lean").read_text()
    rows = re.findall(r"checkRow (\d+) (\d{18}) (\d{18}) (\d{18})", lean)
    rows = [tuple([a.zfill(6), b, c, d]) for a,b,c,d in rows]
    assert len(rows) == 4
    paper = root/"source/numerical.tex"
    if paper.exists():
        body = paper.read_text()
        assert re.findall(r"\\ttfamily (\d+)", body) == [x for row in rows for x in row]
        assert list(U) == re.findall(r"\d\d", body.split("begin{array}{*{9}{c}}")[1]
                                      .split("end{array}")[0])
    done = set()
    for (miss, *blocks), size in zip(rows, (6,6,6,2)):
        triple = tuple(re.findall("..", miss))
        assert set(triple) <= rimsets[0]
        orbit = {triple}
        for _ in range(6):
            for tr in list(orbit):
                orbit.add(tuple(sorted(name(j,i) for i,j in (map(int,k) for k in tr))))
                orbit.add(tuple(sorted(name(3-i-j,j) for i,j in (map(int,k) for k in tr))))
        assert len(orbit) == size and done.isdisjoint(orbit)
        done |= orbit
        balances = Counter()
        for (k, u), pair in zip(U.items(), re.findall("..", "".join(blocks))):
            i, j = map(int,k)
            a, b = map(int,pair)
            targets = [name(i+1,j), name(i,j+1), name(i+1,j+1)]
            assert {V[t] for t in targets} == set(links[u])
            for t, amount in zip(targets, (a-6,b-6,12-a-b)):
                assert amount <= 3
                balances[t] += amount
        for k in V:
            assert k in triple or balances[k] == -int(k in boundary)
    assert done == set(combinations(sorted(rimsets[0]),3))
    print("All four printed certificates pass independent face and balance tests.")


def local_checks():
    # A pair of consecutive bounding blocks. Let an interval contain
    # one spacer plus as many as two extra spacers anywhere on this row.
    # Vary both skips without assuming that a numbered spacer is at
    # either endpoint of its interval. The first number is indexed 0.
    marks = [3*u for u in (0,1,2,3,11,13,15,21,23,25,33,34,35,36)]
    images = {m:set() for m in marks}
    patterns = 0
    for n in range(3):
        for lost in combinations(range(-1,111), n):
            ranks = [m - sum(i <= m for i in lost) for m in marks]
            for m,x in zip(marks,ranks):
                images[m].add(x-ranks[0])
            for block in (ranks[:4],ranks[-4:]):
                assert len(set(block)) == 4 and block[-1]-block[0] <= 9
            patterns += 1
    for x,y in zip(marks,marks[1:]):
        # Compare arbitrary DIFFERENT rows synchronized on the same mark.
        assert max(images[x]) < min(images[y])
    print(patterns, "square skip patterns checked across two adjacent blocks.")

    # Enumerate passage skeletons in a stack, including the first and
    # last join. Require no intermediate triple and no escape past a face.
    possible = {}
    for dimers in (0,1,2,4):
        paths = set()
        for depth in range(6):
            for tail in product((-1,1),repeat=dimers):
                steps = (1,)+tail
                positions = [sum(steps[:i+1]) for i in range(len(steps))]
                if all(1 <= x <= depth for x in positions[:-1]) and positions[-1] in (0,depth+1):
                    paths.add((depth,positions[-1],steps))
        possible[dimers] = paths
    assert possible[0] == {(0,1,(1,))}
    assert possible[2] == {(2,3,(1,1,1))}
    assert {k for k,x,t in possible[1] if x} == {1}
    assert possible[4] == {(2,3,(1,1,-1,1,1)), (4,5,(1,1,1,1,1))}
    for a,b in product(range(1,9),repeat=2):
        # Intersect the domains of *all* gate widths in the two windows.
        # The second traversal has its white pass to the left, not right.
        def window(length,sign):
            return {sign*i: ({1} if i in (0,length) else
                             {2} if i in (-length,2*length) else {0,2})
                    for i in range(-length,2*length+1)}
        left,right = window(a,1),window(b,-1)
        def compatible(u,v):
            return all(u[i] & v[i] for i in u.keys() & v.keys())
        assert not compatible(left,right)
        assert compatible(left,window(a,1))  # parity matters
    print("Cubic passage skeletons and neighboring width-one windows checked.")

    # Independently generate the four-coordinate step set. Test the
    # interior-site implication used in the flat patch argument, for all
    # axis choices and all subsets on the possible outside layer.
    steps = {tuple((k == i)-(k == j) for k in range(4))
             for i,j in permutations(range(4),2)}
    for i,j,k,l in permutations(range(4)):
        def step(u,v):
            return tuple((r == u)-(r == v) for r in range(4))
        y1 = step(k,j)
        directions = [step(r,i) for r in (j,k,l)]
        for subset in product((0,1), repeat=3):
            white = [d for d,present in zip(directions,subset) if present]
            if len(white) not in (1,3) or (len(white)==1 and white[0]!=step(j,i)):
                continue
            assert any(tuple(x+y for x,y in zip(y1,d)) in steps for d in white)
    # Enumerate adjacent marker states, independently of their orientation.
    # A normal top (+/-) reaches a bottom of flipped sign two types away.
    states = list(product(range(36),(-1,1)))
    def intervals(m):
        i,o = m
        return ((i-1)%36,i) if o==1 else (i,(i-1)%36)
    def consecutive(a,b):
        return intervals(a)[1]==intervals(b)[0]
    def target(m):
        i,o = m
        return ((i+2*o)%36,o)
    def designated(m):
        i,o = m
        return (i%6,o) in ((4,1),(0,-1))
    changes = [(a,b) for a,b in product(states,repeat=2)
               if consecutive(a,b) and a[1]!=b[1]]
    assert len(changes)==72
    for a,b in changes:
        assert a[0]==b[0]
        assert not consecutive(target(a),target(b))
        if not (designated(a) or designated(b)):
            continue
        # Undesignated lower top must cross. The opposite upper neighbor
        # cannot have the same type (two compulsory tops), and otherwise
        # has odd type and is forced to cross back.
        forced,other = (a,b) if designated(b) else (b,a)
        dest = target(forced)
        assert dest[0]%6==2 and not designated(forced)
        for candidate in states:
            u,v = (dest,candidate) if forced==a else (candidate,dest)
            if not consecutive(u,v):
                continue
            if candidate[0]==dest[0]:
                assert not (designated(u) or designated(v))
                assert not consecutive(target(u),target(v))
            else:
                assert candidate[0]%2 == 1
                assert candidate!=target(other)
    # Check the measured phase at every unit of both short and long
    # excursions, including all three visits at an opening packet cut.
    for excursions in (((0,1),(3,4),(4,5),(5,6)), ((0,4),(4,6)), ((1,2),(2,3)), ()):
        seq = []
        for u in range(6):
            if any(a < u < b for a,b in excursions):
                continue
            v = next((b for a,b in excursions if a == u),u+1)
            labels = list(range(6*u,6*v,2))
            seq.extend(labels)
            if (u,v) in excursions:
                seq.extend(reversed(labels))
                seq.extend(labels)
        for i,j in zip(seq,seq[1:]):
            assert abs(i-j) == 2 or (i==j and i%6 in (0,4))
        assert seq[0] == 0 and seq[-1] == 34
        assert seq.count(0) == (3 if (0,1) in excursions or (0,4) in excursions else 1)
    print("FCC flat-patch steps, 72 orientation changes, offsets and excursion cuts checked.")


def finite_checks():
    # All simple noninterleaving one-page graphs with residue constraints.
    # Shared endpoints and cycles are allowed. Test the conclusion directly.
    pages = 0
    for n in range(1, 11):
        for p in range(2, 6):
            edges = [(i, j) for i in range(n) for j in range(i+p, n, p)]

            def extend(start, chosen, touched):
                assert len(touched) <= 2*((n-1)//p)
                count = 1
                for k in range(start, len(edges)):
                    i, j = edges[k]
                    if not any(a < i < b < j or i < a < j < b for a, b in chosen):
                        count += extend(k+1, chosen+[(i, j)], touched | {i, j})
                return count

            pages += extend(0, [], set())
    print(pages, "noncrossing graphs checked, n <= 10, periods 2 through 5.")

    # Event columns of all pairs of successive bit groups, with/without header.
    for a, b, c, x, y, z, header in product(range(2), repeat=7):
        def slots(i, j, k):
            return [(i, 2+j), (3-j, 4+k), (i, 2, 3, 4+k)]

        for left, right in zip(slots(a, b, c), slots(x, y, z)):
            assert 6 + header*4 + min(right) - max(left) <= 15
            assert 4 + min(left) + 1 <= 16 and 6 - max(right) <= 16
    # All incidence graphs with two centers, eight leaves and center degree <= 4.
    masks = [a for a in range(256) if a.bit_count() <= 4]
    for a, b in product(masks, repeat=2):
        Z = 8 - (a | b).bit_count()
        X = (a & b).bit_count()
        assert 8 - a.bit_count() - b.bit_count() == Z-X
        marked = sum(mask.bit_count() < 4 or bool(mask & a & b) for mask in (a, b))
        assert marked <= 2*Z
    print(len(masks)**2, "two-center incidence graphs and all adjacent bit groups checked.")

    # Generate FCC steps independently in Cartesian coordinates. At an
    # isolated width-four row, the nearest rows have width two. Test the
    # neighbors of the putative midway site and the two possible missing
    # midway-site obstructions to a face with a prescribed exterior white.
    steps = [(x+y, x-y, z) for x, y, z in product((-1, 0, 1), repeat=3)
             if x*x+y*y+z*z == 2]
    assert len(steps) == 12
    for sign in (-1, 1):
        face = 2*sign
        assert (-face, 0, 0) in steps and (face, 0, 0) in steps
    for s, t, z in steps:
        if z == 0:
            assert (abs(s), abs(t)) in {(2, 0), (0, 2)}
        else:
            assert abs(s) == abs(t) == abs(z) == 1
    print("All FCC neighbor directions at an extended marker row checked.")


if __name__ == "__main__":
    source()
    torus()
    terminal_code()
    square()
    triangular()
    cubic()
    fcc()
    local_checks()
    finite_checks()
    print("Corollary 7 passed all exact arithmetic and finite checks.")
