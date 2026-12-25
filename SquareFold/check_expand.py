"""Check all cut positions by index pairs, and all types of expanded moves."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount, adjacent
from check_tiles import check
from expand import balance, compress, cuts, drawing, expand, inventory, orientations
from ledger import draw, mark, transitions
from strip import cap


def physical():
    cases = []
    for d in range(2, 21, 2):
        if d == 2:
            cases.extend([("HPH", False), ("HHH", False)])
        else:
            cases.append(("H" * (d+1), True))
            for x, y in product("HP", repeat=2):
                cases.append(("H" + x + "P"*(d-3) + y + "H", False))
    num = 0
    for (a, x), (b, y) in product(cases, repeat=2):
        if not (x or y):
            continue
        d, e = len(a)-1, len(b)-1
        i = mark(a+"P", 0, d, 1)
        j = mark(b+"P", 0, e, 1)
        extra = x*(d//2 - 2) + y*(e//2 - 2)
        for mask in range(4):
            for _, bonus, code in transitions(i, j, mask):
                op = draw(d, e, code)
                check(op, mask)
                path = [(0, 0)] + op.left + op.right[::-1] + [(1, 0)]
                # Treat both rungs as backbone edges of this local cycle.
                word = a + b[::-1]
                pairs = recount(word, path) - {(0, len(word)-1)}
                assert len(pairs) >= bonus + extra
                num += 1
    for k in range(1, 201):
        for s in (1, 3):
            t = 2*k + s
            pairs = recount("H"*(t+1), [(0, 0)] + cap(t))
            assert len(pairs) == k + (s == 3)
            assert (0, t) in pairs
    print(num, "expanded moves and 400 caps")


def direct(w):
    runs = [len(b) for b in w.split("P") if b]
    total = {1: 0, 2: 1, 3: 0, 4: -1, 5: -2}
    for i in range(6, max(runs, default=0)+1):
        total[i] = total[i-2] + 1
    return sum(total[b] for b in runs) - sum(
        a == "H" and b == "P" and c == "H" for a,b,c in zip(w,w[1:],w[2:])
    )


def audit(w, c, all_cuts=True):
    c["words"] += 1
    m = min(w[p::2].count("H") for p in (0, 1))
    s = balance(w)
    assert all(s[p::2].count("H") == m for p in (0, 1))
    assert all(a == b or a == "H" for a, b in zip(w, s))
    B = direct(s)
    assert B == inventory(s) >= direct(w) == inventory(w)
    seq, centers = compress(s)
    if not m:
        assert not seq and B == 0 and not recount(w, expand(w))
        return
    h = m - sum(centers.values())
    assert len(seq) == 2*h and h >= 1
    assert all(sum(j % 2 == p for j in seq) == h for p in (0, 1))
    keep = set(seq)
    base = "".join(x for j, x in enumerate(s) if x == "P" or j in keep)
    assert direct(base) + m - h == B
    r = [j for j, x in enumerate(base) if x == "H"]
    assert all((i-j) % 2 == 0 for i,j in zip(seq,r))
    assert all(r[i-2:i+2] == list(range(r[i]-2, r[i]+2)) for i in centers)
    entries = list(cuts(seq, centers))
    best, cut = max(entries)
    assert best >= -3
    v = expand(w)
    assert 4 * len(recount(w,v)) >= 3*m + B - 4 + best
    for gain, i in entries if all_cuts else [(best,cut)]:
        c["cuts"] += 1
        halves = {x: (j-i) % (2*h) < h for j, x in enumerate(r)}
        cross = lambda *sites: len({halves[j] for j in sites}) == 2
        # Reconstruct the gain by scanning all linear patterns.
        HH = sum(base[j:j+2] == "HH" and cross(j,j+1) for j in r)
        T = sum(base[j:j+3] == "HHH" and cross(j,j+1,j+2) for j in r)
        P = sum(base[j:j+3] == "HPH" and cross(j,j+2) for j in r)
        assert gain == 2*T + P - 3*HH
        z = sum(a in (i, i+h) for a in centers)
        assert T >= 2*z
        c["centered"] += z
        c["interior"] += len(centers) - z
        c["two centered cuts"] += z == 2
        c["negative gain"] += gain < 0
        total = 0
        for pairs in orientations(seq, i):
            walk = drawing(w, pairs)
            actual = recount(w, walk)
            total += len(actual)
            c["walks"] += 1
            for j,k in pairs:
                assert adjacent(walk[j], walk[k])
        assert 4 * total >= 6*m + 2*B - 8 + 2*gain, (w, s, seq, i, total, gain, B)


def main():
    physical()
    c = Counter()
    for n in range(15):
        for w in product("HP", repeat=n):
            audit("".join(w), c)
    print(c, flush=True)
    rng = Random(473822)
    for n in range(1, 11):
        for length in (6, 7, 8, 9, 10, 15):
            audit(("H"*length + "PP")*n, c)
    for t in range(1800):
        s = "P"*rng.randrange(4) + "".join(
            "H"*rng.randint(1, 21) + "P"*rng.randint(1, 6)
            for _ in range(rng.randint(1, 15))
        )
        audit(s if t%2 else s.rstrip("P"), c, t<100)
    print(c)
    assert all(c[key] for key in ("interior", "two centered cuts", "negative gain"))


if __name__ == "__main__":
    main()
