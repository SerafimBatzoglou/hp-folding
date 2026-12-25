"""Check the numerical and geometric steps of the one-block improvement."""

from collections import Counter
from itertools import product
from random import Random

from audit_round_up import independent
from check_joined import recount
from hook_pairs import draw, fold, realize
from priced import maximum, units


def test_words(c):
    # In particular XXXXL has half-weight 3, though there is only one
    # selected Y. The cap by y is required for the weighted test.
    for n in range(2, 10):
        for w in product("XLS", repeat=n):
            x, y = w.count("X"), w.count("L") + 2*w.count("S")
            if min(x, y) == 0:
                continue
            text = "".join(w)
            h, _ = independent(text)
            assert h == maximum(text)[0]
            m = min(x, y)
            g = min(y, (6*m+13)//8)
            assert min(g, (h+1)//2) > 3*m/4
            if h % 2 == 0:
                continue
            pts = []
            for i, z in enumerate(w):
                if i == 0:
                    pts.append(0)
                elif (z == "X") != (w[i-1] == "X"):
                    pts.append(pts[-1]+3)
                else:
                    pts.append(pts[-1]+(2 if w[i-1] == "S" else 4))
                if z == "S":
                    pts.append(pts[-1]+2)
            p = int(w[0] != "X")
            assert "".join(z for z, _ in units(pts, p)) == text
            word = "".join("H" if i in pts else "P" for i in range(pts[-1]+1))
            contacts = recount(word, fold(word, pts, p))
            assert len(contacts) >= min(g, (h+1)//2), text
            c["odd weights"] += 1
            c["rounding needed"] += (h+1)//2 <= g
            if text == "XXXXL":
                assert len(contacts) == 1
                c["singleton regression"] += 1


def test_inside(c):
    rng = Random(711461)
    for case in range(3200):
        q = rng.randint(2, 16)
        letters = [rng.choice("LLSSSTT") for _ in range(q)]
        hook = rng.randrange(1, q)
        letters[hook] = rng.choice("LS")
        if letters.count("L") % 2 == 0:
            letters[0] = "S" if letters[0] == "L" else "L"
        gaps = [rng.choice([4, 4, 6, 8]) for _ in range(q)]
        if case % 2:
            gaps[hook] = 2
        sx, sy = [0], []
        extra = []
        for i in range(1, q):
            if gaps[i] == 2:
                sx.append(sx[-1] + 2)
            elif gaps[i-1] == 2 or (i+1 < q and gaps[i+1] == 2):
                extra.append(sx[-1] + 5)
                sx.append(extra[-1] + 5)
            else:
                sx.append(sx[-1] + gaps[i])
        for j, z in enumerate(letters):
            if j == 0:
                sy.append(sx[-1] + 5)
            elif j == hook:
                extra.append(sy[-1] + rng.choice([3,5,13]))
                sy.append(extra[-1] + rng.choice([3,5,9]))
            else:
                sy.append(sy[-1] + (2 if z == "T" else rng.choice([4, 6, 16])))
            if z != "L":
                sy.append(sy[-1] + 2)
        n = sy[-1] + 9
        # The X list is traversed backwards, so reverse its gaps.
        sx = [sx[-1]-i for i in sx]
        keep = set(sx + sy + [sx[0]-i if i < sx[0] else i for i in extra])
        # The inward partner arm goes forward. The seam may occur
        # anywhere, provided the entire ring is drawn.
        off = rng.randrange(n)
        def rotate(i):
            return (i + off) % n
        indices = {rotate(i) for i in keep}
        word = "".join("H" if i in indices else "P" for i in range(n))
        plan = [(-1, list(map(rotate, sx)), list(map(rotate, sy)))]
        value, moves = realize(word, plan, True)
        assert 2*value > 4*q - letters.count("L")
        walk, used = draw(word, moves, True)
        edges = recount(word, walk)
        claimed = {tuple(sorted(e)) for e in used}
        assert len(claimed) == value and claimed <= edges
        c["one-block plans"] += 1
        c["short opposite the hook"] += gaps[hook] == 2
        c["checked claims"] += value
        for move in moves:
            if isinstance(move[-2], tuple):
                side, _, rev = move[-2]
                c["reverse" if rev else "forward"] += 1
                c["Y hooks"] += side == 2


def arithmetic():
    from itertools import chain
    tests = 0
    for m in range(1, 211):
        r = m % 4
        g = (6*m + 13)//8
        assert 2*g - 1 < 3*((m+1)//2 + 1)
        assert 2 + 3*(m-1)//4 >= (6*m + 10)//8
        for x, y in chain(((m, m + d) for d in range(1, 31)),
                          ((m + d, m) for d in range(1, 31))):
            for s in range(y//2 + 1):
                b, l = y - s, y - 2*s
                if b >= m:
                    continue
                p = x - b
                e = (p*b)//x + 1
                delta = ((y-x)**2 + 4*(y-x)*p if x <= y else
                         (x-y)*(m+2*l))
                assert 3*m*x + delta == 2*x*(4*b-l) - 4*b*b + l*l
                h = (3*m*x + delta + 3*e + 2*x-1)//(2*x)
                f = (2*b*x-b*b+e+2*x-1)//(2*x)
                h = max(h, 3*f, 4*f-l)
                guaranteed = min(y, g, (h+1)//2)
                assert guaranteed*4 > 3*m
                if m >= 19 and (r in (0, 3) or delta+3*e > r*x or
                        (x > y and (r != 2 or x-y != 1)) or
                        (x < y and ((y-x)**2 >= r*m or (r == 1 and p*p-e < m)))):
                    assert guaranteed >= g, (m, x, y, s)
                tests += 1
    print("count tests", tests)


if __name__ == "__main__":
    arithmetic()
    counts = Counter()
    test_inside(counts)
    print(counts)
    test_words(counts)
    print(counts)
