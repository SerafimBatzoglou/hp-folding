"""Reconstruct packet coordinates, search and restriction without Lean's index formulas."""
from collections import Counter
from itertools import product
import sys


def require(q, msg):
    if not q:
        raise ValueError(msg)


def tag(mode, edge, i):
    return (0, edge % 2, i % 2)[mode]


def positions(g, m, mode):
    # One tag bit, four preamble gates and six comparison gates per packet.
    # Data windows have two hits. All three active strand types have the same color.
    step = 2 + 10000 * (g + 10*m + 10)
    width = 10*6 + 5*(2 + 2*4 + 4*2)
    origin = 2
    ab, bc, ret = [], [], []
    for kind in (ab, bc):
        for _ in range(g):
            for _ in range(m):
                kind.append(origin)
                origin += width
            origin += step
    for edge in range(g):
        gates = []
        for i in range(m):
            v = tag(mode, edge, i)
            gates += [0, 0, 2, 0] + [None if k in (v, 2, 3, 4+v) else 2 for k in range(6)]
        # Trace forward to each stop, reverse, record the sites on that pass, and retrace.
        begin = 0
        for stop, token in enumerate(gates + [None]):
            if token is not None:
                continue
            inside = [6+5*x for x in gates[begin:stop]]
            origin += sum(inside)+11
            if stop % 10 == 0 and stop < len(gates):
                ret.append(origin)
            for j in range(stop-1, begin-1, -1):
                origin += inside[j-begin]
                if j % 10 == 0:
                    ret.append(origin)
            origin += 11 + sum(inside)
            if stop < len(gates):
                origin += 16
            begin = stop+1
        origin += step
    require(len(ret) == g*m, "missing packet")
    return ab, bc, ret


def check(records):
    lines = iter(records)
    stats = Counter()
    tests = [(1, 1, 0, 0, 0, 0, True), (1, 1, 0, 0, 0, 0, False)]
    for mode, u, v, p in product(range(3), range(2), range(2), range(2)):
        tests.extend([(2, 1, mode, u, v, p, False), (1, 2, mode, u, v, p, False)])
    for g, m, mode, u, v, p, straight in tests:
        require(next(lines).split() == ["G", *map(str, (g, m, mode, u, v, p)), str(straight).lower()],
                "graph header")
        ab, bc, ret = positions(g, m, mode)
        a, b, c = ab[u], bc[v], ret[p]
        require(b > a+2 and c > b+1 and (b-a)%2 == 0 and (c-b)%2 == 1, "route parity")
        # The two detours from A to B and from B to C close to the target sites.
        turns = [(a, (-1, 0, 0)), (a+(b-a)//2-1, (-1, (b-a)//2-1, 0)),
                 (a+(b-a)//2+1, (1, (b-a)//2-1, 0)), (b, (1, 0, 0)),
                 (b+(c-b)//2, (1, 0, (c-b)//2)), (b+(c-b)//2+1, (0, 0, (c-b)//2)),
                 (c, (0, 0, 0))]

        def site(i):
            if straight:
                return i, 0, 0
            if i < a:
                return -1, 0, i-a
            if i > c:
                return 0, c-i, 0
            for (l, start), (r, end) in zip(turns, turns[1:]):
                if l <= i <= r:
                    return tuple(x + (i-l)*(y-x)//(r-l) for x, y in zip(start, end))
            raise ValueError("missing point")

        def neighbors(index):
            return [j for j, other in enumerate(ret)
                    if sum(abs(x-y) for x, y in zip(site(index), site(other))) == 1]

        def bit(j):
            return tag(mode, *divmod(j, m))

        slices = [set() for _ in range(m)]
        for j in range(g*m):
            op, row, left, right, back, tests_, found = next(lines).split()
            require(op == "P" and tuple(map(int, (row, left, right, back))) ==
                    (j, ab[j], bc[j], ret[j]), "incorrect absolute positions")
            stats["addresses"] += 3
            success = []
            for x, y in product(range(g*m), repeat=2):
                binds = neighbors(ab[x]) == neighbors(bc[y]) == [j]
                accepted = binds and bit(x) == bit(y) == bit(j)
                stats["labels"] += binds and not accepted
                success.append(accepted)
            stats["tests"] += len(success)
            require(tests_ == "".join(str(int(t)) for t in success), "packet predicate")
            require(found == (str(success.index(True)) if any(success) else "-"), "packet order")
            if not any(success):
                continue
            x, y = divmod(success.index(True), g*m)
            if j % m != x % m or j % m != y % m:
                stats["mixed"] += 1
            elif j // m != x // m or j // m != y // m:
                stats["triangle"] += 1
            else:
                slices[j % m].add((j//m, x//m, y//m))

        def mask(s):
            return "".join(str(int(t in s)) for t in product(range(g), repeat=3))

        for i, s in enumerate(slices):
            require(next(lines).split() == ["S", str(i), mask(s)], "slice membership")
        best = max(enumerate(slices), key=lambda t: (len(t[1]), t[0]))[1]
        require(next(lines).split() == ["R", mask(best)], "recovery mask")
        stats["nonempty"] += bool(best)
    for n in range(65536):
        first = (n & -n).bit_length()-1 if n else 16
        require(next(lines).split() == ["F", str(n), str(first)], "first match")
    for n in range(4096):
        l = [(n >> (3*i)) & 7 for i in range(4)]
        _, i, v = max((s.bit_count(), j, s) for j, s in enumerate(l))
        stats["ties"] += any(z != v and z.bit_count() == v.bit_count() for z in l[:i])
        require(next(lines).split() == ["L", str(n), bin(v)[2:].zfill(3)[::-1]], "tie order")
    require(next(lines, None) is None, "extra output")
    return f"{len(tests)} genuine folds, {dict(stats)}, 65536 search cases and 4096 slice lists"


if __name__ == "__main__":
    rows = list(sys.stdin)
    print(check(rows))
    for start, column, value in (("P 0 ", 2, "3"), ("P 0 ", 5, "1"), ("S 0 ", 2, "1"),
                                 ("R ", 1, "1"), ("F 3 ", 2, "1"), ("L 17 ", 2, "100")):
        changed = rows.copy()
        i = next(i for i, s in enumerate(rows) if s.startswith(start))
        record = rows[i].split()
        record[column] = value
        changed[i] = " ".join(record)
        try:
            check(changed)
        except ValueError:
            continue
        raise ValueError(("undetected corruption", start, column))
    print("6 deliberate corruptions detected")
