"""Independently reconstruct tagged unions, projected masks, and the order of all answers."""
from itertools import product
import sys

from check_glued import graph
from check_matching import count, unpair


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dimensions(n, seed, r):
    sizes = [1 + (i + seed) % 3 for i in range(n)]
    target = (1 << (2*r)) + sum(sizes)
    # Compute from the last threshold backwards, retaining the extra copy at ties.
    numbers = []
    exact = 0
    for size in reversed(sizes):
        copies, tail = divmod(target, size)
        exact += tail == 0
        numbers.append(copies + 1)
        target *= r**100
    return sizes, numbers[::-1], exact


def pair(x, y):
    m = max(x, y)
    return m*m + (x if y > x else m+y)


def build(sizes, numbers):
    rows, blocks, owner = [], [], []
    for i, (size, copies) in enumerate(zip(sizes, numbers)):
        for copy in range(copies):
            label = pair(i, copy)
            blocks.append((i, len(rows), size))
            for e in range(size):
                a, b, c = (pair(label, x) for x in (2*e+1, 3*e, e))
                rows.append(((a, b), (b, c), (a, c)))
                owner.append((i, copy, e))
    return rows, blocks, owner


def mask_text(g, mask):
    v = bytearray(b"0" * (g**3))
    for a, b, c in mask:
        v[(a*g + b)*g + c] = ord("1")
    return v.decode()


def answers(s):
    length, s = count(s)
    out = []
    for _ in range(length):
        row, s = unpair(s)
        out.append(row)
    require(not s, "trailing data in answers")
    return out


def check(records):
    it = iter(records)
    edges = rows = bits = cross = mixed = large = exact = arith = 0
    fixtures = ((0, 0, 1), (1, 0, 1), (1, 2, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 2, 1))
    for n, seed, r in fixtures:
        op, m, k, t, tape = next(it).split()
        require(op == "G" and (int(m), int(k), int(t)) == (n, seed, r), "wrong graph id")
        sizes, numbers, _ = dimensions(n, seed, r)
        target, blocks, owner = build(sizes, numbers)
        require(graph(tape) == target, "wrong tagged endpoint")
        g = len(owner)
        edges += 3*g
        diag = {(e, e, e) for e in range(g) if e % 5 != 1}
        noise = {(e, (e+1) % g, (e+2) % g) for e in range(g)}
        noise.update((e, e, (e+1) % g) for e in range(g))
        for mask in (None, set(), diag, noise, noise | diag):
            op, raw, tape = next(it).split()
            require(op == "B", "wrong option id")
            got = answers(tape)
            if mask is None:
                require(raw == "0" and not got, "bad rejection")
                continue
            require(raw == "1"+mask_text(g, mask), "wrong global mask")
            bits += g**3
            # Route each chosen triple to its owner rather than looking up a lifted triple.
            local = {}
            for triple in mask:
                tags = [owner[e] for e in triple]
                if len({p[:2] for p in tags}) != 1:
                    cross += 1
                    continue
                coords = tuple(p[2] for p in tags)
                mixed += len(set(coords)) > 1
                local.setdefault(tags[0][:2], set()).add(coords)
            expected = ["1"*i + "0" + mask_text(size, local.get(owner[start][:2], set()))
                        for i, start, size in blocks]
            require(got == expected, "bad restriction or candidate order")
            rows += len(got)
    for n, seed, r in product(range(6), range(3), (0, 1, 2, 3, 7, 4096)):
        op, *data = next(it).split()
        sizes, numbers, ties = dimensions(n, seed, r)
        exact += ties
        arith += 1
        offset = 0
        expected = []
        for size, copies in zip(sizes, numbers):
            expected.extend([copies, offset])
            offset += size * copies
        large = max(large, offset.bit_length())
        require(op == "N" and list(map(int, data)) == [n, seed, r, offset, *expected],
                "wrong copy count, prefix offset or total")
    require(next(it, None) is None, "unexpected suffix")
    require(cross and mixed, "missing adversarial triangles")
    return (f"{len(fixtures)} graphs, {edges} edges, {bits} mask bits, {rows} candidate rows, "
            f"{cross} cross-copy triples discarded, {mixed} local nontriangles retained, "
            f"{arith} arithmetic cases, {exact} exact divisions, up to {large} bits")


if __name__ == "__main__":
    records = list(sys.stdin)
    print(check(records))
    for prefix, column in (("G 1 0 1 ", 4), ("B 0 ", 1), ("B 11", 1),
                           ("B 11", 2), ("N 2 1 2 ", 5), ("N 3 2 4096 ", 8)):
        changed = records.copy()
        i = next(i for i, s in enumerate(records) if s.startswith(prefix))
        parts = records[i].split()
        s = parts[column]
        parts[column] = s[:-1] + ("1" if s[-1] == "0" else "0")
        changed[i] = " ".join(parts)
        try:
            check(changed)
        except (ValueError, IndexError):
            continue
        raise ValueError(("undetected corruption", prefix, column))
    print("6 deliberate corruptions detected")
