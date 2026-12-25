"""Rebuild the three global edge tables by gluing local edges, then decode triangle masks."""
import sys
from check_matching import count, data, unpair
from check_patch import tables


def read_pair(record):
    x, y = count(record)
    if set(y) - {"1"}:
        raise ValueError("bad endpoint")
    return x, len(y)


def graph(record):
    g, record = count(record)
    result = []
    for _ in range(g):
        row, record = unpair(record)
        ab, row = unpair(row)
        bc, ac = unpair(row)
        result.append(tuple(map(read_pair, (ab, bc, ac))))
    if record:
        raise ValueError("trailing data")
    return result


def glue(triples, n, tab):
    p = len(triples)
    edges = {}
    blocks = []

    for t, triple in enumerate(triples):
        def address(d, i):
            if i < d:
                return t*d + i
            h, b = divmod(i-d, 2)
            return p*d + 2*(h*n + triple[h]) + b

        def edge(i):
            return address(27, i)

        for i in range(33):
            row = tuple(tuple(address(6, v) for v in tab[k][i]) for k in ("ab", "bc", "ac"))
            if edges.setdefault(edge(i), row) != row:
                raise ValueError("inconsistent owners")
        blocks.append([(edge(i), edge(tab["vab"][i]), edge(tab["vbc"][i])) for i in range(33)])
    return [edges[i] for i in range(27*p + 6*n)], blocks


def check(records):
    tab = tables()
    it = iter(records)
    samples = faces = bits = removals = queries = owners = 0
    for n, r in ((0, 0), (1, 0), (1, 5), (2, 2), (3, 3), (4, 2), (5, 1)):
        tag, a, b, tape = next(it).split()
        triples = [tuple((v + (j if j < r else 0)*h) % n for h in range(3))
                   for v in range(n) for j in range(r+1)]
        if (tag, int(a), int(b)) != ("M", n, r) or data(tape) != (n, triples):
            raise ValueError("bad matching")
        rows, blocks = glue(triples, n, tab)
        for flag in ("false", "true"):
            tag, val, tape = next(it).split()
            if (tag, val) != ("G", flag) or graph(tape) != rows:
                raise ValueError(("bad edge table", n, r, flag))
            samples += 3*len(rows)
            owners += 1
        for t, block in enumerate(blocks):
            tag, pos, *entries = next(it).split()
            if (tag, int(pos)) != ("V", t) or list(map(int, entries)) != [i for e in block for i in e]:
                raise ValueError("bad face")
            tag, pos, hit, *misses = next(it).split()
            if (tag, int(pos), hit) != ("D", t, "".join(str(int(j == t)) for j in range(len(blocks)))):
                raise ValueError("wrong complete block")
            if misses != ["0"*len(blocks)] * 33:
                raise ValueError("partial block accepted")
            faces += 33
            removals += len(misses)
        if n:
            for z in range(4):
                tag, val, chosen = next(it).split()
                expected = "".join(str(int((i+z) % 4 < z)) for i in range(len(triples)))
                if (tag, val, chosen) != ("S", str(z), expected):
                    raise ValueError("wrong mixed selection")
                queries += 1
        if n == 1 and r == 0:
            first = blocks[0]
    full = set(first)
    for case in (set(), full, full - {first[0]}, full | {(0, 0, 0)}, {(2, 1, 3), (3, 1, 2)}):
        tag, mask, selected = next(it).split()
        ids = {(a * 33 + b) * 33 + c for a, b, c in case}
        if len(mask) != 33**3 or set(mask) - {"0", "1"}:
            raise ValueError("mask length or alphabet")
        if (tag, {i for i, c in enumerate(mask) if c == "1"}, selected) != ("B", ids, str(int(full <= case))):
            raise ValueError("mask or decoder")
        bits += len(mask)
    if next(it, None) is not None:
        raise ValueError("unexpected records")
    return (f"{owners} graph tapes, {samples} edges, {faces} V faces, {removals} removals, "
            f"{queries} mixed selections, {bits} complete mask bits")


if __name__ == "__main__":
    records = list(sys.stdin)
    print(check(records))
    for code in ("G true", "V", "D", "S", "B"):
        changed = records.copy()
        i = next(i for i, row in enumerate(records) if row.startswith(code) and len(row) > 15)
        row = changed[i].strip()
        j = len(row)-1 if code != "B" else 29
        changed[i] = row[:j] + ("1" if row[j] == "0" else "0") + row[j+1:]
        try:
            check(changed)
        except (ValueError, IndexError):
            continue
        raise ValueError(("undetected corruption", code))
    print("5 deliberate corruptions detected")
