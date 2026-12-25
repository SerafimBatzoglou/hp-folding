"""Reconstruct clauses, sample actual fixed-family implications, and decode conflicting votes."""
import sys

D = 257**8


def clauses():
    for mask in range(8):
        w = [(mask >> j) & 1 for j in range(3)]
        start = 4 + 4 * mask
        yield [(start, 1)] * 3
        ok = sum((j + 1) * b for j, b in enumerate(w)) >= 3
        yield [(start, 1) if ok else (start + 3, 0)] * 3
        for j, x in enumerate([2, 0, 0]):
            yield [(start + j, 0), (x, 1 - w[j]), (start + j + 1, 1)]


def destination(group, src, p):
    # Each fiber in this fixture fits in the first level of the actual tower.
    r, c = divmod(p, D)
    x = group.index(src) + len(group) * r
    if len(group) == 1 or x >= D:
        return src
    shifts = [divmod((c // 257**(2 * j)) % 257**2, 257) for j in range(4)]
    y = 0
    for j in range(8):
        term = x // (257**j) + sum(b * a**j for b, a in shifts)
        y += (term % 257) * 257**j
    return group[y % len(group)]


def check(records):
    stream = iter(records)

    def expect(*items):
        actual = next(stream).split()
        if list(map(str, items)) != actual:
            raise ValueError((items, actual))


    def check_row(i, row):
        expect(i, *(k for pair in row for k in pair))

    groups = [[] for _ in range(36)]
    owners = []
    for i, row in enumerate(clauses()):
        check_row(i, row)
        check_row(i, [(3 * i + j, sign) for j, (_, sign) in enumerate(row)])
        for x, _ in row:
            groups[x].append(len(owners))
            owners.append(x)

    arcs = []
    for src, x in enumerate(owners):
        for p in (0, 257, 1303595175207124, D - 1, D, D + 257, D * D - 1):
            dst = destination(groups[x], src, p)
            arcs.append((src, dst))
            for b in range(2):
                row = [(src, b), (dst, 1 - b), (dst, 1 - b)]
                check_row(40 + 2 * (D * D * src + p) + b, row)

    changed = sum(s != t for s, t in arcs)
    disagreements = ties = conflicts = empty = 0
    seen = set()
    for t in range(128):
        y = [t if t < 2 else int((i * i * t + 3 * i + 17 * t + 11) % 257 < 128)
             for i in range(120)]
        seen.add(tuple(y))
        disagreements += sum(y[i] != y[j] for i, j in arcs)
        v = ""
        for group in groups:
            votes = sum(y[j] for j in group)
            empty += not group
            ties += bool(group) and votes * 2 == len(group)
            conflicts += 0 < votes < len(group)
            v += str(int(2 * votes >= len(group)))
        expect("V", t, v, v[:4])

    if len(seen) != 128:
        raise ValueError('repeated copy assignment')
    if next(stream, None) is not None:
        raise ValueError("extra records")
    if not all((changed, len(arcs) - changed, disagreements, conflicts, ties, empty)):
        raise ValueError("fixture lacks required edge or voting cases")
    return (f"40 predicate clauses, 40 copied clauses, {2*len(arcs)} consistency clauses, "
          f"{changed} moved arcs, {len(arcs)-changed} loops, {disagreements} disagreeing samples, "
          f"128 rounded and projected assignments, {conflicts} conflicting votes, "
          f"{ties} nonempty ties, {empty} empty votes")


def controls(records):
    # Corrupt one field at a time, without changing the record count.
    cases = [(0, 2), (79, 1), (80, 0), (81, 4), (1758, 3), (1760, 2), (1887, 3)]
    for i, j in cases:
        changed = records.copy()
        fields = changed[i].split()
        if i >= 1760:
            col = 1 if i == 1760 else 0
            a = fields[j]
            fields[j] = a[:col] + str(1 - int(a[col])) + a[col + 1:]
        else:
            fields[j] = str(int(fields[j]) ^ 1)
        changed[i] = " ".join(fields)
        try:
            check(changed)
        except ValueError:
            continue
        raise ValueError(("missed corruption", i, j))
    print(f"{len(cases)} deliberate corruptions detected")


if __name__ == "__main__":
    lines = list(sys.stdin)
    print(check(lines))
    controls(lines)
