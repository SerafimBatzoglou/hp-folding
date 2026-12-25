"""Parse matching tapes, reconstruct each ordered triple, and check arbitrary decoded selections."""
import sys


def unpair(s):
    i, head = 0, []
    while i < len(s) and s[i] == "1":
        head.append(s[i+1])
        i += 2
    if i == len(s) or s[i] != "0":
        raise ValueError("missing separator")
    return "".join(head), s[i+1:]


def count(s):
    bits, rest = unpair(s)
    if set(bits) - {"1"}:
        raise ValueError("non-unary count")
    return len(bits), rest


def data(s):
    side, s = count(s)
    n, s = count(s)
    triples = []
    for _ in range(n):
        row, s = unpair(s)
        x, row = count(row)
        y, row = count(row)
        if set(row) - {"1"}:
            raise ValueError("non-unary third coordinate")
        triples.append((x, y, len(row)))
    if s:
        raise ValueError("unexpected suffix")
    return side, triples


def formula(rows, seed):
    return [((i*i + 3*d + seed*(d*d+1)) % 6, int((i+2*d+seed) % 5 < 2))
            for i in range(rows) for d in range(3)]


def tokens(literals):
    # Find the next occurrence by a circular scan, without sorting or computing ranks.
    n = len(literals)
    for i, (owner, _) in enumerate(literals):
        j = (i + 1) % n
        while literals[j][0] != owner:
            j = (j + 1) % n
        yield i, j, 2*i+1
        yield i, i, 2*i
    for i, (_, sign) in enumerate(literals):
        r = n + 3*(i//3)
        yield r, r, 2*i+sign
    for i in range(n):
        for b in range(2):
            for j in (1, 2):
                r = n + 3*(i//3) + j
                yield r, r, 2*i+b


def selection(literals, t):
    n = len(literals)
    if t == 0:
        return set()
    if t == 1:
        return set(range(7*n))
    if t < 6:
        bit = t % 2
        chosen = set(range(bit, 2*n, 2))
        if t >= 4:
            for a in range(0, n, 3):
                group = [a, a+1, a+2]
                hit = next(i for i in group if literals[i][1] == bit)
                group.remove(hit)
                chosen.add(2*n + hit)
                for j, i in enumerate(group):
                    chosen.add(3*n + 4*i + 2*bit + j)
        return chosen
    return {i for i in range(7*n) if ((i + 5*t)*i + 3*t + 17) % 127 < 57}


def check(lines):
    it = iter(lines)
    tables = triples = cases = conflicts = singles = wraps = nonmatching = perfect = partial = 0
    for l in range(1, 8):
        for seed in range(4):
            tag, size, num, tape = next(it).split()
            if (tag, int(size), int(num)) != ("T", l, seed):
                raise ValueError("unexpected table")
            literals = formula(l, seed)
            n, actual = data(tape)
            if n != 6*l or actual != list(tokens(literals)):
                raise ValueError(("wrong table", l, seed))
            tables += 1
            triples += len(actual)
            for i, (a, b, _) in enumerate(actual[:6*l:2]):
                singles += b == i
                wraps += b < a
            for t in range(64):
                tag, num, bits, x = next(it).split()
                chosen = selection(literals, t)
                if (tag, int(num)) != ("S", t) or bits != "".join(
                        str(int(i in chosen)) for i in range(len(actual))):
                    raise ValueError(("selection", l, seed, t))
                # A true choice is precisely a choice whose third coordinate is even.
                owners = {literals[a][0] for i in chosen
                          for a, _, c in [actual[i]] if a < 3*l and c % 2 == 0}
                if x != "".join(str(int(i in owners)) for i in range(7)):
                    raise ValueError(("assignment", l, seed, t))
                cases += 1
                conflicts += any(i in chosen and i+1 in chosen for i in range(0, 6*l, 2))
                valid = all(len({actual[i][d] for i in chosen}) == len(chosen)
                            for d in range(3))
                if t in (2, 3, 4, 5) and (not valid or len(chosen) != (n//2 if t < 4 else n)):
                    raise ValueError(("invalid matching fixture", l, seed, t))
                nonmatching += not valid
                perfect += valid and len(chosen) == n
                partial += valid and 0 < len(chosen) < n
    if next(it, None) is not None or not all((singles, wraps, conflicts, nonmatching)):
        raise ValueError("selection coverage")
    return (f"{tables} tables, {triples} triples, {singles} singleton cycles, {wraps} wraps, "
            f"{cases} selections, {perfect} perfect, {partial} nonempty partial, "
            f"{nonmatching} nonmatchings, {conflicts} conflicting choices")


if __name__ == "__main__":
    records = list(sys.stdin)
    print(check(records))
    for i in [0, 1, 3, len(records)-1]:
        altered = records.copy()
        s = altered[i].strip()
        pos = s.index(" ", 2) + 1 if i == 1 else len(s)-1
        altered[i] = s[:pos] + ("1" if s[pos] == "0" else "0") + s[pos+1:]
        try:
            check(altered)
        except (ValueError, IndexError):
            continue
        raise ValueError(("missed bit flip", i))
    print("4 deliberate bit flips detected")
    if "--patch" in sys.argv:
        if not __debug__:
            raise RuntimeError("Enable assertions for the patch checker")
        import check_patch
        checks = deletions = 0
        for line in records:
            tag, a, b, c = line.split()
            if tag == "T":
                n, triples = data(c)
            elif a in ("4", "5"):
                chosen = {i for i, bit in enumerate(b) if bit == "1"}
                check_patch.check(triples, chosen, n)
                checks += 1
                deletions += 27 * len(triples) + 6 * n
        print(f"{checks} exact decompositions, {deletions} single-triangle deletions")
