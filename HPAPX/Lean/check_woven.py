"""Trace the physical schedule from left to right and check the exact records and HP letters."""
from itertools import product
import sys


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def field(bits):
    return "".join("1"+b for b in bits)+"0"


def table(items):
    return field("1"*len(items))+"".join(map(field, items))


def widths(items):
    return table(["1"*w for w in items])


def trace(plan):
    # Direct motion between successive stops. Record the physical row at each reverse visit.
    out, back = [], [None]*(len(plan)+1)
    stops = [i for i, (_, hit) in enumerate(plan) if hit] + [len(plan)]
    first = 0
    for end in stops:
        leg = [w for w, _ in plan[first:end]]
        out.extend(leg)
        out.append(1)
        for i in range(end, first-1, -1):
            back[i] = len(out)
            if i > first:
                out.append(plan[i-1][0])
        out.append(1)
        out.extend(leg)
        if end < len(plan):
            out.append(2)
        first = end+1
    return out, back, stops[0]


def check_scan(record, d, seed):
    op, depth, code, state, full, back = record.split()
    require((op, int(depth), int(code)) == ("S", d, seed), "record order")
    digits = [(seed//4**i) % 4 for i in range(d)]
    plan = [(2*(a % 2), a >= 2) for a in digits]
    path, visits, head = trace(plan)
    pending = [w for w, _ in plan[:head]]
    rest = path[3*head+2:]
    require(state == field(widths(pending))+widths(rest), "suffix state")
    require(len(state) <= 21*d+4, "state too long")
    require(full == widths(path), "supply width tape")
    require(list(map(int, back.split(","))) == visits, "reverse visit")


def layout(g, m, w, seed):
    # Vertex numbers in disjoint parts have independent tags.
    def bit(k, i, j):
        return ((seed+k*k+13*k+11*i+i*i) >> j) % 2

    def physical(group, edge):
        plan = []
        for i in range(m):
            plan.extend([(0, False), (0, False), (2, False), (0, False)])
            for j in range(w):
                a = bit(3*edge, i, j)
                b_left, b_right = bit(3*(2*edge+1)+1, i, j), bit(3*edge+1, i, j)
                c_left, c_right = bit(3*(3*edge+5)+2, i, j), bit(3*(4*edge+2)+2, i, j)
                hits = ({a, 2+b_left}, {3-b_right, 4+c_left}, {a, 2, 3, 4+c_right}, set())[group]
                plan.extend((2, k in hits) for k in range(6))
        if group == 2:
            path, back, _ = trace(plan)
            return path, back
        return [4 if hit else v for v, hit in plan], list(range(len(plan)+1))

    tape, pieces, addresses = [], [], {}
    k = 4+6*w
    position = 0
    for j in range(6*g):
        group, edge = min(j//g, 3), j % g
        path, visits = physical(group, edge)
        tape.append(field(str(int(group == 3)))+widths(path))
        blocks = ["011100"+"01100"*q for q in path]
        if group < 3:
            for i in range(m):
                prefix = "".join(blocks[:visits[k*i]])
                addresses[group, edge, i] = position+len(prefix)+2
        sep = 10000*(g+k*m+10) + (j+1 == 3*g)
        end = "01110" if j+1 == 6*g else "0111"+"0"*(sep-2)
        part = "".join(blocks)+end
        pieces.append(part)
        position += len(part)
    return table(tape), pieces or ["0"], addresses


CASES = [(0, 0, 1, 0), (0, 3, 2, 1), (1, 0, 2, 3), (1, 1, 1, 16),
         (2, 2, 2, 7), (3, 1, 3, 13), (2, 3, 1, 5), (1, 2, 5, 31)]


def check_words(rows):
    it = iter(rows)
    letters = positions = hydrophobic = 0
    for params in CASES:
        g, m, w, seed = params
        op, *nums, bits = next(it).split()
        require(op == "G" and tuple(map(int, nums)) == params, "graph order")
        tape, pieces, addresses = layout(*params)
        require(tape == bits, "strand tape")
        for part in pieces:
            require(next(it).split() == ["W", part], "HP letters")
            letters += len(part)
            hydrophobic += part.count("1")
        for e, i in product(range(g), range(m)):
            loc = [addresses[j, e, i] for j in range(3)]
            require(next(it).split() == ["P", str(e), str(i), *map(str, loc)], "absolute position")
            positions += len(loc)
    require(next(it, None) is None, "trailing lines")
    return letters, hydrophobic, positions


def reject(call, *args):
    try:
        call(*args)
    except ValueError:
        return
    raise ValueError("undetected corruption")


def main(lines):
    scans = visits = 0
    for d in range(8):
        for seed in range(4**d):
            s = next(lines)
            check_scan(s, d, seed)
            scans += 1
            visits += d+1
    for j in (3, 4, 5):
        row = s.split()
        row[j] = ("0" if row[j][0] == "1" else "1")+row[j][1:]
        reject(check_scan, " ".join(row), d, seed)
    words = list(lines)
    letters, hh, loc = check_words(words)
    for op, num in [("G", 5), ("W", 1), ("P", 5)]:
        changed = words.copy()
        i = next(i for i, r in enumerate(words) if r.startswith(op+" ") and len(r) > 12)
        record = words[i].split()
        v = record[num]
        record[num] = v[:-1]+("1" if v[-1] == "0" else "0")
        changed[i] = " ".join(record)
        reject(check_words, changed)
    print(f"{scans} suffix states and supply traversals, {visits} reverse visits")
    print(f"{len(CASES)} graphs, {letters} letters ({hh} H), {loc} absolute addresses")
    print("6 deliberate corruptions detected")


if __name__ == "__main__":
    main(iter(sys.stdin))
