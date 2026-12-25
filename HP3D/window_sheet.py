"""Window graph for the depth-four part of the sheet payment. See WINDOW_SHEET.md."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

import cascade
import coupled_profile
import even_streaks
import exchange_side
import lift
import near_slots
import shifted_bypass

if not __debug__:
    raise RuntimeError("Enable assertions")

# 24 common and auxiliary counts, two sets through EVEN_STREAKS, then
# the two SHIFTED_BYPASS extensions. Zero-fill the unused locations.
B = shifted_bypass.CLEAR
E = 2+6*len(shifted_bypass.DEPTHS)
SIZE = 24+2*(B+E)
assert (B, E) == (286, 92)


def col(p, i):
    return 24+B*p+i if i < B else 24+2*B+E*p+i-B


@cache
def terms():
    """Integer coefficients in eighths of a contact. Column zero is 1."""
    tab = []
    for c, keys in cascade.bulk(exchange_side.terms):
        if any(72 <= j < 84 for _, j in keys):
            assert c < 0
            continue
        tab.append((-c, tuple(col(p, i) for p, i in keys)))
    for k, p in product((2, 4), range(2)):
        for a, b, guard in even_streaks.rules(k):
            pair = col(p, a), col(1-p, b)
            extra = () if guard is None else (col(p, lift.FREE if guard else 1),)
            tab.append((10, pair+extra))
    for n, p, d in product(range(2, 5), range(2), range(2)):
        j = shifted_bypass.index(n)
        pair = col(p, j+d), col(1-p, j+2+d)
        tail = pair+(col(1-p, j+4),)
        tab.extend(((12, tail), (4, pair+(col(1-p, j+5),)),
                    (4, tail+(col(p, B+1),)), (4, tail+(col(1-p, B),))))
    return tuple(tab)


def score(sums):
    h = int(sums[0])
    return Fraction(28*h**5+8*int(sums[2])*h**4+
                    sum(c*prod(int(sums[k]) for k in keys)*h**(5-len(keys))
                        for c, keys in terms()), 8*h**5)


@cache
def masks():
    used = {j for _, keys in terms() for j in keys}
    sets = [{i for i in range(B+E) if col(p, i) in used} for p in range(2)]
    assert sets[0] == sets[1] and len(sets[0]) == 161
    return sorted(sets[0])


def span(i):
    """Predecessors, successors in scan order, before sliding the counts."""
    if i in (12, 20):
        return 1, 4
    if i == 45:
        return 1, 3
    if 63 <= i < 72:
        return (4, 1) if (i-63) % 3 == 0 else (2+(i-63)//3, 2)
    if 158 <= i < 190:
        return 3+2*((i-158)//16), 1
    if 288 <= i < 306:
        return 2+(i-288)//6, 1
    return 3, 3


def evaluate(path):
    """Direct local formula in one scan. Arrows in path use scan coordinates."""
    g, arrow = zip(*path)
    d = [x == 2 and not a for x, a in path]
    m = [bool(x or a) for x, a in path]
    f = [d[i] and not d[i-1] for i in range(7)]
    u = [g[i] == 1 and not m[i-1] for i in range(7)]
    safe = [bool(g[i]) and not f[i] and not u[i] for i in range(7)]
    out = bytearray(B+E)

    # SLIDE through RUNTRADE, except for three longer lookaheads.
    i = 3
    a, b = i-1, i+1
    next_long = g[b] == 2
    mm = m[i] and m[b]
    pre = d[a] and d[i]
    tail = g[i] == 1 and not m[b]
    out[:11] = bytes((d[i], m[i], d[i] and d[b], mm, d[i] and next_long,
                      f[i], f[i] and g[b] == 1, u[i], m[i] and not u[i],
                      not m[a] and not m[i], f[i] and d[b] and not d[b+1]))
    out[12] = f[2] and d[3] and d[4] and not d[5]
    out[15] = not g[i] and arrow[i] == -1
    out[16] = not g[i] and arrow[i] == 1 and not d[b+1]
    out[17] = not m[i]
    out[18] = f[i] and next_long
    out[19] = safe[i]
    out[20] = f[2] and all(d[3:6]) and not d[6]
    out[27] = pre and d[b]
    out[28] = f[i] and d[b]
    out[29] = pre
    out[30] = pre and d[a-1]
    out[31] = pre and not d[a-1]
    out[32] = mm or u[i]
    out[33] = mm and not u[i]
    out[36] = pre and g[b] == 1
    out[37] = d[i] and next_long and not d[b]
    out[38] = tail and not d[a]
    out[39] = tail and d[a]
    out[40] = not g[i] and m[i] and not m[b]
    out[41] = safe[i] and safe[b]
    out[42] = g[i] == 1 and not d[a]
    out[43] = g[i] == 1 and d[a]
    out[44] = not d[i]
    out[45] = safe[i] and m[b] and m[b+1] and safe[b+2]

    if pre:
        out[46+2*d[1]+d[4]] = 1
    for late, inside in product((0, 1), repeat=2):
        if not (m[a] and g[i]) or (inside and m[b]):
            continue
        if late and m[1] or not late and not (safe[a] or f[a]):
            continue
        probe = 2 if f[i] else int(not late and f[a])
        if late or inside or probe:
            out[50+6*late+3*inside+probe] = 1
    out[62] = m[i] and not safe[i]
    for n in range(2, 5):
        j = 63+3*(n-2)
        out[j] = (d[5] and g[6] == 1 and not f[4] and not d[6-n]
                  and not (f[2] and all(d[3:6])))
        out[j+1] = g[5] == 1 and not d[6] and f[5-n] and all(d[5-n:5])
        out[j+2] = not any(m[4-n:6])

    # NEAR_SLOTS and its two extensions. Each source type has its own
    # disjoint target classes. Index them in the original table order.
    out[97] = not m[i] and (not m[b] or g[b] == 1)
    out[96] = out[97] and not m[a]
    def clear(j):
        return (g[j] < 2 and not d[j+1] and
                not (g[j] == 1 and d[j-2] and d[j-1]))
    out[99] = clear(i) and clear(b)
    out[98] = out[99] and clear(a)
    if d[i]:
        kind = 0 if d[b] else 2 if next_long else 4
        out[100+kind+f[i]] = 1
    for number, (kind, first) in enumerate(near_slots.KINDS):
        if not m[i]:
            break
        fixed = first or not m[a]
        guard = 'any'
        if g[i] == 0:
            if kind != 'D' or first or not m[b]:
                guard = 'before' if arrow[i] < 0 else 'after'
        elif g[i] == 2:
            if kind == 'W' and f[i]:
                continue
            if (kind == 'W' and d[i]) or (f[i] and (first or kind == 'A')):
                guard = 'center'
        elif kind == 'W':
            if first and not m[a]:
                continue
            if first and d[a]:
                guard = 'empty'
        elif kind != 'D' or not m[b] or (first and not m[a]):
            if not d[a]:
                continue
            guard = 'before'
        rate = 2 if kind == 'W' else 6 if kind == 'A' or fixed and not m[b] else 3
        out[near_slots.LOOKUP[number, fixed, guard, rate]] = 1
    if not g[i] and m[i] and next_long and not d[b] and d[b+1]:
        out[144-m[a]] = 1
    out[145] = pre and next_long
    out[146] = f[i] and next_long
    out[147] = f[i] and not next_long
    out[148] = tail and m[a] and d[a]
    out[149] = tail and m[a] and not d[a]
    out[150] = m[a] and not m[i]
    out[151] = m[a] or m[i]
    out[152] = out[151] and not safe[i]
    out[153] = u[i] or out[150]
    out[154] = out[37] and f[i]
    out[155] = out[37] and not f[i]
    out[156] = u[i] and not m[b]
    out[157] = g[i] == 1 and m[a] and not d[a]

    # EVEN_STREAKS and SHIFTED_BYPASS share a right endpoint.
    out[286] = not d[i]
    out[287] = not d[i] and not d[b]
    for k in (2, 4):
        l = 5-k
        base = 158+8*(k-2)
        if all(d[l+1:6]):
            out[base+2*(not f[l+1])+d[6]] = 1
            out[base+4+d[6]] = f[l]
        if all(m[l+1:6]) and safe[5]:
            skip = g[6] == 1 and all(d[l:6])
            for inner in (0, 1):
                if (inner and (g[5] != 1 or m[6])) or (not inner and skip):
                    continue
                tests = [safe[l+1], f[l+1], not m[l], u[l],
                         f[l] and (k != 2 or inner or not d[l+1])]
                for r, ok in enumerate(tests):
                    out[base+6+2*r+inner] = ok
    for n in range(2, 5):
        l, j = 5-n, 288+6*(n-2)
        if not d[l] and all(d[l+1:6]):
            out[j] = g[6] == 1
            out[j+1] = d[6]
        out[j+2] = g[5] == 1 and not any(m[l:5])
        out[j+3] = out[j+2] and not m[6]
        out[j+4] = not d[l+1]
        out[j+5] = out[j+4] and not (d[5] or d[6])
    return out


def windows():
    vs, edges = coupled_profile.edges()
    nxt = {v: [b for a, b in edges if a == v] for v in vs}
    paths = [(v,) for v in vs]
    for _ in range(6):
        paths = [s+(t,) for s in paths for t in nxt[s[-1]]]
    return paths


def raw(path):
    row = bytearray(SIZE)
    for p, sign in enumerate((1, -1)):
        a = evaluate([(v[0], sign*v[p+1]) for v in path[::sign]])
        for j in masks():
            row[col(p, j)] = a[j]
    return row


def slide(paths, rows):
    """Move each bit to the right end of a shortest sufficient subword."""
    active = [col(p, j) for p in range(2) for j in masks()]
    packed = [int.from_bytes(row, 'little') for row in rows]
    remaining = sum(1 << (8*j) for j in active)
    result = [0]*len(rows)
    placement = {}
    for k in range(1, 8):
        for i in range(8-k):
            # Union of all differing coordinates within each subword class.
            first = {}
            diff = 0
            for path, r in zip(paths, packed):
                diff |= r ^ first.setdefault(path[i:i+k], r)
            mask = remaining & ~diff
            if not mask:
                continue
            remaining ^= mask
            for j in active:
                if (mask >> (8*j)) & 1:
                    placement[j] = i, k
            for t, path in enumerate(paths):
                result[t] |= mask & first[path[-k:]]
    assert not remaining and len(placement) == len(active)
    return [bytearray(r.to_bytes(SIZE, 'little')) for r in result], placement


def decorate(path, row):
    pos = [x[0] > 0 for x in path]
    flag, arrow, _ = path[-1]
    start = pos[-1] and not pos[-2]
    row[:9] = bytes((1, flag == 2 and not arrow, pos[-1], start,
                     flag == 2 and bool(arrow), all(pos[-3:]), all(pos[-4:]),
                     start and pos[-3], 0))
    row[23] = pos[-5:] == [1, 1, 0, 1, 1]
    for p in range(2):
        def b(i):
            return row[col(p, i)]
        # Reservation runs count M minus MM in the sum. Here the two
        # indicators are aligned at their right ends.
        j = 9+7*p
        row[j:j+7] = bytes((b(2), b(37), b(1)-b(3), b(7), b(105), b(101), b(40)))
    return bytes(row)


def minimize(edges):
    """Quotient by equality of the outgoing sets, including weights."""
    nodes = {u for u, _, _ in edges}
    assert nodes == {v for _, v, _ in edges}
    color = dict.fromkeys(nodes, 0)
    while True:
        lists = {v: set() for v in nodes}
        for u, v, w in edges:
            lists[u].add((color[v], w))
        codes = {}
        partition = {v: codes.setdefault(frozenset(lists[v]), len(codes))
                     for v in sorted(nodes)}
        if partition == color:
            break
        color = partition
    return sorted({(color[u], color[v], w) for u, v, w in edges}), color


def remember(edges):
    lifted = []
    for u, v, w in edges:
        for large in (0, 1):
            z = bytearray(w)
            z[8] = large*z[7]
            new = 1-z[7] if z[3] else large
            lifted.append((2*u+large, 2*v+new, bytes(z)))
    while True:
        keep = {a for a, _, _ in lifted} & {b for _, b, _ in lifted}
        trimmed = [(a, b, w) for a, b, w in lifted if a in keep and b in keep]
        if len(trimmed) == len(lifted):
            break
        lifted = trimmed
    rename = {a: i for i, a in enumerate(sorted(keep))}
    return [(rename[a], rename[b], w) for a, b, w in lifted], rename


def graph(audit=False):
    paths = windows()
    rows = [raw(s) for s in paths]
    new, placement = slide(paths, rows)
    orig = [(s[:-1], s[1:], decorate(s, r)) for s, r in zip(paths, new)]
    small, colors = minimize(orig)
    edges, rename = remember(small)
    if audit:
        return paths, rows, placement, orig, small, colors, edges, rename
    return edges


if __name__ == '__main__':
    paths, _, moves, large, small, colors, edges, _ = graph(True)
    print(len(terms()), 'terms, widths', sorted(Counter(k for i, k in moves.values()).items()))
    for table in (large, small, edges):
        print(len(set(i for i, _, _ in table)), 'vertices', len(table), 'arcs')
