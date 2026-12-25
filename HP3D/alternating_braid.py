"""Change alignment and row order at the same bend of an FCC sheet."""

from math import isqrt

from bend_sheet import frame
from fold import bridge, score, split
import shells
import strand_order as old
from strand_order import RATIO, edges, passes, upper


def donor(seq, i):
    return i+3 <= len(seq) and not seq[i+2] and not (seq[i] and seq[i+1])


def pair(a, b, first, drift):
    """Read both strands in the local positive direction. Include two exterior slots."""
    n = len(a)
    assert n == len(b) and n and drift >= 0
    rows = tuple(tuple(min(2, v) for v in seq) for seq in (a, b))
    best = [{} for _ in range(n+3)]
    back = {}
    best[0][0, 0, False] = 0

    def get(i, j):
        if i == -1 or i == n:
            return 0, 0
        return rows[0][i], rows[1][j]

    for x in range(-1, n+1):
        for state, cost in best[x+1].items():
            d, pending, seen = state
            i, j = x+d, x-d
            here = get(i, j)

            def push(y, key, loss, kind):
                if cost+loss < best[y+1].get(key, 2*n+1):
                    best[y+1][key] = cost+loss
                    back[y, key] = x, state, kind

            if not d or max(i, j) < n-1:
                later = get(i+1, j+1) if x < n else (-1, -1)
                for mask, loss, kind in edges(here, later, pending):
                    push(x+1, (d, mask, seen), loss, kind)
            if pending or not 0 <= x < n:
                continue
            for r in (0, 1):
                if here[r] != 2 or not seen and r != ((first+x) % 2):
                    continue
                if not here[1-r] and (not d or max(i, j) < n-1):
                    push(x+1, (d, 0, True), 0, 'V'+str(r))
                e = d+2*r-1
                if abs(e) > min(drift, n-2-x) or not donor(rows[1-r], (i, j)[1-r]):
                    continue
                # Neither strand may finish before the last real column.
                if x+2 < n and x+2+abs(e) >= n:
                    continue
                push(x+2, (e, 0, True), 0, 'J'+str(r))
    key = min(best[-1], key=best[-1].get)
    amount, end, path = best[-1][key], n+1, []
    assert key[:2] == (0, 0)
    while end > -1:
        x, key, kind = back[end, key]
        path.append((x, key[0], kind))
        end = x
    return amount, path[::-1]


def expand(a, b, steps, first, invert=False, low=0):
    """Turn a pair of plans into FCC paths, still in the local reading order."""
    n = len(a)
    bits = [(x+first) % 2 for x in range(n)]
    f = [0]
    for d in bits:
        f.append(f[-1]-d)
    route = frame(bits[::-1] if invert else bits)[2]

    def point(x, y, z):
        return (n-x, 1-y, low+1+f[-1]-z) if invert else (x, y, low+z)

    def station(x, q):
        return point(x, 0, f[x]+q)

    def tip(x, q):
        return point(x+1, -1, f[max(0, x)]+q)

    order = [0]*(len(steps)+1)
    for k in reversed(range(len(steps))):
        x, _, kind = steps[k]
        order[k] = int(kind[1]) ^ bits[x] if kind[0] in 'JV' else order[k+1]
    assert not order[0]
    paths = [[station(0, j)] for j in (0, 1)]
    for k, (x, d, kind) in enumerate(steps):
        if x in (-1, n):
            continue
        for j, row in enumerate((a, b)):
            seq = paths[j]
            q, t = j ^ order[k], j ^ order[k+1]
            i = x+d if not j else x-d
            m = row[i]
            if kind[0] == 'V':
                if m:
                    seq.extend(route(m, tip(x, q), tip(x, 1-q)))
                seq.append(station(x+1, t))
            elif kind[0] == 'J':
                u, v = tip(x, q), tip(x+1, q)
                if int(kind[1]) == j:
                    seq.extend(route(m, u, v))
                else:
                    if m:
                        seq.extend(route(m, u, v))
                    seq.append(station(x+1, q))
                    mid = row[i+1]
                    if mid:
                        seq.extend(route(mid, u if mid == 1 else v, u))
                    seq.append(station(x+1, 1-q))
                seq.append(station(x+2, t))
            else:
                code = kind[j]
                if code == 'b':
                    seq.extend(route(m+1+row[i+1], tip(x, q), tip(x+1, q)))
                    seq.append(station(x+2, q))
                    continue
                if code == '-' and steps[k-1][2][j] == 'b':
                    continue
                if m:
                    spare = x+(1 if code == 'h' else -1)
                    if m == 1:
                        seq.append(tip(x, q))
                    elif spare < x:
                        seq.extend(route(m, tip(spare, q), tip(x, q)))
                    else:
                        seq.extend(route(m, tip(x, q), tip(spare, q)))
                seq.append(station(x+1, q))
    return paths


def sheet(word, w=None, drift=3):
    h = word.count('H')
    if not h:
        raise ValueError('Need an H')
    w = max(2, isqrt(h//2)) if w is None else w
    head, gs, tail = split(word)
    positives = sum(v > 0 for v in gs)
    pad = (-h) % (4*w)
    if pad:
        gs.extend([tail]+[0]*(pad-1))
        tail = 0

    def try_bits(bit):
        cost, jumps, plans = (w-1+bit)//2, 0, []
        for start in range(0, h, 4*w):
            for y in (0, 1):
                first = bit ^ (y*((w-2) % 2))
                i, j = ((0, 3), (2, 1))[y]

                def row(r):
                    t = start+r*w
                    gaps = gs[t:t+w-1]
                    return gaps[::-1] if (r+y) % 2 else gaps

                a, b = row(i), row(j)
                missing, plan = pair(a, b, first, drift)
                cost += 9*missing
                jumps += sum(kind[0] == 'J' for _, _, kind in plan)
                plans.append((start, y, i, j, a, b, plan, first))
        return cost, jumps, plans

    cost, jumps, plans = min((try_bits(b) for b in (0, 1)), key=lambda r: r[0])
    rows = [None]*((h+pad)//w)
    for start, y, i, j, a, b, plan, first in plans:
        walks = expand(a, b, plan, first, bool(y), start//(2*w))
        for r, seq in zip((i, j), walks):
            rows[start//w+r] = seq[::-1] if (r+y) % 2 else seq
    path = [(0, 0, -j) for j in range(head, 0, -1)]
    for k, seq in enumerate(rows):
        if k:
            path.extend(bridge(path[-1], seq[0], gs[k*w-1]))
        path.extend(seq)
    x, y, z = path[-1]
    path.extend((x, y, z+i) for i in range(1, tail+1))
    levels = (h+pad)//(2*w)
    bound = 9*w*levels-5*w-5*levels+2-cost-9*pad-h+1+positives
    return path[:len(word)], jumps, bound


def new_class(word):
    return 'H' in word and 4*sheet(word)[2] >= 3*upper(word)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    if 'H' not in word:
        return old.fast(word)
    path = sheet(word)[0]
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, old.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
