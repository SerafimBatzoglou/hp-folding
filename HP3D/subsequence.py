"""Choose the retained H's and the rows jointly. See SUBSEQUENCE.md."""

from functools import cache

import lookahead
import one_strip
import shells
from fold import score
from shelf import stats
from two_ends import expand


SHORT = (0, 56, 64, 703, 704)


@cache
def menu():
    """Lists of lengths of consecutive H runs, in reverse reading order."""
    result = {}
    for j in SHORT:
        if j == 0:
            result[j] = ((3,), (1, 2), (2, 1), (1, 1, 1))
        elif j in (56, 64):
            result[j] = ((6 if j == 56 else 9,),)
        else:
            # The three optional direct steps already have adjacent H sites.
            runs = []
            for mask in range(8):
                bits = [1, 1, mask & 1, (mask >> 1) & 1, 1, mask >> 2, 1]+[0]*14
                if j == 703:
                    bits.reverse()
                runs.append(tuple(map(len, ('H'+''.join('PH' if b else 'H' for b in bits)).split('P'))))
            result[j] = tuple(runs)
    return result


def latest(word):
    """For every prefix and run length, the latest possible final H index."""
    bound = max(max(a) for runs in menu().values() for a in runs)
    table, span = [], 0
    row = [-1]*(bound+1)
    for i, c in enumerate(word):
        span = span+1 if c == 'H' else 0
        if span:
            row = row.copy()
            for k in range(1, min(span, bound)+1):
                row[k] = i
        table.append(row)
    return table


def match(t, runs, table):
    """Latest backward placement with last H fixed at index t."""
    if table[t][runs[0]] != t:
        return None
    out = [(t-runs[0]+1, t)]
    for k in runs[1:]:
        upto = out[-1][0]-2
        if upto < 0 or (end := table[upto][k]) < 0:
            return None
        out.append((end-k+1, end))
    return out


def improve(table, key, value, path):
    if key not in table or value > table[key][0]:
        table[key] = value, path


def plan(word):
    """Maximum row credit plus retained positive gaps on at least eight rows."""
    if word.count('H') < 24:
        return None
    table = latest(word)
    pay = {(p, j): lookahead.credit(p, j) for p in (0, 1) for j in SHORT}
    # before[s] includes the best bridge into an H at s, but no new row.
    before, earlier, previous = [], {}, {}
    for t, c in enumerate(word):
        entry = earlier.copy()
        for key, (value, path) in previous.items():
            improve(entry, key, value, path)
            improve(earlier, key, value+1, path)
        entry[0, 0] = 0, None
        before.append(entry)
        previous = {}
        if c != 'H':
            continue
        for j, masks in menu().items():
            for runs in masks:
                blocks = match(t, runs, table)
                if blocks is None:
                    continue
                start = blocks[-1][0]
                for (count, i), (value, path) in before[start].items():
                    b = pay[count % 2, j][i]
                    if b == 255:
                        continue
                    size = count+1 if count < 9 else 8
                    improve(previous, (size, j), value+b+len(runs)-1, (j, blocks, path))
    # Only the immediately preceding end has not yet entered earlier.
    for key, (value, path) in previous.items():
        improve(earlier, key, value+1, path)
    best = max((a for (n, _), a in earlier.items() if n >= 8),
               key=lambda a: a[0], default=None)
    if best is None:
        return None
    value, path = best
    rows, kept = [], []
    while path:
        j, blocks, path = path
        rows.append(j)
        for a, b in blocks:
            kept.extend(range(b, a-1, -1))
    return value-1, rows[::-1], kept[::-1]


def realize(word, result):
    _, rows, kept = result
    rows = rows+[0]*((3-len(rows)) % 4)
    gs = [b-a-1 for a, b in zip(kept, kept[1:])]
    pts, lanes = lookahead.build(gs, rows)
    x, y, z = pts[len(kept)-1]
    return ([(0, 0, -d) for d in range(kept[0], 0, -1)]
            + expand(pts[:len(kept)], lanes[:len(gs)], gs)
            + [(x, y, z-d) for d in range(1, len(word)-kept[-1])])


def best(word):
    candidates = [(a, reverse) for reverse in (False, True)
                  if (a := plan(word[::-1] if reverse else word)) is not None]
    return max(candidates, key=lambda item: item[0][0], default=None)


def direct(word, choice=None):
    if choice is None:
        choice = best(word)
    if choice is None:
        raise ValueError('Need at least 24 H sites')
    a, reverse = choice
    return realize(word[::-1], a)[::-1] if reverse else realize(word, a)


def sufficient(word):
    h, g, r, l = stats(word)
    choice = best(word)
    upper = (20*h-8-2*g-3*r-3*l)//4
    return choice is not None and 4*(choice[0][0]-111) >= 3*upper


def fast(word):
    candidate = one_strip.fast(word)
    if word.count('H') < 24 or shells.passes(word, score(word, candidate), (3, 4)):
        return candidate
    return max((candidate, direct(word)), key=lambda path: score(word, path))


def solve(word):
    """Keep the ONE_STRIP guarantees, including the bounded-H fallback."""
    candidate = fast(word)
    ratio = (3, 4) if one_strip.covered(*one_strip.counts(word)) else (37, 50)
    if shells.passes(word, score(word, candidate), ratio):
        return candidate
    return shells.exact(word)
