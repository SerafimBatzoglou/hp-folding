"""Use variable cuts inside an HH run. See MOVING_CUTS.md."""
from functools import cache
from pathlib import Path

import crossing
from fold import score, split
import group_pairs as old
from group_pairs import RATIO, passes, upper
import shells


@cache
def prices():
    path = Path(__file__).with_name('moving_values.txt')
    return {pattern: int(c) for pattern, c in map(str.split, path.read_text().splitlines())}


def accepts(gaps, *, table=None, maxlen=26):
    """Allow compensation across the pieces of a partition."""
    n = len(gaps)
    lo, hi = (107, n-103) if n >= 472 else (0, n)
    bits = ''.join('1' if x else '0' for x in gaps)
    long = [0]
    for x in gaps:
        long.append(long[-1]+int(x >= 2))
    if table is None:
        table = prices()
    best = [None]*(hi+1)
    for i in range(lo, min(hi+1, lo+maxlen)):
        best[i] = 0
    for i in range(lo, hi-14):
        if best[i] is None or not bits.startswith('0'*14, i):
            continue
        for j in range(i+15, min(i+maxlen, hi)+1):
            b = bits[i:j]
            if b not in table:
                continue
            gain = (table[b]-60*(j-i)+6*b.count('1')
                    +9*(b.count('01')+long[j]-long[i]))
            value = best[i]+maxlen*gain-(j-i)
            if best[j] is None or best[j] < value:
                best[j] = value
    return any(x is not None and x >= 0 for x in best[max(lo, hi-maxlen+1):])


def direction(word):
    gaps = split(word)[1]
    if accepts(gaps):
        return 1
    if accepts(gaps[::-1]):
        return -1
    return 0


def covered(word):
    return bool(direction(word)) or old.covered(word)


def fast(word):
    if word.count('H') >= 473 and (sign := direction(word)):
        trial = crossing.guarded_strip(word[::sign])[::sign]
        if passes(word, score(word, trial), (3, 4)):
            return trial
        other = crossing.guarded_strip(word[::-sign])[::-sign]
        if passes(word, score(word, other), (3, 4)):
            return other
        return max((trial, other, old.fast(word)), key=lambda path: score(word, path))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
