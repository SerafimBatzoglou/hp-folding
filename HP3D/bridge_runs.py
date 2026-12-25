"""Variable cuts, long bridges and unbounded positive groups. See BRIDGE_RUNS.md."""
from functools import cache
from itertools import groupby
from pathlib import Path

import crossing
from fold import score, split
import shared_rows as old
from shared_rows import passes, upper, RATIO
import shells


@cache
def prices():
    path = Path(__file__).with_name('bridge_values.txt')
    return {pattern: int(c) for pattern, c in map(str.split, path.read_text().splitlines())}


def shorten(gaps):
    middle = gaps[107:-103] if len(gaps) >= 472 else gaps
    blocks = []
    packs = 0
    for positive, run in groupby(middle, bool):
        n = sum(1 for _ in run)
        drop = max(0, (n-33)//6) if positive else 0
        packs += drop
        blocks.append(('1' if positive else '0')*(n-6*drop))
    return ''.join(blocks), packs


def accepts(gaps):
    bits, packs = shorten(gaps)
    h = len(gaps)+1
    n = len(bits)
    table = prices()
    best = [None]*(n+1)
    for i in range(min(n+1, 80)):
        best[i] = 0
    for i in range(n-14):
        if best[i] is None or not bits.startswith('0'*14, i):
            continue
        t = bits.find('1', i+14, i+43)
        if t < 0:
            continue
        for j in range(t+1, min(n, t+38)+1):
            if bits[j-1] == '0':
                break
            v = best[i]+table[bits[i:j]]-60*(t-i)-54*(j-t)+9
            if best[j] is None or best[j] < v:
                best[j] = v
    gain = 28*packs+9*sum(x >= 2 for x in gaps)
    return any(v is not None and 80*(gain+v+1500) >= h for v in best[-80:])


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
        return max((trial, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
