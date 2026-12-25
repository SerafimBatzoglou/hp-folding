"""Switch between local pattern transfers and general strips. See PARTIAL_COVER.md."""
from functools import cache
from pathlib import Path

import crossing
from fold import score, split
from halo import allowance
import renewal as old
from renewal import RATIO, passes, upper
from run_stacks import counts
import shells
import small_groups

SWITCH = 82000
LOSS = 790000


@cache
def paired():
    path = Path(__file__).with_name('paired_cut_values.txt')
    return {s: int(c) for s, c in map(str.split, path.read_text().splitlines())}


def gain(b, payment):
    return min(5000, 25*payment-1440*len(b)+150*b.count('1')+224*b.count('01'))


def best(bits, *, single_only=False, extra=None, nine=None):
    tables = [old.prices()] if single_only else [old.prices(), paired()]
    if extra is not None:
        tables.append(extra)
    if nine is not None:
        tables.append(nine)
    required = 9 if nine is not None else 11 if extra is not None else 14
    n = len(bits)
    ending = [[0]*(n+1) for _ in tables]
    record = 0
    for i in range(n+1):
        for row in ending:
            record = max(record, row[i])
        if not bits.startswith('0'*required, i):
            continue
        for table, row in zip(tables, ending):
            start = max(record-SWITCH, row[i])
            lo, hi = (12, 80) if table is extra else (15, 59)
            if table is nine:
                lo, hi = 10, 78
            for j in range(i+lo, min(n, i+hi)+1):
                b = bits[i:j]
                if b in table:
                    row[j] = max(row[j], start+gain(b, table[b]))
    return record


def margin(word, *, extra=None, nine=None):
    h, g, r, ell = counts(word)[:4]
    base = 225*ell+r+75*allowance(g, r, ell)-60*h
    s = ''.join('1' if x else '0' for x in split(word)[1])
    return max((base+best(s[::sign], extra=extra, nine=nine), sign) for sign in [1, -1])


def direction(word):
    h = word.count('H')
    amount, sign = margin(word)
    return sign if h and amount >= h else 0


def covered(word):
    return bool(direction(word)) or old.covered(word)


def block(word, w, t):
    """Explicit core competitor for the order-sensitive inequality."""
    other = small_groups.block(word, w, t)
    if word.count('H') < 473:
        return other
    return max((other, crossing.guarded_strip(word)), key=lambda p: score(word, p))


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
