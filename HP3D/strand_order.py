"""Carry the chosen row order across intervening horizontal routes."""

from functools import cache
from itertools import product
from math import isqrt

import double_turn as old
from double_turn import RATIO, index, passes, upper
from fold import score, split
import shells


@cache
def edges(now, later, mask):
    """Options for two simultaneous steps, in the order of the strands."""
    def horizontal(j):
        a, b = now[j], later[j]
        if mask >> j & 1:
            return '-'
        options = '.' if a != 2 else ''
        if b >= 0 and 2 in (a, b):
            options += 'h' if 0 in (a, b) else 'b'
        return options
    return tuple((int(a in 'hb')+2*int(b in 'hb'), int(a == 'b')+int(b == 'b'), a+b)
                 for a, b in product(horizontal(0), horizontal(1)))


class Table:
    """Costs for each possible first transverse loan, found in two sweeps."""
    def __init__(self, steps, y):
        self.y, self.n = y, len(steps)
        self.steps = [(0, 0), *steps, (0, 0)]
        count = len(self.steps)
        large = 2*count+1
        prev = [large]*4
        prev[0] = 0
        self.left = []
        self.options = {}
        events = {}
        for i, (a, b) in enumerate(zip(self.steps, self.steps[1:]+[(-1, -1)])):
            nxt = [large]*4
            choices = {}
            for mask in range(4):
                self.options[i, mask] = edges(a, b, mask)
                for dest, loss, how in self.options[i, mask]:
                    if prev[mask]+loss < nxt[dest]:
                        nxt[dest] = prev[mask]+loss
                        choices[dest] = mask, how
            if sorted(a) == [0, 2]:
                events[i] = (prev[0], a.index(2))
            prev = nxt
            self.left.append(choices)
        assert prev[0] < large
        self.base = prev[0]
        self.right = {}
        later = [0]+[large]*3
        bids = []
        for i in reversed(range(count)):
            now = [large]*4
            for mask in range(4):
                for dest, loss, how in self.options[i, mask]:
                    if later[dest]+loss < now[mask]:
                        now[mask] = later[dest]+loss
                        self.right[i, mask] = dest, how
            if i in events:
                before, row = events[i]
                if before+later[0] < self.base:
                    bids.append((before+later[0], self.column(i), row ^ y, i))
                if later[0] < now[0]:
                    now[0] = later[0]
                    self.right[i, 0] = 0, 'vv'
            later = now
        self.bids = sorted(bids)

    def column(self, i):
        return self.n-i if self.y else i-1

    def trace(self, bits):
        amount, start = self.base, len(self.steps)
        for value, x, b, i in self.bids:
            if bits[x] == b:
                amount, start = value, i
                break
        path = ['vv']*len(self.steps)
        mask = 0
        for i in reversed(range(start)):
            mask, path[i] = self.left[i][mask]
        assert not mask
        for i in range(start+1, len(path)):
            mask, path[i] = self.right[i, mask]
        assert not mask and sum(u.count('b') for u in path) == amount
        return amount, path

    def mean(self, bits):
        """Conditional mean holes in units 2^(-n), None for each unassigned bit."""
        scale = 1 << self.n
        total = 0
        for cost, x, b, _ in self.bids:
            if bits[x] is None:
                scale >>= 1
                total += cost*scale
            elif bits[x] == b:
                return total+cost*scale
        return total+self.base*scale


def select(tables, n):
    """Derandomize the mean cost. Also try the earliest requested orientations."""
    bits, first = [None]*n, [0]*n
    affected = [[] for _ in bits]
    for row in tables:
        for _, x, _, _ in row.bids:
            affected[x].append(row)
        for i, pair in enumerate(row.steps):
            if sorted(pair) == [0, 2]:
                first[row.column(i)] = pair.index(2) ^ row.y
                break
    for x, rows in enumerate(affected):
        def loss(b):
            bits[x] = b
            return (b << n)+9*sum(row.mean(bits) for row in rows)
        bits[x] = min((0, 1), key=loss)
    return min((bits, first, [0]*n, [1]*n),
               key=lambda b: (sum(b) << n)+9*sum(row.mean(b) for row in tables))


def plan(gs, w):
    assert w >= 2 and (len(gs)+1) % (4*w) == 0
    tables = {}
    for low in range(0, (len(gs)+1)//(2*w), 2):
        for y in (0, 1):
            seq = [tuple(min(2, gs[index(x, y, low+j, w)]) for j in (0, 1))
                   for x in range(w-1)]
            tables[low, y] = Table(seq[::-1] if y else seq, y)
    bits = select(list(tables.values()), w-1)
    swaps, lanes, skips, tips = {}, {}, set(), {}
    cost = sum(bits)
    for (low, y), row in tables.items():
        missing, path = row.trace(bits)
        cost += 9*missing
        # A transverse loan fixes the order on its incoming side.
        entry = {i: row.steps[i].index(2) ^ bits[row.column(i)] ^ y
                 for i, h in enumerate(path) if h == 'vv'}
        order = 0
        for i in reversed(range(1, w)):
            x, step = row.column(i), path[i]
            order = entry.get(i, order)
            if order:
                for j in (0, 1):
                    swaps[x+y, y, low+j] = 1-2*j
            for j in (0, 1):
                k = index(x, y, low+j, w)
                z = low+(order ^ j)
                lanes[k] = z
                if step == 'vv' and gs[k] >= 2:
                    tips[k] = x, y, 2*low+1-z
        assert not order
        for i, step in enumerate(path):
            for j, kind in enumerate(step):
                if kind not in 'hb':
                    continue
                x, t = row.column(i), row.column(i+1)
                if kind == 'b':
                    skips.add(min(index(p, y, low+j, w) for p in (x, t)))
                else:
                    a, b = (x, t) if row.steps[i][j] == 2 else (t, x)
                    k = index(a, y, low+j, w)
                    tips[k] = b, y, lanes[k]
    assert cost == sum(bits)+9*len(skips)
    return (cost, bits, swaps, skips, tips), lanes


def sheet(word, w=None):
    h = word.count('H')
    if not h:
        raise ValueError('Need an H')
    w = max(2, isqrt(h//2)) if w is None else w
    head, gs, tail = split(word)
    positives = sum(k > 0 for k in gs)
    pads = (-h) % (4*w)
    if pads:
        gs.extend([tail]+[0]*(pads-1))
        tail = 0
    layout, lanes = plan(gs, w)
    n = (h+pads)//(2*w)
    bound = 9*w*n-5*w-5*n+2-layout[0]-9*pads-h+1+positives
    return old.build(head, gs, tail, layout, lanes)[:len(word)], layout, bound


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
