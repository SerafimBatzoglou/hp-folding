"""Thick sheets on an optimized subsequence of H sites. See SELECTIVE.md."""

from array import array
from functools import cache

import coupled
import rebate
from fold import score, split
from overlap import passes
import shells

START = (0, -1, -1, 1, False, False, False)
TANGENTS = ((20, 3), (35, 5), (55, 7))
UNIT = 20000


def arc(state, gap, keep=True):
    """End with gap=-1. Other gap symbols are capped at three."""
    pending, first, second, length, incoming, busy, last_single = state
    columns = singles = promotions = adjacent = 0

    def close(right):
        nonlocal length, incoming, busy, last_single, columns, singles, adjacent
        if length <= 2:
            count = length
        elif incoming:
            count = 2 + length % 2
        elif length % 2:
            count = 1
        else:
            count = 2 * busy
        columns += (length + count) // 2
        singles += count
        adjacent += max(0, count - 1) + (last_single and count > 0)
        last_single = length == count
        busy = length == 1 or (length == 2 and incoming)
        length = 1
        incoming = right

    def emit(z, right=False):
        nonlocal length, columns
        if z:
            close(right)
        else:
            length += 1
            if length == 6:
                # Count a terminal double in advance.
                length = 4
                columns += 1

    def feed(z):
        # Match augmented gaps, after introducing promoted P stations.
        nonlocal second
        if second == -1:
            second = z
        elif second == 0 and z == 2:
            emit(0)
            emit(2)
            second = -1
        elif second == 2 and z == 0:
            emit(2, True)
            emit(0)
            second = -1
        else:
            assert second != 2
            emit(second)
            second = z

    def unpaired():
        nonlocal promotions
        if first >= 2:
            promotions += 1
            feed(first - 1)
            feed(0)
        elif first >= 0:
            feed(first)

    if gap == -1:
        assert not pending
        unpaired()
        assert second != 2
        if second >= 0:
            emit(second)
        close(False)
        return None, (columns, singles, promotions, adjacent, 0)

    pending = min(3, pending + gap)
    if not keep:
        return (min(pending + 1, 3), first, second, length, incoming, busy,
                last_single), (0, 0, 0, 0, 0)
    # Match reduced gaps. The cost of a new H is offset on a positive gap.
    val = -int(pending == 0)
    if (first >= 2 and pending == 0) or (first == 0 and pending >= 2):
        feed(min(2, first))
        feed(min(2, pending))
        first = -1
    else:
        unpaired()
        first = pending
    return (0, first, second, length, incoming, busy, last_single), (
        columns, singles, promotions, adjacent, val)


def price(a, b):
    """Tangent at (a/100,b/100) in units of 1/20000 of a contact."""
    return (210000 - 4*a*a - 2*a*b - 7*b*b, -180000 + 800*a + 200*b,
            -200000 + 200*a + 1400*b, UNIT, UNIT)


@cache
def graph():
    states = [START]
    indices = {START: 0}
    edges = [[] for _ in range(4)]
    final = {}
    for i, state in enumerate(states):
        if not state[0]:
            final[i] = arc(state, -1)[1]
        for gap in range(4):
            pair = []
            for keep in (False, True):
                target, inc = arc(state, gap, keep)
                if target not in indices:
                    indices[target] = len(states)
                    states.append(target)
                pair.append((indices[target], inc))
            edges[gap].append(pair)
    return edges, final


@cache
def prices(a, b):
    edges, final = graph()
    cost = price(a, b)

    def weight(inc):
        return sum(i*j for i, j in zip(cost, inc, strict=True))

    table = [[[(j, weight(inc)) for j, inc in pair] for pair in rows] for rows in edges]
    return table, {i: weight(inc) for i, inc in final.items()}


def plan(gaps, a, b, trace=True):
    """Maximize one linear score over all subsequences retaining both ends."""
    table, final = prices(a, b)
    values = {0: -UNIT}
    history = []
    for gap in gaps:
        transitions = table[min(3, gap)]
        nxt = {}
        if trace:
            pred = array('H', [0]) * len(transitions)
        for i, value in values.items():
            for j, inc in transitions[i]:
                new = value + inc
                if j not in nxt or new > nxt[j]:
                    nxt[j] = new
                    if trace:
                        pred[j] = i
        values = nxt
        if trace:
            history.append(pred)
    value, idx = max((v + final[i], i) for i, v in values.items() if i in final)
    if not trace:
        return value, None
    keep = [True] * (len(gaps)+1)
    for i in range(len(gaps), 0, -1):
        keep[i] = idx in final
        idx = history[i-1][idx]
    assert idx == 0 and keep[-1]
    return value, keep


def choose(gaps):
    return max((plan(gaps, a, b, False)[0], a, b) for a, b in TANGENTS)


def qualifies(gaps, value):
    h = len(gaps)+1
    g = sum(k > 0 for k in gaps)
    r = sum(k > 0 and (not i or not gaps[i-1]) for i, k in enumerate(gaps))
    ell = sum(k >= 2 for k in gaps)
    return value >= 3750*(20*h-14-2*g-3*(r+ell)) + 2*h


def new_class(word):
    if 'H' not in word:
        return False
    _, gaps, _ = split(word)
    return qualifies(gaps, choose(gaps)[0])


def covered(word):
    return coupled.covered(word) or new_class(word)


def relabel(word, keep):
    selected = iter(keep)
    return ''.join('H' if c == 'H' and next(selected) else 'P' for c in word)


def direct(word, choice=None):
    """Best predicted thick sheet. Return None if fewer than 64 H's remain."""
    if 'H' not in word:
        return None
    _, gaps, _ = split(word)
    value, a, b = choice if choice is not None else choose(gaps)
    check, keep = plan(gaps, a, b)
    assert check == value
    if sum(keep) < 64:
        return None
    return rebate.rebate(relabel(word, keep))


def compete(word, choice):
    candidate = direct(word, choice)
    if candidate is not None and word.count('H') > 153:
        if passes(word, score(word, candidate), (3, 4)):
            return candidate
    prior = coupled.fast(word)
    if candidate is None:
        return prior
    return max((prior, candidate), key=lambda p: score(word, p))


def fast(word):
    if word.count('H') < 64:
        return coupled.fast(word)
    return compete(word, choose(split(word)[1]))


def solve(word):
    """Polynomial time. The bounded-H exact fallback can be very expensive."""
    if word.count('H') <= 153:
        return coupled.fast(word)
    _, gaps, _ = split(word)
    choice = choose(gaps)
    path = compete(word, choice)
    ratio = (3, 4) if qualifies(gaps, choice[0]) or coupled.covered(word) else coupled.RATIO
    if passes(word, score(word, path), ratio):
        return path
    return shells.exact(word)
