"""Recover the Y-return saving and compare each cut with the archived planner."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inserts import rows
from marked_inserts import plans
from matched_edges import label, bonus, terminal


def audit(word, p, stats):
    X, Y, gaps = rows(word, p)
    if not X or not Y:
        return
    stats['readings'] += 1
    sites = {i for i, c in enumerate(word) if c == 'H'}
    units = sorted(X+Y)
    n = len(word)+4+len(word)%2
    tags = {g: label(g, sites, sites, 1 if g in X else -1) for g in units}
    marked = {g for g in Y if any(y+1 in sites for y in g)}
    q = sum(y+1 in sites for g in Y for y in g)
    g = sum(len(z) == 2 and all(y+1 in sites for y in z) for z in Y)
    assert len(marked) == q-g
    successor = {left: right for left, right in zip(Y, Y[1:]+Y[:1], strict=True)}
    P = sum(bool(gaps[h]) for h in Y)
    Q = sum(bool(gaps[h]) for h in X)
    penalty = 0
    events = set()
    planner = iter(plans(word, p))
    for k in range(len(units)):
        order = units[k:]+units[:k]
        left = [z for z in order[:len(Y)] if z in X]
        right = [z for z in reversed(order[len(Y):]) if z in Y]
        base = list(zip(left, right, strict=True))
        blocks = []
        if order[-1] in X and order[0] in Y:
            blocks.append((-1, order[-1], order[0]))
        total = 0
        for i, (s, t) in enumerate(base):
            dist = (t[0]-s[0])%n
            if dist <= 2*(len(s)+len(t)-2):
                assert i+1 == len(base)
                total += terminal(tags[s], tags[t])-2*(dist == 1)
            else:
                total += 2 + len(s)*len(t)
                total -= 2*((s[0]-t[0] == 1)+(t[-1]-s[-1] == 1))
                if i:
                    total += bonus(tags[s], tags[t])
                else:
                    total += 2*int(s[0]-1 in sites and t[0]+1 in sites
                                   and s[0]-t[0] not in (1, 3))
            if (s, t) != (order[len(Y)-1], order[len(Y)]):
                blocks.append((i, s, t))
        active = 0
        for i, s, t in blocks:
            assert (s, t) not in events
            events.add((s, t))
            length = min(len(gaps[s]), len(gaps[t]))
            if not length:
                continue
            active += 1
            stats['positive blocks'] += 1
            stats['moved'] += i == -1
            if i+1 < len(base):
                assert base[i+1][1] == successor[t] != t
            else:
                stats['no return'] += 1
            debit = successor[t] in marked and successor[t] != t
            penalty += debit
            stats['restored'] += not debit
            total += 2*length-debit
        if base or active:
            direct = next(planner)[0]
            stats['plans'] += 1
            assert total <= 2*max(2, direct)+1, (word, p, k, base, blocks, total, direct)
    assert next(planner, None) is None
    assert len(events) == len(X)*len(Y)
    assert penalty <= Q*min(P, q-g)
    stats['strict bound'] += Q*min(P, q-g) < P*Q
    stats['readings with a debit'] += int(penalty > 0)


if __name__ == '__main__':
    assert __debug__
    stats = Counter()
    for size in range(13):
        for i in range(2**size):
            w = ''.join('H' if (i >> z) & 1 else 'P' for z in range(size))
            for p in (0, 1):
                audit(w, p, stats)
    rng = Random(93)
    for _ in range(600):
        w = ''.join(rng.choice("HP") for _ in range(rng.randrange(40, 181)))
        for p in (0, 1):
            audit(w, p, stats)
            audit(w[::-1], p, stats)
    print(dict(stats))
