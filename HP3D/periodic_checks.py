"""A finite prefix identity and an independent cyclic upper certificate."""

from random import Random

import lookahead
import lookahead_checks
import periodic
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def read():
    lines = iter(lookahead_checks.geometry().splitlines())
    n = int(next(lines))
    rows = []
    for j in range(n):
        k, w, count, *masks = map(int, next(lines).split())
        assert count == len(masks)
        rows.append((k, {tuple((m >> a) & 1 for a in range(k-1)) for m in masks}))
    credit = [[list(map(int, next(lines).split())) for _ in range(n)] for _ in (0, 1)]
    assert next(lines, None) is None
    return rows, credit


def identity(pattern, rows, credit, short):
    # End-indexed recurrence. Only exact endpoints are used for extension.
    flags = pattern*7
    dp = [{(0, 0): 0}]
    prefix = [0]
    for t in range(1, 162):
        entry = {}
        for j, (k, words) in enumerate(rows):
            if t < k or flags[t-k:t-1] not in words:
                continue
            for (phase, i), v in dp[t-k].items():
                b = credit[phase][j][i]
                if b >= 0:
                    key = 1-phase, j
                    value = v+3*b-8*k
                    if key not in entry or entry[key] < value:
                        entry[key] = value
        dp.append(entry)
        prefix.append(max([prefix[-1], *entry.values()]))
    assert max(k for k, words in rows) == 24 and len(pattern) == 29
    for t in range(109, 133):
        assert {key: val+17 for key, val in dp[t].items()} == dp[t+29]
    assert prefix[132]+17 == prefix[161]
    observed = prefix[1::29]
    assert observed == [0, *short, 52, 69, 86]
    for n, m in enumerate(observed):
        assert lookahead.plan(pattern*n)[1] == m
    print('Base maxima', observed, 'window states', sum(map(len, dp[109:133])), flush=True)


def potential(pattern, rows, credit):
    # All possible row-end states modulo the period, even unreachable ones.
    graph = {}
    for t in range(29):
        incoming, choices = [], []
        for j, (k, words) in enumerate(rows):
            if tuple(pattern[(t-k+a) % 29] for a in range(k-1)) in words:
                incoming.append(j)
            if tuple(pattern[(t+a) % 29] for a in range(k-1)) in words:
                choices.append((j, k))
        for p in (0, 1):
            for i in incoming:
                graph[t, p, i] = [(((t+k) % 29, 1-p, j), 29*(3*b-8*k)-17*k)
                                  for j, k in choices if (b := credit[p][j][i]) >= 0]
    v = dict.fromkeys(graph, 0)
    for _ in range(24):
        v = {u: max([0]+[g+v[w] for w, g in edges]) for u, edges in graph.items()}
    assert all(v[u] >= g+v[w] for u, edges in graph.items() for w, g in edges)
    assert min(v.values()) == 0
    print('Cyclic certificate', len(v), 'states', sum(map(len, graph.values())),
          'edges, start', v[0, 0, 0], 'maximum', max(v.values()), flush=True)


def walks():
    rng = Random(8329)
    for n, longs in ((633, 6), (159, 7), (91, 8), (21, 16)):
        gaps = []
        positive = [rng.choice([2, 3, 12, 93]) for _ in range(longs*n)]+[1]*((16-longs)*n)
        rng.shuffle(positive)
        for j in range(n):
            gaps.extend([0]*13+positive[16*j:16*(j+1)])
        for gs in (gaps, gaps[::-1]):
            assert lookahead.plan(gs)[1] == 17*n+1
            word = 'PPP'+'H'+''.join('P'*k+'H' for k in gs)+'P'
            assert periodic.sixteen(word) and periodic.sufficient(word)
            s = audit(word, periodic.construct(word))
            assert 4*s >= 3*((20*(29*n+1)-8-32*n-3*(1+longs)*n)//4)
            print('Walk', n, longs, s, flush=True)


if __name__ == '__main__':
    rows, credit = read()
    pattern = (0,)*13+(1,)*16
    for bits, short in ((pattern, (16, 33)), (pattern[::-1], (15, 32))):
        identity(bits, rows, credit, short)
        potential(bits, rows, credit)
    walks()
