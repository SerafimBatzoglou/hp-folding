"""Independent scan, extreme-point witnesses, exact LP checks and physical examples."""
from collections import Counter, deque
from itertools import product
from math import gcd
from pathlib import Path

import coupled_profile as profile
from contract import scan
from release_checks import read

if not __debug__:
    raise RuntimeError('Use assertions')


def observations(gs):
    """Recover the arcs from actual finite words via alternating components."""
    labels = [[i, 0, 0] for i in gs]
    for k, reverse in enumerate((False, True), 1):
        uncovered, _, owners, _ = read(gs, reverse)
        assert uncovered == scan(gs, reverse)
        for zero, long in owners.items():
            labels[zero][k] = long-zero
            labels[long][k] = zero-long
    return list(map(tuple, labels))


def totals(states):
    """Counts from marked vertex sets. Use a cyclic list here."""
    n = len(states)
    positives = {i for i, (x, _, _) in enumerate(states) if x}
    longs = {i for i, (x, _, _) in enumerate(states) if x == 2}
    def advance(indices, step):
        return {(i+step) % n for i in indices}
    r = len(positives-advance(positives, 1))
    unmatched, pairs, after, groups, singles = [], [], [], [], []
    for k, step in ((1, 1), (2, -1)):
        matched = {i for i, a in enumerate(states) if a[k]}
        active = positives | matched
        d = longs-matched
        unmatched.append(len(d))
        pairs.append(len(advance(d, step) & d))
        after.append(len(advance(d, step) & (longs & matched)))
        first = active-advance(active, step)
        groups.append(len(first))
        singles.append(len(first & (positives-longs)))
    assert unmatched[0] == unmatched[1]
    return (n, len(positives), r, unmatched[0], len(longs)-unmatched[0],
            sum(pairs), pairs[0]-pairs[1], sum(after), sum(groups), sum(singles))


def simple_cycles(adj):
    def visit(vertices):
        for nxt in adj[vertices[-1]]:
            if nxt == vertices[0]:
                yield vertices
            elif nxt > vertices[0] and nxt not in vertices:
                yield from visit(vertices+[nxt])
    for start in sorted(adj):
        yield from visit([start])


def path(adj, a, b):
    queue = deque([[a]])
    while queue:
        seq = queue.popleft()
        if seq[-1] == b:
            return seq
        for node in adj[seq[-1]]:
            if node not in seq:
                queue.append(seq+[node])
    raise AssertionError((a, b))


def graph():
    extremes = profile.audit()
    # The two surrounding singles eliminate boundary assignments.
    observed = set()
    for n in range(9):
        for word in product((0, 1, 2), repeat=n):
            labels = observations((1,)+word+(1,))
            observed.update(zip(labels, labels[1:]))
    nodes, arcs = profile.edges()
    assert observed == set(arcs)
    adj = {v: sorted(j for i, j in observed if i == v) for v in nodes}
    one = (1, 0, 0)
    possible = set()
    witnesses = {}
    sizes = Counter()
    for cycle in simple_cycles(adj):
        sizes[len(cycle)] += 1
        value = totals(cycle)
        ray = tuple(x//gcd(*value) for x in value)
        possible.add(ray)
        assert all(profile.dot(value, row) >= 0 for row in profile.inequalities())
        # Verify that an actual finite list realizes the cycle repeatedly.
        begin = path(adj, one, cycle[0])[:-1]
        end = path(adj, cycle[0], one)
        for power in (1, 2, 11):
            seq = begin+cycle*power+end
            gs = [v[0] for v in seq]
            assert seq == observations(gs)
            assert totals(seq) == tuple(power*x+y for x, y in zip(value, totals(begin+end)))
        if ray in extremes:
            witnesses.setdefault(ray, gs)
    assert extremes <= possible
    assert len(extremes) == 20 and len(profile.reduce_rows(extremes)[0]) == 10
    print('Cycles, distinct profiles, extreme witnesses', sum(sizes.values()), len(possible),
          len(extremes), flush=True)
    print('Extreme rays', *sorted(extremes), sep='\n', flush=True)
    return witnesses


def boundary():
    stats = Counter()
    for n in range(1, 11):
        for word in product((0, 1, 2), repeat=n):
            # Leave the ends unpadded for the finite incidence bounds.
            d = [scan(word, reverse) for reverse in (False, True)]
            v = word.count(2)-len(d[0])
            changes, a, merges = [], [], []
            common = {j for j in range(1, n-1) if not word[j] and word[j-1] and word[j+1]}
            for rev, step in enumerate((1, -1)):
                hits = {i+step for i in d[rev] if 0 <= i+step < n}
                changes.append(len(hits & d[rev]))
                a.append(sum(word[i] == 2 for i in hits-d[rev]))
                used = read(word, rev)[1]
                common.intersection_update(used)
                merges.append(sum(1 for i in used if i-1 not in used))
            groups = sum(1 for i, x in enumerate(word) if x and (not i or not word[i-1]))
            delta = abs(changes[0]-changes[1])
            cost = sum(a)+delta
            assert cost <= v+len(common) <= min(2*v, v+groups-max(merges))
            stats['lists'] += 1
            stats['unequal'] += bool(delta)
            stats['tight and unequal'] += bool(delta and cost == 2*v)
    print('Endpoint audit', stats, flush=True)


def walks(witnesses):
    from random import Random
    from fold import score
    from walk_checks import audit
    import coupled
    import octahedral
    rng = Random(9702)
    cases = ['', 'P'*170, 'PPH', 'HH', 'HPH', 'PHP'*3]
    for gs in witnesses.values():
        assert len(gs) < 153
        body = ''.join('P'*(k if k < 2 else rng.randint(2, 43))+'H' for k in gs)
        word = 'PPH'+body+'PPP'
        cases.extend((word, word[::-1]))
    for word in cases:
        path = coupled.solve(word)
        assert audit(word, path) == score(word, path)
    print('Physical audit', len(cases), 'paths', sum(map(len, cases)), 'sites', flush=True)
    gs = ([1, 2, 2, 2, 2, 1]+[0]*9)*30
    word = 'H'+''.join('P'*i+'H' for i in gs)
    path = coupled.solve(word)
    value = audit(word, path)
    assert value == score(word, path)
    assert 4*value >= 3*octahedral.upper(word)
    print('Longer audit', word.count('H'), value, octahedral.upper(word), flush=True)


def dual(which='both'):
    import coupled
    import forced_ratio
    import forced_replay
    spec = ('coupled_dual.txt', 74065, ((710, 274, 82), (736, 350, 109),
                                       (704, 243, 192), (712, 272, 112)))
    assert spec[1]*coupled.RATIO[1] == 100000*coupled.RATIO[0]
    assert which in ('ratio', 'replay', 'both')
    if which != 'replay':
        first = forced_ratio.check(strips=spec, consistency=True, coupled=True)
        assert first > 0
    if which != 'ratio':
        second = forced_replay.check(strips=spec, consistency=True, coupled=True)
        assert second > 0
    if which == 'both':
        assert first == second
    usage = Counter()
    for line in Path(__file__).with_name(spec[0]).read_text().splitlines():
        usage.update({int(token.split(':')[0]) for token in line.split()[1:]})
    print('Added forms', usage[526], usage[527], flush=True)


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        result = graph()
        boundary()
        walks(result)
    elif sys.argv[1] == '--dual':
        dual(*sys.argv[2:])
    else:
        raise SystemExit('Use no options or --dual [ratio|replay|both]')
