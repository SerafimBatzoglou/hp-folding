"""Adversarial finite tests for EXCURSION_PROOF.md.

Deduplicate cuts by their action on ordered triples. Each row may
use a different matching and any of the three alignments. In
particular there is no fixed boundary or common list of bystanders.
"""
from itertools import permutations, product

from turn_windows import windows


def moves(n):
    edges = set()
    turns = set()
    for offset in (-1, 0, 1):
        for bonds in windows(n, offset):
            through = {}
            for (s, i), (t, j) in bonds:
                if min(i, j) < 0 or max(i, j) >= n:
                    continue
                if s == t:
                    turns.update(((i, j), (j, i)))
                else:
                    through[i] = j
            for source in permutations(through, 3):
                edges.add((source, tuple(through[i] for i in source)))
    return edges, turns


def runs(n, depth):
    edges, turns = moves(n)
    # The opening turn concerns only the second and third visits.
    live = {row for row in permutations(range(n), 3) if row[1:] in turns}
    assert any(abs(a-b) > 1 for a, b, _ in live)
    next_row = {row: set() for row in permutations(range(n), 3)}
    for x, y in edges:
        next_row[x].add(y)
    paths = {(row, row, False) for row in live}
    accepted = rejected = 0
    for _ in range(depth):
        # Retain the starting row, all orientations and a flag for any
        # intermediate miss. Test contiguity only after the closing turn.
        marked = set()
        for init, row, bad in paths:
            a, b, c = row
            sign = init[2] - init[1]
            miss = bad or b-a != sign or c-b != sign
            marked.add((init, row, miss))
            if row[:2] in turns:
                assert not miss
                accepted += 1
            else:
                rejected += 1
        paths = {(init, end, bad) for init, curr, bad in marked
                 for end in next_row[curr]}
    assert rejected and accepted
    print(f"{len(edges)} distinct three-through moves, "
          f"{accepted} closing states, {rejected} missing a closing turn")


def relaxed():
    # With order alone, the opening and closing turns and unit
    # displacements allow a gap in the first row.
    x, y = (0, 3, 4), (1, 2, 3)
    assert x[2]-x[1] == y[1]-y[0] == 1 and x[1]-x[0] == 3
    assert all(abs(i-j) <= 1 for i, j in zip(x, y))
    assert (x, y) not in moves(5)[0]
    # If the first and third positions may coincide, the two turns
    # do not force a triple even at a single section.
    assert all(abs(a-b) == 1 for a, b in ((0, 1), (1, 0)))


def block_cuts(n):
    intervals = [(i, i+w-1) for w in (1, 3) for i in range(n-w+1)]
    # Arbitrary disjoint intervals and one arbitrary through per
    # block. Check all possible displacements modulo common shift.
    rows = {}
    for a, b in product(intervals, repeat=2):
        if max(a[0], b[0]) <= min(a[1], b[1]):
            continue
        for i in range(a[0], a[1]+1):
            for j in range(b[0], b[1]+1):
                rows.setdefault(j-i, []).append((a, b))
    count = 0
    for placements in rows.values():
        for (a, b), (c, d) in product(placements, repeat=2):
            assert (a[1] < b[0]) == (c[1] < d[0])
            count += 1
    print(f"{count} ordered pairs of block placements")


if __name__ == "__main__":
    runs(9, 12)
    relaxed()
    block_cuts(9)
