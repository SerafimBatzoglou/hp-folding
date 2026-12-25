"""Independently recover the occupied lanes of the three signed words.

Use the manuscript's per-unit signs. Compare with the integer intervals
in the Lean Partition proof, covering both donors and every test seam.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from finite import plan, word_schedule
from seven import signed


def trace(commands, strand):
    moves = []
    for i, direction, phase in word_schedule("".join(row[strand] for row in commands)):
        lane = signed(commands[i//36], (i//6) % 6).index((strand, phase))
        moves.append((i, lane, direction))
    return moves


def verify(moves, owner):
    occupied = set()
    turns = 0
    assert moves[0] == (0, 2+owner, 1) and moves[-1] == (214, 2+owner, 1)
    for i, v, _ in moves:
        assert (i, v) not in occupied
        occupied.add((i, v))
    for (i, v, d), (k, z, e) in zip(moves, moves[1:]):
        if d == e:
            assert i+2*d == k and v == z
        else:
            assert i == k and abs(v-z) == 1
            turns += 1
    return occupied, turns


def main():
    total = turns = seams = 0
    cases = []
    for bits in product(range(2), repeat=3):
        roles = plan(*bits)
        paths = [trace(roles, side) for side in range(3)]
        used = {}
        for side, path in enumerate(paths):
            keys, switches = verify(path, side)
            turns += switches
            for key in keys:
                assert key not in used
                used[key] = side
        for i in range(0, 216, 2):
            test = roles[i//36]
            for v in range(7):
                owner = 0 if v < 3 else 1 if v == 3 else 2
                if 6 <= i % 36 < 18:
                    if (test[0] == 'D' and v in (1, 2)) or (test[2] == 'D' and v in (4, 5)):
                        owner = 1
                assert used[i, v] == owner
        assert len(used) == 7*108
        total += len(used)
        cases.append(paths)
    for first, second in product(cases, repeat=2):
        for left, right in zip(first, second):
            i, v, d = left[-1]
            j, w, e = right[0]
            assert d == e == 1 and j+216 == i+2 and v == w
            seams += 1
    print(f"{total} distinct visit keys across 8 triples, {turns} turns, {seams} seams")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
