"""Read EmitPackets output, independently parse binary words and recover the requests."""
import sys
from itertools import product


def gates(word):
    assert word.startswith("PHHH") and word.endswith("HHHP")
    runs = word[1:-1].split("PPP")
    assert runs[0] == runs[-1] == "HHH"
    count = 0
    out = []
    for run in runs[1:]:
        if run == "HHH":
            out.append(count)
            count = 0
        else:
            assert run == "HH"
            count += 1
    return out


def recover(ds):
    # Read to the next one, verify the two later passes, then look for an exit.
    widths = []
    hits = []
    start = 0
    while True:
        turn = ds.index(1, start)
        inside = ds[start:turn]
        assert set(inside) <= {0, 2}
        second = turn + 1 + len(inside)
        end = second + 1 + len(inside)
        assert ds[turn + 1:second] == inside[::-1]
        assert ds[second] == 1
        assert ds[second + 1:end] == inside
        widths.extend(inside)
        hits.extend([False] * len(inside))
        if end == len(ds):
            return widths, hits
        assert ds[end] == 2
        widths.append(2)
        hits.append(True)
        start = end + 1


def check(w, m, a, b, c, ab, bc, ac):
    period = [0, 0, 2, 0] + [2] * (6 * w)
    widths, hits = recover(gates(ac))
    assert widths == period * m
    left, right = gates(ab), gates(bc)
    for seq in (left, right):
        assert set(seq) <= {0, 2, 4}
        assert [min(q, 2) for q in seq] == widths
    for q, r, hit in zip(left, right, hits, strict=True):
        assert (q == 4) + (r == 4) == hit
    for i in range(w * m):
        k = (i // w) * len(period) + 4 + (i % w) * 6
        x, y, z = ((seed >> i) & 1 for seed in (a, b, c))
        assert {t for t in range(6) if left[k+t] == 4} == {x, 2+y}
        assert {t for t in range(6) if right[k+t] == 4} == {3-y, 4+z}
        assert {t for t in range(6) if hits[k+t]} == {x, 2, 3, 4+z}
    return len(widths), sum(hits)


def main():
    if not __debug__:
        raise RuntimeError("Run this audit with assertions enabled")
    wanted = {(w, m, *seeds) for w, m in [(1, 1), (1, 3), (2, 2), (3, 1)]
              for seeds in product(range(2 ** (w*m)), repeat=3)}
    count = levels = events = 0
    for line in sys.stdin:
        fields = line.split()
        key = tuple(map(int, fields[:5]))
        wanted.remove(key)
        n, h = check(*key, *fields[5:])
        count += 1
        levels += n
        events += h
    assert not wanted
    print(count, "name triples,", levels, "logical gates,", events, "supply events")


if __name__ == "__main__":
    main()
