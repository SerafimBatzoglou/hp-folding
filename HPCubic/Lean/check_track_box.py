"""Test the six contacts and all positions of the tag 123 evaluator."""
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic


def main():
    rng = Random(123)
    forced = 0
    lengths = set(range(2, 260, 2)) | {512, 1024, 4096}
    for key, word, table, price in cases():
        if key != 123:
            continue
        for keep in (times(word), *(stretch(word, rng) for _ in range(8))):
            sites, ss, tags, dummy = force(word, table, price, "cube", keep)
            u = sites[1]
            assert not dummy and tags == {0: ("back", u)} and ss == [0, u+6, u+8]
            assert u >= 2 and u % 2 == 0 and set(range(u, u+9)) <= set(keep)
            forced += 1
            lengths.add(u)
    assert forced
    samples = "".join(f"{u}\n" for u in sorted(lengths))
    lines = run("CheckTrackBox", samples)
    positions = contacts = 0
    for u, line in zip(sorted(lengths), lines, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        _, path = cyclic.track([-2, 0, u+6, u+8, u+10], "slabs", {0: ("back", u)}, 0, 0)
        assert pts == [(x-1, y-1, z) for x, y, z in path[2:-2]]
        assert len(pts) == len(set(pts)) == u+9
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        assert all(pts[t] == (i, i, 0) for i, t in enumerate([0, u+6, u+8]))
        def adjacent(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(adjacent(i, i+1) for i in range(u+8))
        # Enumerate every edge on the minimal set of guaranteed H times.
        keep = [0, *range(u, u+9)]
        hits = {(i, j) for i in keep for j in keep if i+1 < j and adjacent(i, j)}
        assert hits == {(0, u+1), (u, u+3), (u, u+5), (u+1, u+6), (u+2, u+7), (u+4, u+7)}
        positions += len(pts)
        contacts += len(hits)
    print("physical offers", forced, "Lean drawings", len(lines),
          "positions", positions, "contacts", contacts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
