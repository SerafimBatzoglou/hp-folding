"""Independent source data for checking serialized moves without their generator."""

from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]


def make(geometry, target):
    rows = [list(map(int, s.split())) for s in geometry.read_text().splitlines()[:175]]
    indices = [a[0] for a in rows]
    credit = {}
    lines = (ROOT / "endpoint_credits.txt").read_text().splitlines()
    for line in lines[1:]:
        j, m, i, *val = map(int, line.split())
        credit[j, m, i] = val
    assert len(credit) == int(lines[0]) == 47658
    with target.open("w") as out:
        for j, (a, k, count, *masks) in enumerate(rows[:113]):
            assert a == j and count == len(masks)
            entries = []
            for mask in masks:
                m = int(f"{mask:0{k-1}b}"[::-1], 2)
                d = 0
                offers = []
                for i in range(k-1):
                    if (m >> i) & 1:
                        cost = credit[j, m, i]
                        d += 6 << (12*i)
                        for t, c in enumerate(cost):
                            if c:
                                d += (c + (1 if t else 2)) << (12*i+3*(1+t))
                    else:
                        cost = (0, 0, 0)
                        d += 1 << (12*i)
                    offers.extend(cost)
                entries.append((d, mask, offers))
            for _, mask, fees in sorted(entries):
                print(mask, *fees, file=out)
        paths = json.loads((ROOT / "crossing_paths.json").read_text())
        assert len(paths) == 44
        for p, abc, sites, arcs in paths:
            assert len(arcs)+1 == len(sites)
            v = int("".join("1" if a is not None else "0" for a in arcs), 2)
            print(p, *(indices.index(i) for i in abc), len(arcs), v, file=out)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    make(Path(sys.argv[1]), Path(sys.argv[2]))
