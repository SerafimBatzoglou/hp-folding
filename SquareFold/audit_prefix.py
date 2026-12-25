"""S101. Independent interval and leaf replays, physical walks and ratios."""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
from subprocess import check_output

from check_universal import verify_walk
from sublist import sublist


def compare(rng):
    sample = ["".join(w) for n in range(5, 15) for w in product("01", repeat=n)]
    for n in range(15, 65):
        for _ in range(12):
            sample.append("".join(rng.choices("01", k=n)))
        sample.extend(["0" * n, ("01" * n)[:n], ("00011" * n)[:n]])
    data = "\n".join(sample) + "\n"

    def values(program):
        return check_output([".scratch/" + program, "probe"], input=data, text=True).splitlines()

    direct, fast = values("replay_prefix"), values("prefix")
    assert len(direct) == len(fast) == len(sample)
    for w, a, b in zip(sample, direct, fast):
        assert a == b, (w, a, b)
    print("interval comparisons", len(sample), flush=True)


def walk(gaps, rng):
    # Ensure the final gap has space for padding. Keep a plain reading,
    # then reverse an expanded realization with extra H's in old P slots.
    places = [i + 1 for i, x in enumerate(gaps) if x in "034"]
    assert places
    m = len(gaps) // 2
    for trial in (0, 1):
        cut = rng.choice(places)
        codes = gaps[cut:] + gaps[:cut]
        lengths = [int(x) or 2 for x in codes]
        if codes[-1] == "0":
            lengths[-1] = 4
        if trial:
            for i, x in enumerate(codes):
                if x in "034":
                    lengths[i] += 2 * rng.randint(1, 4)
        padded = "".join("H" + "P" * (d - 1) for d in lengths)
        pad = 2 + trial
        assert padded.endswith("P" * pad)
        w = padded[:-pad]
        assert w[::2].count("H") == w[1::2].count("H") == m
        if trial:
            w = "".join("H" if rng.randrange(12) == 0 else x for x in w[::-1])
        score = verify_walk(w, sublist(w))
        assert 8 * score >= 6 * m + 6, (gaps, w, score)


def verify_files(starts, counts, rng):
    wanted, got = Counter(), defaultdict(list)
    rows, data = [], ""
    for start in starts:
        base = ".scratch/prefix" + str(start)
        depths = []
        for line in Path(base + ".out").read_text().splitlines():
            name, *parts = line.split()
            v = tuple(map(int, parts))
            if name == "depth":
                depths.append(v)
                continue
            assert name == "result"
            m, target, probes, closed, words, nodes, roots, seen, z, c, errors = v
            assert target == (6 * m + 13) // 8 and not errors
            assert all(i == m and 16 <= k < 2*m and k % 2 == 0 and u >= t
                       for i, k, u, t in depths)
            assert probes == sum(d[2] for d in depths)
            assert closed == sum(d[3] for d in depths)
            depths = []
            assert seen == 2 * (z + c) - roots and nodes >= words >= 0
            wanted[m, "Z"], wanted[m, "C"] = z, c
            rows.append(v)
        assert not depths
        data += Path(base + ".leaves").read_text()
    assert [v[0] for v in rows] == list(counts)
    for line in data.splitlines():
        kind, word = line.split()
        got[len(word) // 2, kind].append(word)
    assert +wanted == {key: len(items) for key, items in got.items()}
    print("totals from probes through errors", *(sum(v) for v in list(zip(*rows))[2:]), flush=True)
    result = check_output([".scratch/replay_prefix"], input=data, text=True).strip()
    z, c = (sum(len(v) for (_, t), v in got.items() if t == kind) for kind in "ZC")
    assert result == f"rechecked {c} paths and {z} slides"
    print(result, flush=True)
    tested = 0
    for key in sorted(got):
        group = got[key]
        for word in rng.sample(group, min(24, len(group))):
            walk(word, rng)
            tested += 2
    print("physical walks", tested, flush=True)


def ratios():
    # U >= 107 follows by the 9/26 comparison alone.
    assert (9*104 - 35*26)*107 >= 26*104
    exceptions = []
    for U in range(47, 107):
        v = max(18, (9*U - 1)//26)
        assert 3*v >= U
        if 104*v < 35*U:
            assert 104*v >= 35*(U-1)
            exceptions.append(U)
    assert exceptions == list(range(54, 79, 3)), exceptions
    print("possible exceptions to 35/104", *exceptions)


if __name__ == "__main__":
    rng = Random(101763)
    ratios()
    compare(rng)
    verify_files((17, 22, 23), range(17, 24), rng)
