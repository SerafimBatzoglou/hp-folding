"""Force adjacent Lean recipes and cut tracks through their join."""
from itertools import product
from random import Random

from check_row_edits import cases, force, measure, run


def stretch(word, rng):
    keep = [0]

    def gap(minimum):
        keep.append(keep[-1] + minimum + 2*rng.randrange(4))

    for a in word:
        if a == 0:
            keep.append(keep[-1]+2)
        elif a == 10:
            gap(4)
        else:
            c = a % 10
            if c in (1, 4, 5, 8):
                keep.append(keep[-1]+1)
            else:
                gap(3)
            count = rng.randint(2, 6) if a >= 13 else int(c in (3, 5, 7, 8))
            for _ in range(count):
                gap(2)
            if c in (1, 6, 7, 8):
                keep.append(keep[-1]+1)
            else:
                gap(3)
    return keep


def specimens():
    rng = Random(199500)
    tests, counts = {}, {}
    for case in cases():
        key = case[0]
        counts[key] = counts.get(key, 0) + 1
        if rng.randrange(counts[key]) == 0:
            tests[key] = case
    out = {}
    for line in run("CheckRowEdits"):
        name, *parts = line.split()
        key, anchor, bonus, direct, pad, *deleted = map(int, parts)
        name = {"ret": "return", "repeatTile": "repeat"}.get(name, name)
        _, word, table, price = tests[key]
        keep = stretch(word, rng)
        sites, markers, tags, extra = force(word, table, price, name, keep)
        dummy = {sites[-2]+2} if pad and sites[-1]-sites[-2] > 2 else set()
        assert extra == dummy
        assert markers == sorted([t for i, t in enumerate(sites) if i not in deleted] + list(dummy))
        credit = {sites[anchor]: bonus}
        if direct:
            credit[sites[-2]] = 1
        out[key] = keep, markers, tags, credit
    assert len(out) == 75
    return out


def join(left, right):
    a, x, p, q = left
    b, y, v, w = right
    k = a[-1]
    keep = a + [k+t for t in b[1:]]
    tags = p | {k+t: data for t, data in v.items()}
    credit = q | {k+t: n for t, n in w.items()}
    assert len(tags) == len(p)+len(v)
    # Give the intact pair ordinary guards. The clipped tests exclude
    # the first and last three edited positions from the bonus demand.
    ts = [-2, *x, *(k+t for t in y[1:]), keep[-1]+2]
    measure(keep, ts, tags, sum(credit.values()))
    total = 0
    positive = 0
    for i in range(len(x)):
        for j in range(1, len(y)+1):
            track = x[i:-1] + [k+t for t in y[:j]]
            demand = sum(credit.get(t, 0) for t in track[1:-3])
            measure(keep, track, tags, demand)
            positive += demand > 0
            total += 1
    return total, positive


def main():
    data = specimens()
    pairs = tracks = paid = 0
    for a, b in product(data, repeat=2):
        try:
            n, p = join(data[a], data[b])
        except Exception as exc:
            raise AssertionError((a, b, data[a], data[b])) from exc
        pairs += 1
        tracks += n
        paid += p
    print("ordered pairs", pairs, "clipped tracks", tracks, "positive demand", paid)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
