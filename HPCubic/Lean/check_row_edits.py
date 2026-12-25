"""Check the particular Lean marker edits and promised bonuses.

Force one offered route, compare all deletions and the dummy, and
measure each claimed anchor separately using the original cut score.
"""
from collections import Counter
from itertools import product
from types import FunctionType

from check_intervals import ALPHABET, row_bands, specials, tiles, times
from check_row_opt import run
import cyclic

SPECIAL = ("", "lead", "join", "delay", "pad", "long", "seven", "across", "spaced")


def cases():
    for line in run("CheckIntervals"):
        l, h, key, price, regular, *masks = map(int, line.split())
        if not regular:
            continue
        choices = [[a for a in ALPHABET if m >> (0 if a == 10 else a) & 1] for m in masks]
        for word in product(*choices):
            yield key, word, row_bands.TABLES[2*l+h], price
    for table in row_bands.TABLES:
        for word, u, kind in specials():
            yield SPECIAL.index(kind), word, table, table[u]


def force(word, table, price, route, keep=None):
    if keep is None:
        keep = times(word)
    ranks, _ = tiles.row(keep, 0)
    sites = [keep[i] for i in ranks]
    offers = []

    def inspect(it):
        offers[:] = it
        return max(offers)

    def fixed(codes, *args):
        if args[2] != sites:
            return 0, []  # The opposite parity receives no edits.
        f = tiles.optimize
        replay = FunctionType(f.__code__, dict(f.__globals__, max=inspect), argdefs=f.__defaults__)
        replay(codes, *args)
        assert any(g >= price and t == route and n == len(word)
                   for g, n, t in offers), (word, route, price, offers)
        return price, [(0, len(word), route)]

    f = tiles.plan
    plan = FunctionType(f.__code__, dict(f.__globals__, optimize=fixed), argdefs=f.__defaults__)
    markers, tags, extra, amount = plan(keep, notched="bridge", reprice=table)
    assert amount == price
    return sites, [a for a in markers if a % 2 == 0], tags, extra


def bonus(t, tags):
    # With a single pair of opposite colors the best cut selects both.
    weight, _, _ = cyclic.cut([t, t+1], {t: tags[t]}, set())
    return (weight-6)//2


def draw(word, markers, tags, required):
    # One neutral guard on each side. Count only contacts with both
    # ends among the original retained timestamps of this block.
    ts = [markers[0]-2, *markers, markers[-1]+2]
    measure(times(word), ts, tags, required)


def measure(keep, ts, tags, required):
    _, path = cyclic.track(ts, "slabs", tags, 0, 0)
    assert len(path) == ts[-1]-ts[0]+1 and len(set(path)) == len(path)
    assert all(sum(abs(x-y) for x, y in zip(a, b)) == 1 for a, b in zip(path, path[1:]))
    assert all(path[t-ts[0]] == (j, j, 0) for j, t in enumerate(ts))
    # Canonical side and boundary clearance needed by both orientations.
    top = len(ts)-1
    for x, y, z in path:
        assert x <= y and z <= 0, (ts, tags, (x, y, z))
        assert y > 0 or x == y == 0, (ts, tags, (x, y, z))
        assert x < top or x == y == top, (ts, tags, (x, y, z))
    seen, score = {}, 0
    for t in keep:
        if not ts[0] <= t <= ts[-1]:
            continue
        x, y, z = path[t-ts[0]]
        for p in ((x-1, y, z), (x+1, y, z), (x, y-1, z), (x, y+1, z),
                  (x, y, z-1), (x, y, z+1)):
            score += p in seen and seen[p] + 1 < t
        seen[x, y, z] = t
    assert score >= required, (keep, ts, tags, score, required)


def check(case, recipe):
    key, word, table, price = case
    route, anchor, gross, direct, pad, deleted = recipe
    sites, markers, tags, extra = force(word, table, price, route)
    wanted = {sites[-2]+2} if pad and sites[-1]-sites[-2] > 2 else set()
    assert extra == wanted, (key, word, wanted, extra)
    actual = sorted([t for i, t in enumerate(sites) if i not in deleted] + list(wanted))
    assert markers == actual, (key, word, actual, markers)
    t = sites[anchor]
    assert t in tags and bonus(t, tags) >= gross, (key, word, t, tags, gross)
    if direct:
        assert tags[sites[-2]][0] == "direct" and bonus(sites[-2], tags) == 1
    draw(word, markers, tags, gross+direct)
    return len(deleted), len(extra), direct


def main():
    recipes = {}
    for line in run("CheckRowEdits"):
        name, *parts = line.split()
        key, anchor, gross, direct, pad, *deleted = map(int, parts)
        name = {"ret": "return", "repeatTile": "repeat"}.get(name, name)
        assert key not in recipes
        recipes[key] = name, anchor, gross, direct, pad, deleted
    seen = Counter()
    totals = [0, 0, 0]
    for case in cases():
        k = case[0]
        counts = check(case, recipes[k])
        for i, v in enumerate(counts):
            totals[i] += v
        seen[k] += 1
    assert len(seen) == len(recipes) == 75 and seen.total() == 30292
    print("rules", len(seen), "tests", seen.total(), "deletions, dummies, extra directs", totals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
