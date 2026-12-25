"""Independent small cases for the application of Mix.from_first in Power.amplify."""
from itertools import product
from random import Random


def trace(rot, start, path):
    stops, reverse = [start], []
    for i in path:
        x, j = rot[stops[-1], i]
        stops.append(x)
        reverse.append(j)
    return stops, reverse


def trial(rng, t, mode):
    v, d, s = 4, 3, 3
    ports = list(product(range(v), range(d)))
    rng.shuffle(ports)
    # Two fixed points and an arbitrary pairing, with port renumbering.
    rot = dict(zip(ports, ports))
    for i in range(2, len(ports), 2):
        a, b = ports[i:i+2]
        rot[a], rot[b] = b, a
    assert all(rot[rot[e]] == e for e in ports)
    truth = [rng.randrange(s) for _ in range(v)]
    tests = {e: rng.getrandbits(s*s) for e in ports}
    if mode == 0:
        for e in ports:
            tests[e] |= 1 << (s*truth[e[0]]+truth[rot[e][0]])
    elif mode == 1:
        tests = dict.fromkeys(ports, 0)

    def fails(e, i, j):
        return not (tests[e] >> (s*i+j)) & 1

    short = [path for n in range(t) for path in product(range(d), repeat=n)]
    report = {}
    for x in range(v):
        for path in short:
            stops, rev = trace(rot, x, path)
            other = stops[-1]
            assert trace(rot, other, rev[::-1]) == (stops[::-1], list(path[::-1]))
            report[x, path] = truth[other] if mode == 0 else rng.randrange(s)
    votes = [[0]*s for _ in range(v)]
    for x in range(v):
        for path in short:
            stops, rev = trace(rot, x, path)
            votes[x][report[stops[-1], tuple(rev[::-1])]] += d**(t-1-len(path))
    assert all(sum(row) == t*d**(t-1) for row in votes)
    label = [row.index(max(row)) for row in votes]
    pop = [max(row) for row in votes]
    bad = {e for e in ports if fails(e, label[e[0]], label[rot[e][0]])}
    if mode == 0:
        assert truth == label and not bad
    predicted = d*sum(pop[e[0]]*pop[rot[e][0]] for e in bad)
    mass = rejected = 0
    for x in range(v):
        for path in product(range(d), repeat=2*t):
            stops, rev = trace(rot, x, path)
            z = sum(e in bad for e in zip(stops, path))
            for h in range(1, 2*t):
                y, reject = 0, False
                for a in range(max(0, h-t), min(h, t)):
                    e = stops[a], path[a]
                    i = report[x, path[:a]]
                    j = report[stops[h], tuple(rev[a+1:h][::-1])]
                    reject |= fails(e, i, j)
                    y += e in bad and i == label[e[0]] and j == label[rot[e][0]]
                assert 0 <= y <= z and (not y or reject)
                rejected += reject
                mass += y
    assert predicted == mass
    assert mass*s*s >= len(bad)*t*t*d**(2*t-1)
    if mode == 0:
        assert rejected == 0
    if mode == 1:
        assert rejected == v*d**(2*t)*(2*t-1)
    return v*d**(2*t)*(2*t-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    rng = Random(638)
    n = sum(trial(rng, t, rep % 4) for t in (1, 2, 3) for rep in range(24))
    print("72 marked graphs and report systems,", n, "padded samples")
