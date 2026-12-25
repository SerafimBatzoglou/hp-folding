"""Independent extremum check on complete finite stacks including both P arms."""
from collections import defaultdict
from itertools import product


def check(gaps):
    # Include all lanes and both parities even where a triangle might be absent.
    a = {-1: -gaps[0], 0: 0}
    for i, delta in enumerate(gaps[1:]):
        a[i + 1] = a[i] + delta
    n = len(gaps) - 1
    assert n >= 2 and n % 2 == 0
    line = defaultdict(set)
    ends = [set(), set()]
    for i, u, v in product(range(n), range(-2, 3), range(7)):
        y = 5 * (u + i // 2) - i - 1
        for x in range(a[i-1], a[i+1]+1):
            for t in [y] + ([y-1] if x < a[i] else [y+1] if x > a[i] else []):
                assert x not in line[t, v]
                line[t, v].add(x)
        if i < 2 or i >= n - 2:
            if i % 2 == 0 and v not in (2, 3, 4):
                continue
            for side, hit, x, t in [(0, i < 2, a[i-1], y-1),
                                    (1, i >= n-2, a[i+1], y+1)]:
                if hit:
                    assert (t, v) not in ends[side]
                    ends[side].add((t, v))
    for side, take in enumerate((min, max)):
        assert len(ends[side]) == 50
        for t, v in ends[side]:
            x = take(line[t, v])
            parity = (t - side * 2 - 3 * (n // 2 - 1) * side + 2) % 5
            assert parity in (0, 4)
            assert x == a[(n if side else 0) + int(parity == 4) - 1]
    # Moving the first odd tip up by one would send a ray through the even visit.
    assert min(line[-3, 2]) == 0 and min(line[-2, 2]) < 0
    return sum(map(len, line.values())), sum(map(len, ends))


if __name__ == "__main__":
    cases = list(product((3, 4, 7), repeat=3)) + list(product((3, 8), repeat=7))
    cases.extend([(3, 4, 5) * 9, (2500, 2501, 2502)])
    sites, tips = zip(*(check(a) for a in cases))
    print(len(cases), "stacks,", sum(sites), "sites,", sum(tips), "extreme tips")
