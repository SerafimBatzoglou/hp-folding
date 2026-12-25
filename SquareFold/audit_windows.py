"""Check closure of the finite certificate with a different implementation."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from random import Random
from check_windows import certify
from audit_period import value
from sync_arms import plan
from sparse import realize, ceiling
from strip import score


def replay(marking):
    # Regard the proposed states as untrusted inductive lower bounds.
    states = certify(marking)
    can = defaultdict(list)
    for x, y, records, _ in states:
        can[x, y].append(records)
    assert states[0][:3] == ((2,) * 4, (2,) * 4, {(0, 0, 3): 0})
    edges = 0
    for x, y, records, _ in states:
        assert any(i == j == 0 and w >= -6 for (i, j, _), w in records.items())
        options = (2, 3, 4) if marking else (2, 3)
        for a, b in product(options, repeat=2):
            next_pair = x + (a,), y + (b,)
            if marking:
                if any(z.count(3) >= 3 for z in next_pair):
                    continue
                credit = 5 if a == 4 or b == 4 else 0
            else:
                credit = 3 if any(z[-1] == 3 and z[:-1].count(3) >= 2
                                  for z in next_pair) else 0
            # Look at the actual pending physical gaps for every predecessor.
            u, v = [tuple(2 if d == 2 else 4 for d in z) for z in next_pair]
            output = {}
            for (i, j, f), w in records.items():
                for p in range(min(2, i + 1) + 1):
                    for q in range(min(2, j + 1) + 1):
                        for end, gain in endpoints(u[4-i:5-p], v[4-j:5-q], f):
                            out = w - 8 + credit + 5 * gain
                            output[p, q, end] = max(out, output.get((p, q, end), out))
            labels = []
            for z in next_pair:
                labels.append(tuple(3 if d == 3 else 2 for d in z[1:3]) + z[3:])
            left, right = labels
            if left > right:
                output = {(j, i, [0, 2, 1, 3][f]): s for (i, j, f), s in output.items()}
                left, right = right, left
            assert any(
                all(k in output and output[k] >= s for k, s in needed.items())
                for needed in can[left, right]
            )
            edges += 1
    print("checked", edges, "closure edges")


@lru_cache(None)
def endpoints(x, y, f):
    return [(g, s) for g in range(4) if (s := value(x, y, f, g)) >= 0]


def audit(words):
    counts = Counter()
    for w in words:
        m = min(w[::2].count("H"), w[1::2].count("H"))
        arms = [[i for i, ch in enumerate(w) if ch == "H" and i % 2 == p][:m]
                for p in range(2)]
        h = sorted(arms[0] + arms[1])
        c = int(m > 0 and h[m] - h[m-1] == 1)
        cost = local_cost = 0
        for arm in arms:
            gaps = [int(v - u > 2) for u, v in zip(arm, arm[1:])]
            # Greedy admissible marking and full-word count in both directions.
            seen = []
            for i, long in enumerate(gaps):
                if long and sum(seen[-4:]) >= 2:
                    seen.append(0)
                else:
                    seen.append(long)
            excess = sum(gaps) - sum(seen)
            forward = sum(v and sum(gaps[max(i-4, 0):i]) >= 2
                          for i, v in enumerate(gaps))
            rev = sum(v and sum(gaps[i+1:i+5]) >= 2 for i, v in enumerate(gaps))
            # The right half is read in reverse. Count the two halves separately.
            k = sum(i in h[:m] for i in arm)
            parts = (gaps[:max(k-1, 0)], gaps[k:][::-1])
            local = sum(t and sum(p[max(0, i-4):i]) >= 2
                        for p in parts for i, t in enumerate(p))
            assert local <= forward + rev
            cost += 5 * excess
            counts["marks"] += excess
            local_cost += 3 * local
        v, pairs, steps = plan(w)
        assert 10 * v >= 8 * (m - c) - 18 - min(cost, local_cost)
        if pairs:
            assert score(w, realize(len(w), pairs, steps)) >= v
        counts["words"] += 1
        if "HH" not in w and m >= 3:
            N = len(w) + 2 + len(w) % 2
            ok = True
            for p in range(2):
                a = [i for i, ch in enumerate(w) if ch == "H" and i % 2 == p]
                z = [int(b-a0 > 2) for a0, b in zip(a, a[1:] + [N + a[0]])]
                if any(sum((z + z)[i:i+min(len(z), 5)]) > 2 for i in range(len(z))):
                    ok = False
            if ok:
                assert 8 * v >= 3 * ceiling(w)
                counts["circular"] += 1
    print(counts)


def examples():
    rng = Random(5142)
    for n in range(10):
        for w in product("HP", repeat=n):
            yield "".join(w)
    for _ in range(350):
        yield "".join(rng.choices("HP", k=rng.randint(12, 70)))
    for j in range(100):
        blocks = []
        for _ in range(2 * rng.randint(1, 5)):
            # Separated long joins with independently varying interior gaps.
            gaps = [2] * rng.randint(5, 11)
            if rng.randrange(2):
                gaps[rng.randrange(len(gaps))] = rng.choice((4, 6, 10))
            blocks.append("H" + "".join("P" * (g - 1) + "H" for g in gaps))
        yield ("PP" if j < 80 else "").join(blocks)


if __name__ == "__main__":
    replay(False)
    replay(True)
    for n in range(1, 7):
        words = [w for w in product((2, 4), repeat=n)
                 if all(sum(z > 2 for z in w[i:i+5]) <= 2 for i in range(n))]
        assert all(2 * value(x, y, 3 if n < 6 else 0, 0) >= 3 * n
                   for x, y in product(words, repeat=2))
    for c, minimum in [(0, 47), (1, 58)]:
        for m in range(minimum, 51 + 16 * c):
            q = (m - c + 1) // 2
            assert 8 * ((8 * q - 5) // 5) >= 6 * m + 6
    audit(examples())
