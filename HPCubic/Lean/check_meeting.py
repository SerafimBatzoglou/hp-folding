"""Compare the prefix formulas with the Python stack. Never imported by Lean."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import branches
import cyclic
import every


def retained(word):
    times = [i for i, letter in enumerate(word) if letter == "H"]
    k = min(sum(t % 2 == p for t in times) for p in (0, 1))
    held = {t for x, y in zip(times, times[1:]) if x % 2 == 0 and y % 2 == 1
            for t in (x, y)}
    selected = sorted(times, key=lambda i: (i not in held, i))
    return sorted(t for p in (0, 1) for t in [i for i in selected if i % 2 == p][:k])


def readings(keep, length):
    n = len(keep)
    height = [0]
    for t in keep:
        height.append(height[-1]+1-2*(t % 2))
    assert height[-1] == 0
    pivot = height.index(min(height))
    a = keep[pivot:] + [t+length for t in keep[:pivot]]
    b = [2*length-t for t in reversed(a)]
    return a, b


def scan(times, p, stats):
    # Keep results for *all* earlier endpoints. Select the latest eligible
    # predecessor directly, independently of the production push/pop logic.
    height, count, pay, ready = [0], [0], [0], [False]
    for n, t in enumerate(times, 1):
        height.append(height[-1] + (5 if t % 2 == p else -3))
        i = max(j for j in range(n) if height[j] <= height[n])
        b = (height[n]-height[i]+3*(n-i))//8
        loan = ready[i] and i+1 < n and b < 228
        if i+1 == n:
            added, value = 1, 0
        elif b >= 228:
            c = 2+(1-count[i]) % 4
            targets = sum(x % 2 != p for x in times[n-b:n])
            added, value = c, 6*(targets-c-2)-32-3*(b-c)
            assert value > 0
            stats["large"] += 1
        else:
            row = every.shape(times[i:n], p)
            if loan:
                row = (0,)+row
                stats["loans"] += 1
            added, value = every.optimize(row, (count[i]-loan) % 4,
                                          coupled=True, wide=True, sharp="shift")
            added -= loan
        assert 1 <= added <= min(b, 227)
        count.append(count[i]+added)
        pay.append(pay[i]+value)
        ready.append(value == 0)
        stats["prefixes"] += 1
        stats["drops"] += count[-1] < count[-2]
        if b in (227, 228, 229):
            stats[f"sites{b}"] += 1
    assert count == list(every.prefix(times, p, **every.SHIFT_WINDOW))
    cells, value = every.arm_plan(times, p, **every.SHIFT_WINDOW)
    assert (len(cells), value) == (count[-1], pay[-1])
    return count


def check(word, stats):
    keep = retained(word)
    assert keep == cyclic.retain_turns(word)
    length = len(word)+2+len(word)%2
    a, b = readings(keep, length)
    orig_a, orig_b = branches.arcs(keep, length)
    assert a == orig_a+[-t for t in orig_b[::-1]]
    assert b == [2*length+t for t in orig_b+[-t for t in orig_a[::-1]]]
    s, t = scan(a, 0, stats), scan(b, 1, stats)
    n = len(a)
    i = next(i for i in range(n+1) if s[i] >= t[n-i])
    if i and t[n-i+1]-s[i-1] < s[i]-t[n-i]:
        i -= 1
        stats["earlier"] += 1
    assert abs(s[i]-t[n-i]) <= 113
    result = every.meet(keep, length, near=True, **every.SHIFT_WINDOW)
    assert result == (a[:i], [x-2*length for x in b[:n-i]], s[i], t[n-i])
    stats["words"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    stats = Counter()
    for n in range(13):
        for word in product("HP", repeat=n):
            check("".join(word), stats)
    rng = Random(398)
    for _ in range(80):
        check("".join(rng.choices("HP", k=rng.randrange(25, 226))), stats)
    # Cut 11 gives 4 against 5. The first crossing overshoots, so the
    # preceding cut is strictly closer. Small random samples rarely do this.
    check("HPHPHPHPHHPHPHPHHHPHHHHHHHHH", stats)
    # One large parity run in each direction. This passes through pieces
    # on both sides of the 228-site decision, with and without a loan.
    for k in (378, 382):
        check("HP"*k+"PH"*k, stats)
    assert all(stats[k] for k in ("loans", "earlier", "drops", "large",
                                  "sites227", "sites228", "sites229"))
    print(dict(stats))
