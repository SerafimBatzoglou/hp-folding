"""Two linear-time sufficient tests for the existing PIVOT strip. See WINDOW.md."""

from fold import score, split
from pivot import pivot

# First row, second row, reward after 33 or 34, initial reduction after 0.
# Index zero is a pair consuming sixteen H's.
PAIRS = (
    (33, 33, 28, 30),
    (35, 33, 32, 30),
    (65, 33, 33, 30),
    (65, 34, 37, 30),
    (80, 34, 35, 30),
    (82, 34, 36, 30),
    (99, 34, 34, 33),
    (101, 34, 35, 36),
)


def paired(flags):
    """Lower bound on M using any list of pairs and an optional final 33."""
    n = len(flags)
    value = [[None, None] for _ in range(n+1)]
    value[0][0] = 0
    best = 0
    for pos, row in enumerate(value):
        for ready, v in enumerate(row):
            if v is None:
                continue
            best = max(best, v)
            if pos+8 <= n and not any(flags[pos+4:pos+7]):
                best = max(best, v+(14 if ready else -16))
            if pos+6 <= n:  # Two bare rows
                q = value[pos+6]
                q[0] = v if q[0] is None else max(q[0], v)
            for t, (_, _, amount, cost) in enumerate(PAIRS, 16):
                if pos+t > n or any(flags[pos+4:pos+t-5]):
                    break
                q = value[pos+t]
                new = v+amount-(0 if ready else cost)
                q[1] = new if q[1] is None else max(q[1], new)
    return best


def cover(gs):
    """Return the number of positions and clusters after filling short breaks."""
    start = last = -8
    size = count = 0
    for i, m in enumerate(gs):
        if m:
            if i-last >= 8:
                start = i
                count += 1
                size += 1
            else:
                size += i-last
            if i-start >= 9:
                return None
            last = i
    return size, count


def excess(gs):
    m = paired(gs+[0])
    summary = cover(gs)
    if summary is not None:
        size, count = summary
        m = max(m, (262*(len(gs)+1)-330*size-135*count-6060+79)//80)
    return m


def bounds(word):
    lead, gs, _ = split(word)
    h = len(gs)+1
    if lead == len(word) or h < 99:
        return None
    g = sum(m > 0 for m in gs)
    l = sum(m >= 2 for m in gs)
    r = sum(m > 0 and (not i or not gs[i-1]) for i, m in enumerate(gs))
    return ((8*h+3*g+excess(gs)-239+2)//3, (20*h-8-2*g-3*(l+r))//4)


def sufficient(word):
    v = bounds(word)
    return v is not None and 4*v[0] >= 3*v[1]


if __name__ == '__main__':
    import sys
    s = sys.argv[1]
    print('bounds', bounds(s), 'certified', sufficient(s))
    if sufficient(s):
        walk = pivot(s)
        print(score(s, walk), walk)
