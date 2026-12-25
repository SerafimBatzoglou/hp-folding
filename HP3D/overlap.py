
"""Piecewise periodic flags and density tests for 3/4. See OVERLAP.md."""

from itertools import groupby

from fold import score, split
import octahedral
import retained
import shells

WINDOW = 2048
EXCEPTIONS = {(35, 23), (36, 22), (36, 23), (37, 22), (38, 22)}


def labels(flags):
    """Percent allowed per positive gap, aligned by H rank. See Section 1."""
    for i in range(0, len(flags), WINDOW):
        region = flags[i:i+WINDOW]
        g = sum(region)
        if len(region) < WINDOW or 35*WINDOW <= 100*g <= 45*WINDOW:
            yield 45, g
        elif 28*WINDOW <= 100*g <= 45*WINDOW:
            yield 40, g
        else:
            yield 31, g


def pieces(flags):
    """Disjoint (z,u,repeats). An initial one-run or terminal zero-run stands alone."""
    runs = iter((bit, sum(1 for _ in part)) for bit, part in groupby(flags))
    z = u = copies = 0
    for bit, n in runs:
        if bit:
            yield 0, n, 1
            continue
        following = next(runs, (1, 0))[1]
        if (n, following) != (z, u):
            if copies:
                yield z, u, copies
            z, u, copies = n, following, 0
        copies += 1
    if copies:
        yield z, u, copies


def density(flags, long):
    h, g = len(flags)+1, sum(flags)
    if (100*long <= 31*g or 200*long <= 90*g-11*h
            or 100*long <= 50*g-8*h):
        return True
    prev = count = credit = 0
    for rate, positives in labels(flags):
        count += rate != prev
        credit += rate*positives
        prev = rate
    return count**10 <= h**9 and 100*long <= credit


def patterned(flags):
    return sum(1 for _ in pieces(flags))**10 <= (len(flags)+1)**9


def finite(word):
    """Counts only. A sufficient 3/4 test for direct, without optimizing the strip."""
    _, gaps, _ = split(word)
    if len(gaps) < 272:
        return False
    flags = [int(k > 0) for k in gaps]
    long = sum(k >= 2 for k in gaps)
    for order in (flags, flags[::-1]):
        cost = extra = periods = 0
        for z, u, n in pieces(order):
            cost += 409
            if z and u:
                periods += n
                if (z, u) in EXCEPTIONS:
                    extra += u*n
        if 50*periods+9*(100*long-31*sum(flags)-9*extra) >= 1600*(cost+120):
            return True
    return False


def new_class(word):
    """Test only the sufficient conditions proved in OVERLAP."""
    _, gaps, _ = split(word)
    long = sum(k >= 2 for k in gaps)
    flags = [int(k > 0) for k in gaps]
    return density(flags, long) or density(flags[::-1], long) or patterned(flags)


def covered(word):
    return new_class(word) or finite(word) or octahedral.consistency.covered(word)


def direct(word):
    """The linear-time strip construction for h >= 24."""
    return retained.direct(word)


def sufficient(word):
    """Finite 3/4 test for the single strip, using its optimized row score."""
    choice = retained.best(word)
    return choice is not None and 4*(choice[0][0]-retained.LOSS) >= 3*octahedral.upper(word)


def passes(word, value, ratio):
    a, b = ratio
    return b*value >= a*octahedral.upper(word) or shells.passes(word, value, ratio)


def fast(word):
    """The existing portfolio, with the new density test in both orientations."""
    path = octahedral.fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    _, gaps, _ = split(word)
    flags = [int(k > 0) for k in gaps]
    long = sum(k >= 2 for k in gaps)
    if not density(flags, long) and density(flags[::-1], long):
        rev = octahedral.fast(word[::-1])[::-1]
        if score(word, rev) > value:
            return rev
    return path


def solve(word):
    """All lengths. The bounded-H exact fallback can be extremely expensive."""
    path = fast(word)
    ratio = (3, 4) if covered(word) else (7403, 10000)
    return path if passes(word, score(word, path), ratio) else shells.exact(word)
