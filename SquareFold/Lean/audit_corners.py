"""Check the four-corner bounds independently by enumerating interior points."""
from functools import partial
from audit_twins import audit, check, excess, stats, verify


def interior(q, x, y, l, r, f, n, m, singles, right, ceiling):
    A, B = l-n, r-m
    stats["matrix refinements"] += 1
    if min(q-l, y, (q-B)//2) > x:
        stats["opposite matching cuts"] += 1
    for g in range(m, min(x, y, q-l, (q-B)//2)+1):
        # Recompute actual prices for each short count. The independent
        # enumeration uses no corner interpolation, and keeps the larger
        # of the two second counts at each interior point.
        left = excess(l-singles, max(0, y-q+g))
        for c in range(min(q-2*f-A, r)+1):
            for d in range(min(q-2*g-B, l)+1):
                i, j = q-2*f-A-c, q-2*g-B-d
                prod = (q-f)*(q-g)+f*g-c*j-d*i
                second = A*(q-g-j)+(f+c)*B+n*d+c*m
                cost = prod+second-3*q+2*f+2*g+i+j+max(i, j)-min(f-n, g-m)
                value = 8*(cost+left+right)
                stats["short assignments"] += 1
                assert value > ceiling, (q, x, y, l, r, f, n, m, singles,
                                         g, c, d, value, ceiling)


if __name__ == "__main__":
    assert __debug__
    audit()
    for c, w in [(99, 35), (68, 24), (102, 36)]:
        stats.clear()
        print(c, verify(c, w, priority=True, demand=True,
                        check=partial(check, refine=interior)), dict(stats), flush=True)
