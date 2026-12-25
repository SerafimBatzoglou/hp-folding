"""Adversarial handoff from Lean marker widths to Python geometry.

Do not use optimizer action names or its witness choices. Rebuild possible
drawings from just the ranks, physical times and contact credits. Exercise
each applicable alternative, checking sites, steps, slots and actual score.
"""
from collections import Counter
from itertools import accumulate, product
import os
import random
import subprocess
from check_optimizer import HERE, inputs, every
import diagonal
import mixed
import octet
import turn_contacts
import unit_gap
import five


def stamps(row, rng, stretch):
    """Make a primary at time zero and an extra endpoint primary."""
    a, b = [0], []
    for m in row:
        if not m:
            a.append(a[-1]+2*(1+rng.randrange(stretch)))
            continue
        # A negative entry guarantees at least four steps to the next primary.
        b.append(a[-1]+(3 if m == -1 else 1)+2*rng.randrange(stretch))
        for _ in range(abs(m)-1):
            b.append(b[-1]+2*(1+rng.randrange(stretch)))
        a.append(b[-1]+(1 if m < 0 else 3+2*rng.randrange(stretch)))
    return a, b


def single_options(credit, u, v, d, down):
    # Only actual H times, except the terminal endpoint, are given.
    # Reconstruct all admissible routes for this credit.
    q = len(u)
    for h in range(1, q+1):
        def enough(k):
            return len(v) >= k and u[h-1] < v[-k]
        if credit == 2*h-1 and enough(h+1):
            arm = v[-h-1:-1] if v[-1] == d-1 else v[-h:]
            yield "plain", mixed.single(0, d, u[:h], arm, down)
        if credit == 2*h and enough(h+2):
            yield "tip", mixed.tipped(0, d, u[:h], v[-h-2:], down)
        if 2 <= h <= 28 and credit == 2*h+1 and enough(h+3):
            yield "extra", five.draw(0, d, u[:h], v[-h-3:], down)
        if q > 3 or h != q:
            continue
        first = [j for j in v if j < u[0]]
        if len(first) >= 3 and credit == 2*q+1 and enough(q+2):
            arm = v[-q-2:-1] if v[-1] == d-1 else v[-q-1:]
            yield "coupled", mixed.single(0, d, [first[1]-1, *u], arm, down)
        if len(first) >= 3 and credit == 2*q+2 and enough(q+3):
            if first[2]+1 < u[0]:
                yield "boost", mixed.tipped(0, d, [first[2]-1, *u], v[-q-3:], down)
            else:
                yield "unit", unit_gap.draw(0, d, first[1], u, v[-q-3:], down)
    if q == 2 and credit == 8:
        a = [0, *u, d]
        counts = [sum(j < i for j in v) for i in a]
        x, y, z = (r-l for l, r in zip(counts, counts[1:]))
        if (octet.fits(x, y, z) or x == 3 and min(y, z) >= 6 and v[2]+1 < u[0]
                or z == 3 and min(x, y) >= 6 and v[-1]+1 < d):
            tag = octet.tag(a, 0, v, counts)
            yield "eight", octet.draw(0, 0, d, tag, down)


def audit(path, u, v, d, credit, down, double=False, moved=False):
    pts = list(path)
    assert len(pts) == d+1 and len(set(pts)) == len(pts)
    assert pts[0] == (0, 0, 0) and pts[-1] == (1, 1, 0)
    for a, b in zip(pts, pts[1:]):
        assert sum(abs(x-y) for x, y in zip(a, b)) == 1
    # Canonical coordinates before orient, side exchange and translation.
    # Check even the track boundary closest to the interval.
    start = -int(down)-2*int(moved)
    for x, y, z in pts[:-1]:
        if (x, y) in ((0, 0), (0, 1)):
            assert z <= 0
        else:
            # At local rank r in [2,T-1] for a double, X=r+x,Y=r+y
            # or X=T-r-y,Y=T-r-x. Thus X<T,Y>=1 require x<=0 and
            # y>=-1 uniformly. Singles may start at zero.
            assert x+2 <= y and x <= 0 and y >= (-1 if double else 1)
            assert start <= x+y <= start+3
            assert double or z <= 0
    H = {0, *u, *v}
    # The discarded endpoint, all spacers and virtual anchors are P.
    word = "".join("H" if i in H else "P" for i in range(d+1))
    assert diagonal.score(word, pts) >= credit


def replay(case, line, rng, counts):
    phase, row = case
    data = list(map(int, line.split()))
    assert not len(data) % 4
    spans = list(zip(*(iter(data),)*4))
    assert [r for _, r, _, _ in spans] == [l for l, _, _, _ in spans[1:]] + ([len(row)] if row else [])
    assert not spans or spans[0][0] == 0
    score = sum(2*(pay-fee)-3*(j-i-1) for i, j, pay, fee in spans)
    assert (len(spans), score) == every.optimize(row, phase, coupled=True, wide=True, sharp="shift")
    for stretch in (1, 4):
        a, b = stamps(row, rng, stretch)
        for rank, (i, j, pay, fee) in enumerate(spans, phase):
            u = [x-a[i] for x in a[i+1:j]]
            v = [x-a[i] for x in b if a[i] < x < a[j]]
            d = a[j]-a[i]
            if not u:
                assert pay == (row[i] < 0) and not fee
                if pay:
                    assert d > 2 and v[-1] == d-1
                    counts["direct"] += 1
                continue
            if fee:
                assert rank % 4 == 2 and pay % 3 == 0
                h = pay//3
                assert u[h+1] < v[-h-4]
                for down, move in product((False, True), range(1+(fee == 8))):
                    path, _ = turn_contacts.draw(0, 0, d, u[:h+2], v[-h-4:], down, move)
                    audit(path, u, v, d, pay, down, True, move)
                    counts["moved" if move else "double"] += 1
                continue
            assert 0 < pay <= 62 and (rank%4 == 2 or pay <= 8)
            for down in (False, True):
                options = list(single_options(pay, u, v, d, down))
                assert options, (row, i, j, pay)
                for name, path in options:
                    audit(path, u, v, d, pay, down)
                    counts[name] += 1


def both_ends(rng, counts):
    # Protected double shortened at the turn and dummy simultaneously.
    # Use true primaries for the three substitutes. Omit the last
    # secondary and put the dummy one step earlier. Also stress the
    # moved geometry here even though a terminal branch cannot move.
    for h, down, move, stretch in product((18, 19, 52, 163), (False, True), (False, True), (1, 5)):
        inc = lambda: 2*(1+rng.randrange(stretch))
        early = list(accumulate((inc() for _ in range(h+2)), initial=0))
        late = list(accumulate((inc() for _ in range(h+3)), initial=early[-1]+inc()-1))
        t = early[3]
        size = h-4
        d = late[-1]-1-t
        u = [j-t for j in early[4:4+size+2]]
        v = [j-t for j in late[-size-5:-1]]
        path, _ = turn_contacts.draw(0, 0, d, u, v, down, move)
        audit(path, u, v, d, 3*size, down, True, move)
        counts["both"] += 1


def run():
    tests = list(inputs()) + [(0, (0,)*18+(20,))]
    data = "".join(" ".join(map(str, (s, *r)))+"\n" for s, r in tests)
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckSpans.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            input=data, capture_output=True, text=True, check=True)
    lines = result.stdout.splitlines()
    assert len(lines) == len(tests)
    rng, counts = random.Random(398), Counter()
    for case, line in zip(tests, lines):
        replay(case, line, rng, counts)
    # A legal plain action need not win a tie with a later start.
    for h, down in product((3, 7, 31), (False, True)):
        d = 4*h+6
        u, v = list(range(2, 2*h+1, 2)), list(range(2*h+1, 4*h+2, 2))
        for name, path in single_options(2*h-1, u, v, d, down):
            audit(path, u, v, d, 2*h-1, down)
            counts[name] += 1
    both_ends(rng, counts)
    assert all(counts[name] for name in ("tip", "plain", "extra", "unit", "boost", "coupled",
                                         "eight", "direct", "double", "moved", "both")), counts
    print(f"{len(tests)} optimizer rows and phases, {sum(counts.values())} checks, {dict(counts)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
