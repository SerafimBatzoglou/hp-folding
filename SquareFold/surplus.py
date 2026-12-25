"""Use leftover X's at the end of a marked run in a two-copy alignment."""

from recover import pattern, rows, runs


def plan(w, v, u):
    """V retains its partner suffix. Return pairs in row order, V first."""
    a = len(v)
    p, q = pattern(w, v), pattern(w, u)
    vruns = dict(runs(p))
    first = max(vruns, key=vruns.get)
    used = []
    events = []

    def emit(start, nx, start_y, ny, flip):
        source, target = (u, v) if flip else (v, u)
        xs = [x for j in range(start, start + nx)
              for x in source[j % a] if w[x] == "X"]
        ys = [target[j % a][-1] for j in range(start_y, start_y + ny)]
        assert len(xs) >= ny and all(w[y] != "X" for y in ys)
        used.extend((y, x) if flip else (x, y) for x, y in zip(xs, ys))

    i = first
    while i < first + a:
        j = i % a
        t = vruns.get(j, 0)
        after = (j + t) % a
        if t and q[j] and any(not q[k % a] for k in range(j + 1, j + t + 1)):
            h = 1
            while q[(j + h) % a]:
                h += 1
            assert h <= t
            emit(i, h, i, h, False)
            emit(i + h, t - h + 1, i + h - 1, t - h + 1, True)
            shared = q[after]
            if shared:
                # Even if the last X came from this slot, it precedes its partner.
                used.append((v[after][-1], u[after][-1]))
            events.append((j, t, shared))
            i += t + 1
        elif p[j] and q[j]:
            # Outside the designated intervals, the later start supplies X's.
            flip = p[j - 1]
            h = 1
            while p[(j + h) % a] and q[(j + h) % a]:
                h += 1
            emit(i, h, i, h, flip)
            i += h
        else:
            if p[j] != q[j]:
                used.append((v[j][-1], u[j][-1]))
            i += 1
    assert i == first + a
    return used, events


def credit(w):
    """Events across all shifts. Sorting the runs would also suffice."""
    x, y = (list(runs(pattern(w, row))) for row in rows(w))
    return sum(min(t, h) for i, t in x for j, h in y)


def bound(w):
    """Lower bound in half-contact units for X > S + L > 0."""
    a, s, l = (w.count(c) for c in "XSL")
    b = s + l
    assert a > b > 0
    q = 2*a*(4*b-l) - 4*b*b + l*l
    return (q + 3*credit(w) + 2*a - 1) // (2*a)


def shifts(w, flip=False):
    """Use each shift in a specified orientation, returning (+,-) order."""
    v, u = rows(w)
    if flip:
        v, u = u, v
    for k in range(len(v)):
        pairs, events = plan(w, v, u[k:] + u[:k])
        if flip:
            pairs = [(j, i) for i, j in pairs]
        yield pairs, events
