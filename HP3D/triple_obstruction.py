"""Cyclic upper potentials for 113-shape rows with one gap merge each."""

from fractions import Fraction as F

import skip_strip
import strip_machine

if not __debug__:
    raise RuntimeError('Enable assertions')

WORD = '0000000000000000010111111010010111111101'
SECOND = '00000000000000000010111111101001011111111'
BOTH = '00000000000000000101111110111111101'


def catalogue(text):
    lines = iter(text.splitlines())
    n = int(next(lines))
    assert n == 113
    masks = []
    for _ in range(n):
        k, count, *data = map(int, next(lines).split())
        assert len(data) == count
        masks.append((k, set(data)))
    pay = [[list(map(int, next(lines).split())) for _ in range(n)] for _ in range(2)]
    assert next(lines, None) is None and all(len(col) == n for m in pay for col in m)
    return masks, pay


def moves(s, masks):
    bits = tuple(map(int, s))
    n = len(bits)
    out = []
    for t in range(n):
        options = {}
        seq = tuple(bits[(t+i) % n] for i in range(15))
        for j, (k, allowed) in enumerate(masks):
            for omit in range(k+1):
                retained = seq[:k] if not omit else seq[:omit-1]+(1,)+seq[omit+1:k+1]
                if sum(x << i for i, x in enumerate(retained[:-1])) not in allowed:
                    continue
                d = k+bool(omit)
                options[j, d] = max(options.get((j, d), -1), sum(retained))
        # Check the direct optimizer independently of the mask expansion.
        other = {}
        for j, d, _, delta in skip_strip.options(sum(x << i for i, x in enumerate(seq))):
            other[j, d] = sum(seq[:d])+delta
        assert options == other
        out.append([(j, d, val) for (j, d), val in options.items()])
    return out


def prove(w, target, geometry):
    masks, pay = geometry
    options = moves(w, masks)
    m = len(w)
    n = len(masks)
    height = [[[0]*n for _ in (0, 1)] for _ in range(m)]

    def charge(t, d):
        return (t+d)*target//m-t*target//m

    # Search by relaxing all outgoing moves.
    for sweep in range(100):
        changed = False
        for t in reversed(range(m)):
            for p in (0, 1):
                current = height[t][p]
                for j, d, c in options[t]:
                    v = height[(t+d) % m][1-p][j]+c-charge(t, d)
                    for i, b in enumerate(pay[p][j]):
                        if b >= 0 and current[i] < b+v:
                            current[i] = b+v
                            changed = True
        if not changed:
            break
    else:
        raise ValueError('No potential found')

    # Scalar verification from each predecessor, including unreachable ones.
    tight = {}
    tested = 0
    for t in range(m):
        for p in (0, 1):
            for i in range(n):
                for j, d, c in options[t]:
                    b = pay[p][j][i]
                    if b < 0:
                        continue
                    tested += 1
                    cost = b+c
                    dest = (t+d) % m
                    diff = height[t][p][i]+charge(t, d)-height[dest][1-p][j]-cost
                    assert diff >= 0
                    if not diff:
                        tight.setdefault((t, p, i), []).append(((dest, 1-p, j), d, cost))
    # Equality edges can also lead to zero-potential sinks.
    # Keep every choice until a tight cycle is found.
    done = set()
    for s in tight:
        if s in done:
            continue
        path = {s: (0, 0)}
        stack = [(s, iter(tight[s]))]
        while stack:
            at, links = stack[-1]
            edge = next(links, None)
            if edge is None:
                stack.pop()
                done.add(at)
                del path[at]
                continue
            dest, d, gain = edge
            if dest not in tight or dest in done:
                continue
            length, value = path[at]
            length += d
            value += gain
            if dest not in path:
                path[dest] = length, value
                stack.append((dest, iter(tight[dest])))
                continue
            length -= path[dest][0]
            value -= path[dest][1]
            assert length > 0 and length % m == 0 and value*m == length*target
            info = (2*n*m, tested, max(max(u) for pair in height for u in pair), length, value)
            print(m, target, info, flush=True)
            return info
    raise AssertionError('No tight return')


def check(text):
    data = catalogue(text)
    masks, pay = data
    assert masks[0] == (3, set(range(4)))
    assert all(x == 8 for matrix in pay for x in matrix[0])
    assert all(row[0] >= 0 for row in pay[0])
    assert max(k for k, _ in masks) <= 14
    for s, f, b in ((WORD, 134, 135), (SECOND, 138, 139), (BOTH, 118, 118)):
        prove(s, f, data)
        prove(s[::-1], b, data)
        g, r = s.count('1'), (s+s[0]).count('01')
        t, z = (sum((s*2).startswith(x, i) for i in range(len(s))) for x in ('111', '11011'))
        slack = 200*f-714*len(s)+72*g+112*r-4*z
        assert slack < 17*t
        if s == BOTH:
            assert (len(s), g, r, t, z, slack) == (35, 15, 4, 9, 1, 134)
        else:
            assert z == 0 and 17*t <= slack+200*(b-f)
        print('Counts', g, r, t, z, 'ceiling', F(slack, t), flush=True)
    assert (len(WORD), WORD.count('1')) == (40, 17)


def expanded():
    for s, f, b in ((WORD, F(271, 2), F(136)), (SECOND, F(279, 2), F(140)),
                    (BOTH, F(127), F(127))):
        a, c = strip_machine.cycle(s), strip_machine.cycle(s[::-1])
        print('Expanded', len(s), a, c, flush=True)
        assert a[0] == f and c[0] == b


if __name__ == '__main__':
    from window_checks import catalogue as source
    check(source())
    expanded()
