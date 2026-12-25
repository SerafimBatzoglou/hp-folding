"""Compensating terms for runs of isolated matches separated by one zero."""
from collections import Counter

import buffered_graph as bg
import unmatched_graph


def mirror(i):
    if i < 310:
        return i+286
    if i < 596:
        return i-286
    return i+92 if i < 688 else i-92


# These are all decreasing products for the first scan. Keep both
# endpoint factors when expanding a square, and use the original
# products before taking the separator payments.
LOSS = [
    (10, (80, 358)), (10, (83, 359)),
    (6, (121, 131, 409, 410)), (12, (121, 136, 409, 411)),
    (4, (121, 157, 311, 409, 414)), (6, (123, 125, 174, 315, 407)),
    (4, (122, 128, 175, 406, 457)), (4, (122, 128, 176, 406, 456)),
    (4, (123, 129, 176, 407, 456)), (4, (123, 129, 177, 407, 457)),
]
GAIN = [
    (18, (27, 312)), (18, (29, 33, 315)), (10, (30, 33, 315)),
    (-8, (29, 33, 315, 315)), (-4, (30, 33, 315, 315)),
    (-8, (29, 29, 33, 311, 315)), (-4, (25, 29, 33, 315, 315)),
    (6, (120, 134, 408, 410)), (6, (121, 137, 409, 411)),
]


def twice(products):
    return Counter((c, tuple(sorted(js))) for c, t in products for js in (t, tuple(map(mirror, t))))


def products(M, table, edges):
    lower = bg.LINKED_LOWER
    dec = {j+s for j in (80, 83, 131, 136, 157, 174, 175, 176, 177) for s in (0, 286)}
    inc = {27, 33, 134, 137, 313, 319, 420, 423}
    base = Counter((c, tuple(sorted(t))) for c, t in table if not set(t) & {740, 741})
    assert sum(base.values()) == 212
    loss = Counter()
    for (c, js), n in base.items():
        if dec.intersection(js):
            assert c > 0 and sum(j in dec for j in js) == 1
            loss[c, js] = n
        if c < 0:
            assert not set(js).intersection(lower | dec)
            if inc.intersection(js):
                assert twice(GAIN)[c, js] == n
    assert twice(LOSS) == loss
    assert not twice(GAIN)-base
    # Check the counts used to price the loss and gain table in each
    # direction, by testing the base vectors and every residual.
    def check(z):
        x = z[1]
        p, b, j, k = z[26], z[29], z[30], z[73]
        n2, n3 = b-j, z[72]
        assert x == p+b and p == n2+n3+k
        values = {25: z[2]+z[4], 26: p, 29: b, 30: j, 72: n3, 73: k,
                  124: p-n2, 125: n2, 128: n2, 129: j, 170: n2, 171: j}
        for i, v in values.items():
            assert z[i] == z[mirror(i)] == v
        for offset in (0, 286):
            assert z[121+offset]-z[120+offset] == z[3]
            assert z[123+offset]-z[122+offset] == b+z[4]
    for z in M:
        check(z)
    for _, _, _, r, _ in edges:
        check(r)
    print('Verified', len(loss), 'losses and', len(twice(GAIN)), 'gain terms')


def check():
    M, _, E = unmatched_graph.model()
    table, columns = bg.extended_table(M, E)
    V = [*M, bg.period()]
    eq, lo = bg.compare(V, columns, linked=True)
    print(eq, 'equalities and', lo, 'inequalities on 5905 transitions')
    products(V, table, E)


if __name__ == '__main__':
    check()
