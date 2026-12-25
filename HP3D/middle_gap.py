"""A gap interval with no hypothesis on the matching, using all 132 slot prices."""
from fractions import Fraction as F
from pathlib import Path

import clearance_overlap as co
import four_prices as fp
import paired_cubic as base
import shared_starts as ss

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('middle_gap_weights.txt')
EDGES = tuple(F(i, 1000) for i in (230, 240, 250, 270, 300, 315))
BANDS = tuple(zip(EDGES, EDGES[1:]))
CUT, CAP = F(0), F(1, 20)


def point(z, band):
    return *fp.point(z, band, CUT), z[31], z[317]


def forms(q, band, cut=CUT, cap=CAP):
    old = ss.forms(q, band, cut, cap)
    h, x, g, r, v, n, u, j, I, d, S, m, w, k, J, e, T, c, C = ss.feature(q, cut)
    return (*old[:42], g-x-r+S-n, g-x-r+T-m, *old[42:])


def pure(q, band):
    h, x, g, r, v, a, b = base.state(fp.convert(q), CUT)
    c, C = q[18:20]
    return (ss.pure(q, band, CUT, CAP)
            +co.omitted(h, x, g, r, v, a, b, c, C, band, CAP)
            +co.omitted(h, x, g, r, v, b, a, C, c, band, CAP))


def auxiliary(q, z, band):
    h, x, g, r, v, a, b = base.state(fp.convert(q), CUT)
    c, C = q[18:20]
    return (fp.auxiliary(q, z, band, CUT, starts=False, slots=False, center=F(3, 25))
            +co.flow(h, x, g, r, v, a, b, c, z, 0, band, CUT, CAP)
            +co.flow(h, x, g, r, v, b, a, C, z, 286, band, CUT, CAP))


def read(path=FILE, bands=BANDS):
    return base.read(path, minimum=CUT, bands=bands, extra_forms=21, more=ss.MORE)


def verify(tables):
    for band, table in tables.items():
        base.verify(band, table, pure=pure, feature=ss.feature, forms=forms,
                    cut=CUT, cap=CAP, more=ss.MORE)
    extra = [lambda z, i=i, j=j: ss.local(z, i)[j] for i in (0, 286) for j in range(7)]
    extra.extend(lambda z, i=i: z[i+27]-z[4]-z[1]-z[i+29] for i in (0, 286))
    base.graph(tables, auxiliary=auxiliary, cut=CUT, cap=CAP, more=ss.MORE, extra=extra)


if __name__ == '__main__':
    verify(read())
