"""Use both counts of reserved runs starting with a single in every quadratic support."""
from fractions import Fraction as F
from pathlib import Path

import four_prices as fp
import paired_cubic as base

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('shared_starts_weights.txt')
CUT = F(1, 20)
MORE = (31,)
BANDS = fp.BANDS[1:]


def point(z, band):
    return *fp.point(z, band, CUT), z[31], z[317]


def feature(q, cut=CUT):
    return *fp.feature(q, cut), *q[18:20]


def forms(q, band, cut=CUT, cap=fp.CAP):
    h, x, g, r, v, n, u, j, I, d, S, m, w, k, J, e, T, c, C = feature(q, cut)
    old = fp.forms(q[:18], band, cut, cap)
    return (*old[:38], r-S-c, r-T-C, c+S-r+v-u, C+T-r+v-w, *q, old[-1])


def pure(q, band, cut=CUT, cap=fp.CAP):
    h, x, g, r, v, a, b = base.state(fp.convert(q), cut)
    c, C = q[18:20]
    return (fp.pure(q, band, cut, cap)
            +fp.start_terms(h, a, b, c, C, g+v, g-a[1]-c)
            +fp.start_terms(h, b, a, C, c, g+v, g-b[1]-C))


def auxiliary(q, z, band):
    return fp.auxiliary(q, z, band, CUT, starts=False)


def local(z, i):
    n, u, j, I, d, S = base.observed(z, i)
    d0 = z[3]-S-z[i+31]
    return (*fp.local(z, i), d0, z[4]-u-d0)


def read():
    return base.read(FILE, minimum=CUT, bands=BANDS, extra_forms=19, more=MORE)


if __name__ == '__main__':
    tables = read()
    for band, table in tables.items():
        base.verify(band, table, pure=pure, feature=feature, forms=forms,
                    cut=CUT, cap=fp.CAP, more=MORE)
    extra = [lambda z, i=i, j=j: local(z, i)[j] for i in (0, 286) for j in range(7)]
    base.graph(tables, auxiliary=auxiliary, cut=CUT, cap=fp.CAP, more=MORE, extra=extra)
